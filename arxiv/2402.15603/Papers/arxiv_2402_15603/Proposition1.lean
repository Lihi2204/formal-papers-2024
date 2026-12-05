module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15603.Defs

/-!
# Proposition 1: Lower Bound on Prediction Changes Under Statistical Parity

Formalizes Section III Proposition 1 (`\label{proposition1}`, lines 280–287) and Appendix A
Equations (2)–(3) (`\label{eq:tv_bound}`, lines 952–991) of Hrad
Ghoukasian and Shahab Asoodeh, *Differentially Private Fair Binary Classifications*
(`arXiv:2402.15603v2`, `second_version_arXiv_new_template.tex`).

## Main declarations

- `Papers.arxiv_2402_15603.abs_subPosProb_sub_le_subDisagreeProb`,
  `Papers.arxiv_2402_15603.abs_subPosProb_sub_randGroupPosProbOf_le`,
  `abs_subPosProb_sub_randGroupPosProb_le`: Appendix A Equation (2) for deterministic,
  general-probability-space randomized, and
  $U(0, 1)$-randomized classifiers.
- `Papers.arxiv_2402_15603.abs_subPosProb_sub_le_add_gamma`,
  `Papers.arxiv_2402_15603.abs_subPosProb_sub_le_add_gamma_randOf`,
  `Papers.arxiv_2402_15603.abs_subPosProb_sub_le_add_gamma_rand`: Appendix A Equation (3).
- `Papers.arxiv_2402_15603.proposition1_det`,
  `Papers.arxiv_2402_15603.proposition1_of_measure`, `Papers.arxiv_2402_15603.proposition1`,
  `Papers.arxiv_2402_15603.proposition1_joint_of_measure`,
  `Papers.arxiv_2402_15603.proposition1_joint`: Proposition 1 for
  deterministic, general randomized, $U(0, 1)$-randomized, and joint-conditioned distributions.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III, Proposition 1 (`\label{proposition1}`, lines 280–287) and Appendix A proof
    (lines 952–991, Equation (2) `\label{eq:tv_bound}` at lines 954–959 and Equation (3)
    `\label{eq:triangle_inequality}` at lines 970–974).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2402_15603

section Proposition1

variable {X : Type*} [MeasurableSpace X]

/-- Evaluating the decoupled combination `combineDecoupled h₀ h₁` on subgroup $A = 0$ yields
`subPosProb μ₀ h₀`. -/
@[simp]
lemma groupPosProb_combineDecoupled_false (μ₀ : Measure X) (h₀ h₁ : X → Bool) :
    groupPosProb μ₀ (combineDecoupled h₀ h₁) false = subPosProb μ₀ h₀ := by
  rw [groupPosProb_def, restrictGroup_combineDecoupled_false]

/-- Evaluating the decoupled combination `combineDecoupled h₀ h₁` on subgroup $A = 1$ yields
`subPosProb μ₁ h₁`. -/
@[simp]
lemma groupPosProb_combineDecoupled_true (μ₁ : Measure X) (h₀ h₁ : X → Bool) :
    groupPosProb μ₁ (combineDecoupled h₀ h₁) true = subPosProb μ₁ h₁ := by
  rw [groupPosProb_def, restrictGroup_combineDecoupled_true]

/-- Appendix A, Equation (2) (`\label{eq:tv_bound}`, lines 954–959) for deterministic subgroup
classifiers: on any finite measure space $(\mathcal{X}, \mu^X_a)$, the absolute difference in
positive-prediction probabilities between $h_a^*$ and $\hat{h}_a$ is bounded above by their
disagreement probability $\mathbb{P}_{\mu^X_a}(\hat{h}_a(X) \neq h_a^*(X))$. -/
theorem abs_subPosProb_sub_le_subDisagreeProb (μa : Measure X) [IsFiniteMeasure μa]
    (ha hStar : X → Bool) :
    |subPosProb μa hStar - subPosProb μa ha| ≤ subDisagreeProb μa ha hStar := by
  rw [subPosProb_def, subPosProb_def, subDisagreeProb_def, abs_sub_le_iff]
  have hsub₁ : {x : X | hStar x = true} ⊆
      {x : X | ha x = true} ∪ {x : X | ha x ≠ hStar x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hax : ha x = true
    · exact Or.inl hax
    · exact Or.inr fun hEq ↦ hax (hEq.trans hx)
  have hsub₂ : {x : X | ha x = true} ⊆
      {x : X | hStar x = true} ∪ {x : X | ha x ≠ hStar x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hsx : hStar x = true
    · exact Or.inl hsx
    · exact Or.inr fun hEq ↦ hsx (hEq.symm.trans hx)
  have hle₁ : μa.real {x : X | hStar x = true} ≤
      μa.real {x : X | ha x = true} + μa.real {x : X | ha x ≠ hStar x} :=
    (measureReal_mono hsub₁).trans (measureReal_union_le _ _)
  have hle₂ : μa.real {x : X | ha x = true} ≤
      μa.real {x : X | hStar x = true} + μa.real {x : X | ha x ≠ hStar x} :=
    (measureReal_mono hsub₂).trans (measureReal_union_le _ _)
  exact ⟨by linarith, by linarith⟩

/-- Appendix A, Equation (2) (`\label{eq:tv_bound}`, lines 954–959) for randomized classifiers
$\hat{h} : \Omega \to \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$ over an arbitrary
probability space $(\Omega, \nu)$: on any finite measure space $(\mathcal{X}, \mu^X_a)$, the
absolute difference between $\mathbb{P}_{\mu^X_a}(h_a^*(X) = 1)$ and $\mathbb{P}_{\mu^X_a \otimes
\nu}(\hat{h}(\omega, X, a) = 1)$ is bounded above by the disagreement probability
$\mathbb{P}_{\mu^X_a \otimes \nu}(\hat{h}(\omega, X, a) \neq h_a^*(X))$. -/
theorem abs_subPosProb_sub_randGroupPosProbOf_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μa : Measure X) [IsFiniteMeasure μa]
    (h : Ω → X × Bool → Bool) (hStar : X → Bool) (a : Bool) :
    |subPosProb μa hStar - randGroupPosProbOf ν μa h a| ≤
      randSubDisagreeProbOf ν μa h hStar a := by
  let γm := μa.prod ν
  have hpos : subPosProb μa hStar = γm.real {p : X × Ω | hStar p.1 = true} := by
    have hset : {p : X × Ω | hStar p.1 = true} =
        {x : X | hStar x = true} ×ˢ (Set.univ : Set Ω) := by
      ext ⟨x, ω⟩; simp
    rw [subPosProb_def]
    change μa.real {x : X | hStar x = true} = γm.real {p : X × Ω | hStar p.1 = true}
    rw [hset, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, Measure.prod_prod,
      measure_univ, mul_one]
  rw [hpos, randGroupPosProbOf_def, randSubDisagreeProbOf_def, abs_sub_le_iff]
  have hsub₁ : {p : X × Ω | hStar p.1 = true} ⊆
      {p : X × Ω | h p.2 (p.1, a) = true} ∪ {p : X × Ω | h p.2 (p.1, a) ≠ hStar p.1} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hpa : h p.2 (p.1, a) = true
    · exact Or.inl hpa
    · exact Or.inr fun hEq ↦ hpa (hEq.trans hp)
  have hsub₂ : {p : X × Ω | h p.2 (p.1, a) = true} ⊆
      {p : X × Ω | hStar p.1 = true} ∪ {p : X × Ω | h p.2 (p.1, a) ≠ hStar p.1} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hps : hStar p.1 = true
    · exact Or.inl hps
    · exact Or.inr fun hEq ↦ hps (hEq.symm.trans hp)
  have hle₁ := (measureReal_mono hsub₁).trans (measureReal_union_le (μ := γm) _ _)
  have hle₂ := (measureReal_mono hsub₂).trans (measureReal_union_le (μ := γm) _ _)
  exact ⟨by linarith, by linarith⟩

/-- Appendix A, Equation (2) (`\label{eq:tv_bound}`, lines 954–959) for uniform-seed randomized
classifiers over $U(0, 1)$. -/
theorem abs_subPosProb_sub_randGroupPosProb_le (μa : Measure X) [IsFiniteMeasure μa]
    (h : ℝ → X × Bool → Bool) (hStar : X → Bool) (a : Bool) :
    |subPosProb μa hStar - randGroupPosProb μa h a| ≤ randSubDisagreeProb μa h hStar a := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [randGroupPosProb_eq_of, randSubDisagreeProb_def, ← randSubDisagreeProbOf_def]
  exact abs_subPosProb_sub_randGroupPosProbOf_le (TauCeti.Probability.uniformMeasure 0 1)
    μa h hStar a

/-- Appendix A, Equation (3) (`\label{eq:triangle_inequality}`, lines 970–974) for deterministic
classifiers: under $\gamma$-statistical parity, the subgroup positive-rate difference of
$(h_0^*, h_1^*)$ is bounded by the sum of subgroup positive-rate shifts to $\hat{h}$ plus
$\gamma$. -/
theorem abs_subPosProb_sub_le_add_gamma {μ₀ μ₁ : Measure X}
    (h₀ h₁ : X → Bool) (h : X × Bool → Bool) {γ : ℝ} (hSP : IsStatParity μ₀ μ₁ h γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| ≤
      |subPosProb μ₀ h₀ - groupPosProb μ₀ h false| + γ +
        |subPosProb μ₁ h₁ - groupPosProb μ₁ h true| := by
  rw [isStatParity_iff, statParityGap_def] at hSP
  have htri₁ := abs_sub_le (subPosProb μ₀ h₀) (groupPosProb μ₀ h false) (subPosProb μ₁ h₁)
  have htri₂ := abs_sub_le (groupPosProb μ₀ h false) (groupPosProb μ₁ h true) (subPosProb μ₁ h₁)
  rw [abs_sub_comm (groupPosProb μ₁ h true) (subPosProb μ₁ h₁)] at htri₂
  linarith

/-- Appendix A, Equation (3) (`\label{eq:triangle_inequality}`, lines 970–974) for randomized
classifiers over an arbitrary probability space $(\Omega, \nu)$. -/
theorem abs_subPosProb_sub_le_add_gamma_randOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {μ₀ μ₁ : Measure X} (h₀ h₁ : X → Bool) (h : Ω → X × Bool → Bool) {γ : ℝ}
    (hSP : IsRandStatParityOf ν μ₀ μ₁ h γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| ≤
      |subPosProb μ₀ h₀ - randGroupPosProbOf ν μ₀ h false| + γ +
        |subPosProb μ₁ h₁ - randGroupPosProbOf ν μ₁ h true| := by
  rw [isRandStatParityOf_iff, randStatParityGapOf_def] at hSP
  have htri₁ :=
    abs_sub_le (subPosProb μ₀ h₀) (randGroupPosProbOf ν μ₀ h false) (subPosProb μ₁ h₁)
  have htri₂ := abs_sub_le (randGroupPosProbOf ν μ₀ h false)
    (randGroupPosProbOf ν μ₁ h true) (subPosProb μ₁ h₁)
  rw [abs_sub_comm (randGroupPosProbOf ν μ₁ h true) (subPosProb μ₁ h₁)] at htri₂
  linarith

/-- Appendix A, Equation (3) (`\label{eq:triangle_inequality}`, lines 970–974) for uniform-seed
randomized classifiers over $U(0, 1)$. -/
theorem abs_subPosProb_sub_le_add_gamma_rand {μ₀ μ₁ : Measure X}
    (h₀ h₁ : X → Bool) (h : ℝ → X × Bool → Bool) {γ : ℝ} (hSP : IsRandStatParity μ₀ μ₁ h γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| ≤
      |subPosProb μ₀ h₀ - randGroupPosProb μ₀ h false| + γ +
        |subPosProb μ₁ h₁ - randGroupPosProb μ₁ h true| := by
  rw [isRandStatParity_iff, randStatParityGap_eq_of, ← isRandStatParityOf_iff] at hSP
  rw [randGroupPosProb_eq_of, randGroupPosProb_eq_of]
  exact abs_subPosProb_sub_le_add_gamma_randOf (TauCeti.Probability.uniformMeasure 0 1)
    h₀ h₁ h hSP

/-- **Proposition 1** (`\label{proposition1}`, lines 280–287) for deterministic group-aware
classifiers $\hat{h} : \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$: if $\hat{h}$ satisfies
$\gamma$-statistical parity, then
$$\mathbb{P}_{\mu^X_0}(\hat{h}_0(X) \neq h_0^*(X)) +
  \mathbb{P}_{\mu^X_1}(\hat{h}_1(X) \neq h_1^*(X)) \ge
  \bigl|\mathbb{P}_{\mu^X_0}(h_0^*(X) = 1) - \mathbb{P}_{\mu^X_1}(h_1^*(X) = 1)\bigr| - \gamma.$$ -/
theorem proposition1_det {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (h₀ h₁ : X → Bool) (h : X × Bool → Bool) {γ : ℝ} (hSP : IsStatParity μ₀ μ₁ h γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ ≤ totalDisagreeProb μ₀ μ₁ h h₀ h₁ := by
  have htri := abs_subPosProb_sub_le_add_gamma h₀ h₁ h hSP
  have h₀_le := abs_subPosProb_sub_le_subDisagreeProb μ₀ (restrictGroup h false) h₀
  have h₁_le := abs_subPosProb_sub_le_subDisagreeProb μ₁ (restrictGroup h true) h₁
  rw [totalDisagreeProb_def]
  rw [groupPosProb_def, groupPosProb_def] at htri
  linarith

/-- **Proposition 1** (`\label{proposition1}`, lines 280–287) for randomized group-aware
classifiers $\hat{h} : \Omega \to \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$ over an
arbitrary probability space $(\Omega, \nu)$: if $\hat{h}$ satisfies $\gamma$-statistical parity,
then
$$\mathbb{P}_{\mu^X_0 \otimes \nu}(\hat{h}_0(X) \neq h_0^*(X)) +
  \mathbb{P}_{\mu^X_1 \otimes \nu}(\hat{h}_1(X) \neq h_1^*(X)) \ge
  \bigl|\mathbb{P}_{\mu^X_0}(h_0^*(X) = 1) - \mathbb{P}_{\mu^X_1}(h_1^*(X) = 1)\bigr| - \gamma.$$ -/
theorem proposition1_of_measure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (h₀ h₁ : X → Bool) (h : Ω → X × Bool → Bool) {γ : ℝ}
    (hSP : IsRandStatParityOf ν μ₀ μ₁ h γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ ≤ randTotalDisagreeProbOf ν μ₀ μ₁ h h₀ h₁ := by
  have htri := abs_subPosProb_sub_le_add_gamma_randOf ν h₀ h₁ h hSP
  have h₀_le := abs_subPosProb_sub_randGroupPosProbOf_le ν μ₀ h h₀ false
  have h₁_le := abs_subPosProb_sub_randGroupPosProbOf_le ν μ₁ h h₁ true
  rw [randTotalDisagreeProbOf_def]
  linarith

/-- **Proposition 1** (`\label{proposition1}`, lines 280–287) for uniform-seed randomized
group-aware classifiers $\hat{h} : \mathbb{R} \to \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$. -/
theorem proposition1 {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (h₀ h₁ : X → Bool) (h : ℝ → X × Bool → Bool) {γ : ℝ} (hSP : IsRandStatParity μ₀ μ₁ h γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ ≤ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [isRandStatParity_iff, randStatParityGap_eq_of, ← isRandStatParityOf_iff] at hSP
  rw [randTotalDisagreeProb_eq_of]
  exact proposition1_of_measure (TauCeti.Probability.uniformMeasure 0 1) h₀ h₁ h hSP

/-- For any finite measure $\mu$ on $\mathcal{X} \times \mathrm{Bool} \times \mathrm{Bool}$, each
conditional feature marginal $\mu^X_a$ is a finite measure. -/
instance isFiniteMeasure_condFeatureMarginal (μ : Measure (X × Bool × Bool)) (a : Bool) :
    IsFiniteMeasure (condFeatureMarginal μ a) := by
  rw [condFeatureMarginal_def, condSubgroup_def]
  infer_instance

/-- **Proposition 1** over an arbitrary randomness law $\nu$ specialized
to the conditional feature marginals $\mu^X_0 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{false}$
and $\mu^X_1 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{true}$ of a joint distribution $\mu$ over
$T = (X, A, Y)$. -/
theorem proposition1_joint_of_measure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (μ : Measure (X × Bool × Bool))
    (h₀ h₁ : X → Bool) (h : Ω → X × Bool → Bool) {γ : ℝ}
    (hSP : IsRandStatParityOf ν (condFeatureMarginal μ false) (condFeatureMarginal μ true) h γ) :
    |subPosProb (condFeatureMarginal μ false) h₀ -
        subPosProb (condFeatureMarginal μ true) h₁| - γ ≤
      randTotalDisagreeProbOf ν (condFeatureMarginal μ false) (condFeatureMarginal μ true)
        h h₀ h₁ :=
  proposition1_of_measure ν h₀ h₁ h hSP

/-- **Proposition 1** specialized directly to the conditional feature
marginals $\mu^X_0 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{false}$ and
$\mu^X_1 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{true}$ of a joint distribution $\mu$ over
$T = (X, A, Y)$. -/
theorem proposition1_joint (μ : Measure (X × Bool × Bool))
    (h₀ h₁ : X → Bool) (h : ℝ → X × Bool → Bool) {γ : ℝ}
    (hSP : IsRandStatParity (condFeatureMarginal μ false) (condFeatureMarginal μ true) h γ) :
    |subPosProb (condFeatureMarginal μ false) h₀ -
        subPosProb (condFeatureMarginal μ true) h₁| - γ ≤
      randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true) h h₀ h₁ :=
  proposition1 h₀ h₁ h hSP

end Proposition1

end Papers.arxiv_2402_15603
