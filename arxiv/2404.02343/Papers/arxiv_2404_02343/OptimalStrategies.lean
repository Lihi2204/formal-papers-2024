module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02343.Duality

import Mathlib.Tactic.FinCases

/-!
# Characterization of Optimal Measures and Strategies

This module formalizes the characterization of optimal pricing measures and semi-static
superhedging strategies from Section 3 of `arXiv:2404.02343v1`:
the sound sufficiency direction `(1) ⇒ (2)` characterizing optimal pricing measures via
`μ⋆`-a.e. replicating superhedging strategies, the converse deduction of `μ⋆`-a.e. replication
when primal attainment holds, and two sharp repaired equivalences (both under primal attainment in
`C_b(ℝ)` and unconditionally via `L¹(μ⋆)` `ε`-replication) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.strategyCost_eq_superhedgingPrice_of_ae_eq`,
  `Papers.arxiv_2404_02343.integral_eq_superhedgingPrice_of_ae_eq`, and
  `Papers.arxiv_2404_02343.ae_eq_of_strategyCost_eq_integral`: sufficiency of `μ⋆`-a.e.
  replication for optimality and converse `μ⋆`-a.e. replication from cost-integral equality.
* `Papers.arxiv_2404_02343.exists_strategy_ae_eq_iff_integral_eq`: exact equivalence between
  `μ⋆`-a.e. replication and optimality of `μ⋆` when primal attainment holds in `Θ(f)`.
* `Papers.arxiv_2404_02343.forall_pos_exists_strategy_integral_abs_sub_lt_iff`: unconditional
  characterization of optimal pricing measures via `L¹(μ⋆)` `ε`-replication without assuming
  primal attainment.
* `Papers.arxiv_2404_02343.measurableStrategyPayoff`,
  `Papers.arxiv_2404_02343.measurableSuperhedgingStrategies`,
  `Papers.arxiv_2404_02343.measurableStrategyCost`, and
  `Papers.arxiv_2404_02343.exists_measurableStrategy_ae_eq_iff_integral_eq`: relaxed
  `L¹(ν)` Borel semi-static strategies and exact optimality equivalence under `L¹(ν)` attainment.

## Source correspondence

Formalizes Section 3 (`\label{sec:optimal}`, lines 771–812) of
`main.tex` (`arXiv:2404.02343v1`). See
`Papers.arxiv-2404.02343.StaircaseCounterexample` for the 2-asset counterexample refuting
primal attainment in `C_b(ℝ)` and the unrepaired necessity direction `(2) ⇒ (1)`.

## Formalization Notes

* Section 3 (`\label{sec:optimal}`, `arXiv:2404.02343v1`, lines 775–789): Lines 775–776 cite
  Bartl, Cheridito, Kupper, and Tangpi (2017, Proposition 2.8) to obtain primal attainment in
  `Θ(f)` with continuous bounded components `ψ⋆ j ∈ C_b(ℝ)`, and the Proposition on lines
  779–789 states unconditionally that optimality `Φ(f) = ∫ f dμ⋆` implies existence of a
  `μ⋆`-a.e. replicating strategy `(ψ, b) ∈ Θ(f)`. The counterexample in
  `Papers.arxiv-2404.02343.StaircaseCounterexample` satisfies all standing, no-arbitrage, and
  coercivity assumptions while failing both primal attainment in `Θ(f)` and `(2) ⇒ (1)`.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Sound Sufficiency and Sharp Repaired Characterizations -/

private lemma integral_strategyPayoff_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ consistentMeasures ν φ p)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    ∫ x, strategyPayoff φ ψ b x ∂μ = strategyCost ν p ψ b := by
  rw [mem_consistentMeasures_iff] at hμ
  rcases hμ with ⟨_, hmarg, hint⟩
  let f₁ : (Fin d → ℝ) →ᵇ ℝ :=
    ∑ j : Fin d, (ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩
  let f₂ : (Fin d → ℝ) →ᵇ ℝ := ∑ i : ι, b i • φ i
  have hpayoff : strategyPayoff φ ψ b = f₁ + f₂ := strategyPayoff_def φ ψ b
  rw [hpayoff]
  have hadd : ∫ x, (f₁ + f₂) x ∂μ = (∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ := by
    simpa only [add_apply] using integral_add (f₁.integrable μ) (f₂.integrable μ)
  rw [hadd]
  have hf₁ : ∫ x, f₁ x ∂μ = ∑ j : Fin d, ∫ y, ψ j y ∂(ν j) := by
    have hsum : ∀ x, f₁ x =
        ∑ j : Fin d, ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩) x :=
      fun x ↦ by simp [f₁]
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩).integrable μ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hmarg j]
    exact (integral_map (measurable_pi_apply j).aemeasurable
      (ψ j).continuous.aestronglyMeasurable).symm
  have hf₂ : ∫ x, f₂ x ∂μ = ∑ i : ι, b i * p i := by
    have hsum : ∀ x, f₂ x = ∑ i : ι, (b i • φ i) x := fun x ↦ by simp [f₂]
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (b i • φ i).integrable μ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rw [integral_const_mul, hint i]
  rw [hf₁, hf₂, strategyCost_def]

/-- Existence of a consistent pricing measure implies absence of uniform strong arbitrage. -/
theorem noArbitrage_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ consistentMeasures ν φ p) :
    ¬ ExistsUniformStrongArbitrage ν φ p := by
  rintro ⟨ψ, b, ε, hε, hsuper, hcost⟩
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hle := integral_le_strategyCost_of_mem_consistentMeasures hμ hsuper
  have hint : ∫ x, BoundedContinuousFunction.const (Fin d → ℝ) ε x ∂μ = ε := by
    simp
  linarith

/-- If a superhedging strategy `(ψ, b) ∈ superhedgingStrategies φ f` replicates `f`
`μ₀`-almost everywhere for a consistent pricing measure `μ₀`, then its initial cost equals
`superhedgingPrice ν φ p f`. -/
theorem strategyCost_eq_superhedgingPrice_of_ae_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ}
    {μ₀ : Measure (Fin d → ℝ)} {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ}
    (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (hsb : (ψ, b) ∈ superhedgingStrategies φ f)
    (hae : ∀ᵐ x ∂μ₀, strategyPayoff φ ψ b x = f x) :
    strategyCost ν p ψ b = superhedgingPrice ν φ p f := by
  have hna : ¬ ExistsUniformStrongArbitrage ν φ p := noArbitrage_of_mem hμ
  have hprice_le : superhedgingPrice ν φ p f ≤ strategyCost ν p ψ b := by
    rw [superhedgingPrice_def]
    exact csInf_le (bddBelow_strategyCost_image hd hna f) ⟨(ψ, b), hsb, rfl⟩
  have hint_le : ∫ x, f x ∂μ₀ ≤ superhedgingPrice ν φ p f := by
    rw [superhedgingPrice_def]
    refine le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) ?_
    rintro _ ⟨⟨ψ', b'⟩, hsb', rfl⟩
    exact integral_le_strategyCost_of_mem_consistentMeasures hμ hsb'
  have hcost_eq : strategyCost ν p ψ b = ∫ x, f x ∂μ₀ :=
    (integral_strategyPayoff_of_mem hμ ψ b).symm.trans (integral_congr_ae hae)
  linarith

/-- **Section 3 Proposition, Direction `(1) ⇒ (2)`**: if there exists a superhedging strategy
`(ψ, b) ∈ superhedgingStrategies φ f` that replicates `f` `μ₀`-almost everywhere for a
consistent pricing measure `μ₀`, then `μ₀` is optimal (`superhedgingPrice ν φ p f = ∫ f dμ₀`). -/
theorem integral_eq_superhedgingPrice_of_ae_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ}
    {μ₀ : Measure (Fin d → ℝ)} {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ}
    (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (hsb : (ψ, b) ∈ superhedgingStrategies φ f)
    (hae : ∀ᵐ x ∂μ₀, strategyPayoff φ ψ b x = f x) :
    superhedgingPrice ν φ p f = ∫ x, f x ∂μ₀ := by
  have hcost_price := strategyCost_eq_superhedgingPrice_of_ae_eq hd hμ hsb hae
  have hcost_int : strategyCost ν p ψ b = ∫ x, f x ∂μ₀ :=
    (integral_strategyPayoff_of_mem hμ ψ b).symm.trans (integral_congr_ae hae)
  exact hcost_price.symm.trans hcost_int

/-- If a superhedging strategy `(ψ, b) ∈ superhedgingStrategies φ f` has cost equal to
`∫ x, f x ∂μ₀` for a consistent pricing measure `μ₀`, then `(ψ, b)` replicates `f`
`μ₀`-almost everywhere. -/
theorem ae_eq_of_strategyCost_eq_integral {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {f : (Fin d → ℝ) →ᵇ ℝ} {μ₀ : Measure (Fin d → ℝ)}
    {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ}
    (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (hsb : (ψ, b) ∈ superhedgingStrategies φ f)
    (hcost : strategyCost ν p ψ b = ∫ x, f x ∂μ₀) :
    ∀ᵐ x ∂μ₀, strategyPayoff φ ψ b x = f x := by
  have : IsProbabilityMeasure μ₀ := hμ.1
  have hnonneg : 0 ≤ᵐ[μ₀] fun x ↦ strategyPayoff φ ψ b x - f x :=
    ae_of_all μ₀ fun x ↦ sub_nonneg.mpr (hsb x)
  have hint0 : ∫ x, (strategyPayoff φ ψ b x - f x) ∂μ₀ = 0 := by
    rw [integral_sub ((strategyPayoff φ ψ b).integrable μ₀) (f.integrable μ₀),
      integral_strategyPayoff_of_mem hμ ψ b, hcost, sub_self]
  have hae0 : (fun x ↦ strategyPayoff φ ψ b x - f x) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg
      (((strategyPayoff φ ψ b).integrable μ₀).sub (f.integrable μ₀))).mp hint0
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp hx

/-- **Sharp Repair 1 (Equivalence under Primal Attainment)**: when primal attainment holds in
`superhedgingStrategies φ f`, a consistent pricing measure `μ₀` is optimal if and only if
there exists a strategy in `superhedgingStrategies φ f` replicating `f` `μ₀`-almost
everywhere. -/
theorem exists_strategy_ae_eq_iff_integral_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ}
    {μ₀ : Measure (Fin d → ℝ)} (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (hatt : ∃ sb ∈ superhedgingStrategies φ f,
      strategyCost ν p sb.1 sb.2 = superhedgingPrice ν φ p f) :
    (∃ sb ∈ superhedgingStrategies φ f,
      ∀ᵐ x ∂μ₀, strategyPayoff φ sb.1 sb.2 x = f x) ↔
      superhedgingPrice ν φ p f = ∫ x, f x ∂μ₀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨ψ, b⟩, hsb, hae⟩
    exact integral_eq_superhedgingPrice_of_ae_eq hd hμ hsb hae
  · intro hprice
    obtain ⟨⟨ψ, b⟩, hsb, hcost⟩ := hatt
    exact ⟨(ψ, b), hsb, ae_eq_of_strategyCost_eq_integral hμ hsb (hcost.trans hprice)⟩

/-- **Sharp Repair 2 (Unconditional `ε`-Replication Characterization)**: without assuming primal
attainment in `superhedgingStrategies φ f`, a consistent pricing measure `μ₀` is optimal if
and only if for every `ε > 0`, there exists a superhedging strategy in
`superhedgingStrategies φ f` whose `L¹(μ₀)` replication error is strictly less than `ε`. -/
theorem forall_pos_exists_strategy_integral_abs_sub_lt_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {μ₀ : Measure (Fin d → ℝ)} (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (f : (Fin d → ℝ) →ᵇ ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ sb ∈ superhedgingStrategies φ f,
      ∫ x, |strategyPayoff φ sb.1 sb.2 x - f x| ∂μ₀ < ε) ↔
      superhedgingPrice ν φ p f = ∫ x, f x ∂μ₀ := by
  have : IsProbabilityMeasure μ₀ := hμ.1
  have hna : ¬ ExistsUniformStrongArbitrage ν φ p := noArbitrage_of_mem hμ
  have hint_le : ∫ x, f x ∂μ₀ ≤ superhedgingPrice ν φ p f := by
    rw [superhedgingPrice_def]
    refine le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) ?_
    rintro _ ⟨⟨ψ, b⟩, hsb, rfl⟩
    exact integral_le_strategyCost_of_mem_consistentMeasures hμ hsb
  have habs_eq : ∀ ψ : Fin d → (ℝ →ᵇ ℝ), ∀ b : ι → ℝ,
      (ψ, b) ∈ superhedgingStrategies φ f →
      ∫ x, |strategyPayoff φ ψ b x - f x| ∂μ₀ = strategyCost ν p ψ b - ∫ x, f x ∂μ₀ := by
    intro ψ b hsb
    have hcongr : ∫ x, |strategyPayoff φ ψ b x - f x| ∂μ₀ =
        ∫ x, (strategyPayoff φ ψ b x - f x) ∂μ₀ := by
      refine integral_congr_ae (ae_of_all μ₀ fun x ↦ ?_)
      exact abs_of_nonneg (sub_nonneg.mpr (hsb x))
    rw [hcongr, integral_sub ((strategyPayoff φ ψ b).integrable μ₀) (f.integrable μ₀),
      integral_strategyPayoff_of_mem hμ ψ b]
  refine ⟨fun hrep ↦ ?_, fun hprice ε hε ↦ ?_⟩
  · refine le_antisymm ?_ hint_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨⟨ψ, b⟩, hsb, hlt⟩ := hrep ε hε
    rw [habs_eq ψ b hsb] at hlt
    have hprice_le : superhedgingPrice ν φ p f ≤ strategyCost ν p ψ b := by
      rw [superhedgingPrice_def]
      exact csInf_le (bddBelow_strategyCost_image hd hna f) ⟨(ψ, b), hsb, rfl⟩
    linarith
  · rw [superhedgingPrice_def] at hprice
    obtain ⟨_, ⟨⟨ψ, b⟩, hsb, rfl⟩, hcost_lt⟩ :=
      exists_lt_of_csInf_lt ((superhedgingStrategies_nonempty hd φ f).image _)
        (hprice ▸ lt_add_of_pos_right (∫ x, f x ∂μ₀) hε)
    refine ⟨(ψ, b), hsb, ?_⟩
    rw [habs_eq ψ b hsb]
    linarith

/-! ### Relaxed `L¹(ν)` Borel Semi-Static Strategies (Bartl et al. Setting) -/

/-- Pointwise payoff of a Borel-measurable semi-static strategy `(ψ, b)` with general legs
`ψ : Fin d → ℝ → ℝ`. -/
def measurableStrategyPayoff {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, ψ j (x j)) + ∑ i : ι, b i * φ i x

/-- Definitional equation for `measurableStrategyPayoff`. -/
@[simp, grind =]
theorem measurableStrategyPayoff_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) (x : Fin d → ℝ) :
    measurableStrategyPayoff φ ψ b x = (∑ j : Fin d, ψ j (x j)) + ∑ i : ι, b i * φ i x := by
  rfl

/-- Relaxed `L¹(ν)` Borel superhedging strategies `(ψ, b)`: each single-asset leg `ψ j` is Borel
measurable and `ν j`-integrable, and the portfolio payoff dominates `f` pointwise. -/
@[expose]
def measurableSuperhedgingStrategies {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    Set ((Fin d → ℝ → ℝ) × (ι → ℝ)) :=
  {sb | (∀ j, Measurable (sb.1 j)) ∧ (∀ j, Integrable (sb.1 j) (ν j)) ∧
    ∀ x, f x ≤ measurableStrategyPayoff φ sb.1 sb.2 x}

/-- Membership characterization for `measurableSuperhedgingStrategies`. -/
@[simp, grind =]
theorem mem_measurableSuperhedgingStrategies_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    (sb : (Fin d → ℝ → ℝ) × (ι → ℝ)) :
    sb ∈ measurableSuperhedgingStrategies ν φ f ↔
      (∀ j, Measurable (sb.1 j)) ∧ (∀ j, Integrable (sb.1 j) (ν j)) ∧
        ∀ x, f x ≤ measurableStrategyPayoff φ sb.1 sb.2 x := by
  rfl

/-- Initial cost of a Borel semi-static strategy `(ψ, b)` under marginals `ν` and prices `p`. -/
def measurableStrategyCost {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (p : ι → ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) : ℝ :=
  (∑ j : Fin d, ∫ y, ψ j y ∂(ν j)) + ∑ i : ι, b i * p i

/-- Definitional equation for `measurableStrategyCost`. -/
theorem measurableStrategyCost_def {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (p : ι → ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) :
    measurableStrategyCost ν p ψ b = (∑ j : Fin d, ∫ y, ψ j y ∂(ν j)) + ∑ i : ι, b i * p i := by
  rfl

private lemma integrable_measurableStrategyPayoff_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ consistentMeasures ν φ p)
    {ψ : Fin d → ℝ → ℝ} (hint_ψ : ∀ j, Integrable (ψ j) (ν j)) (b : ι → ℝ) :
    Integrable (measurableStrategyPayoff φ ψ b) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hmarg := hμ.2.1
  refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).add
    (integrable_finsetSum Finset.univ fun i _ ↦ ((φ i).integrable μ).const_mul (b i))
  have hi : Integrable (ψ j) (μ.map (Function.eval j)) := by rw [hmarg j]; exact hint_ψ j
  exact hi.comp_measurable (measurable_pi_apply j)

private lemma integral_measurableStrategyPayoff_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ consistentMeasures ν φ p)
    {ψ : Fin d → ℝ → ℝ} (hmeas : ∀ j, Measurable (ψ j))
    (hint_ψ : ∀ j, Integrable (ψ j) (ν j)) (b : ι → ℝ) :
    ∫ x, measurableStrategyPayoff φ ψ b x ∂μ = measurableStrategyCost ν p ψ b := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases hμ with ⟨_, hmarg, hint_φ⟩
  have h1 : Integrable (fun x : Fin d → ℝ ↦ ∑ j : Fin d, ψ j (x j)) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      have hi : Integrable (ψ j) (μ.map (Function.eval j)) := by rw [hmarg j]; exact hint_ψ j
      exact hi.comp_measurable (measurable_pi_apply j)
  have h2 : Integrable (fun x : Fin d → ℝ ↦ ∑ i : ι, b i * φ i x) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((φ i).integrable μ).const_mul (b i)
  change ∫ x, ((∑ j : Fin d, ψ j (x j)) + ∑ i : ι, b i * φ i x) ∂μ = _
  rw [integral_add h1 h2,
    integral_finsetSum Finset.univ (fun j _ ↦ by
      have hi : Integrable (ψ j) (μ.map (Function.eval j)) := by rw [hmarg j]; exact hint_ψ j
      exact hi.comp_measurable (measurable_pi_apply j)),
    integral_finsetSum Finset.univ (fun i _ ↦ ((φ i).integrable μ).const_mul (b i)),
    measurableStrategyCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hmarg j]
    exact (integral_map (measurable_pi_apply j).aemeasurable
      (hmeas j).aestronglyMeasurable).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hint_φ i]

/-- **Sharp Repair 3 (Equivalence in the Relaxed `L¹(ν)` Borel Strategy Class)**: when the
superhedging price `Φ(f)` is attained by an integrable Borel strategy in
`measurableSuperhedgingStrategies ν φ f` (as in Bartl et al. 2017, Proposition 2.8), a consistent
pricing measure `μ₀` is optimal (`Φ(f) = ∫ f dμ₀`) if and only if there exists a strategy in
`measurableSuperhedgingStrategies ν φ f` replicating `f` `μ₀`-almost everywhere. -/
theorem exists_measurableStrategy_ae_eq_iff_integral_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ}
    {μ₀ : Measure (Fin d → ℝ)} (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (hatt : ∃ sb ∈ measurableSuperhedgingStrategies ν φ f,
      measurableStrategyCost ν p sb.1 sb.2 = superhedgingPrice ν φ p f) :
    (∃ sb ∈ measurableSuperhedgingStrategies ν φ f,
      ∀ᵐ x ∂μ₀, measurableStrategyPayoff φ sb.1 sb.2 x = f x) ↔
      superhedgingPrice ν φ p f = ∫ x, f x ∂μ₀ := by
  have : IsProbabilityMeasure μ₀ := hμ.1
  have hna : ¬ ExistsUniformStrongArbitrage ν φ p := noArbitrage_of_mem hμ
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨ψ, b⟩, ⟨hmeas, hint_ψ, hdom⟩, hae⟩
    have hcost_int : measurableStrategyCost ν p ψ b = ∫ x, f x ∂μ₀ :=
      (integral_measurableStrategyPayoff_of_mem hμ hmeas hint_ψ b).symm.trans
        (integral_congr_ae hae)
    obtain ⟨μ_max, hμ_max, _, hprice_max⟩ :=
      exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hna f
    have : IsProbabilityMeasure μ_max := hμ_max.1
    have hle_max : ∫ x, f x ∂μ_max ≤ measurableStrategyCost ν p ψ b :=
      (integral_mono (f.integrable μ_max)
        (integrable_measurableStrategyPayoff_of_mem hμ_max hint_ψ b) hdom).trans_eq
        (integral_measurableStrategyPayoff_of_mem hμ_max hmeas hint_ψ b)
    have hint_le : ∫ x, f x ∂μ₀ ≤ superhedgingPrice ν φ p f := by
      rw [superhedgingPrice_def]
      refine le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) ?_
      rintro _ ⟨⟨ψ', b'⟩, hsb', rfl⟩
      exact integral_le_strategyCost_of_mem_consistentMeasures hμ hsb'
    linarith
  · intro hprice
    obtain ⟨⟨ψ, b⟩, ⟨hmeas, hint_ψ, hdom⟩, hcost⟩ := hatt
    refine ⟨(ψ, b), ⟨hmeas, hint_ψ, hdom⟩, ?_⟩
    have hnonneg : 0 ≤ᵐ[μ₀] fun x ↦ measurableStrategyPayoff φ ψ b x - f x :=
      ae_of_all μ₀ fun x ↦ sub_nonneg.mpr (hdom x)
    have hint0 : ∫ x, (measurableStrategyPayoff φ ψ b x - f x) ∂μ₀ = 0 := by
      rw [integral_sub (integrable_measurableStrategyPayoff_of_mem hμ hint_ψ b)
        (f.integrable μ₀), integral_measurableStrategyPayoff_of_mem hμ hmeas hint_ψ b,
        hcost, hprice, sub_self]
    have hae0 : (fun x ↦ measurableStrategyPayoff φ ψ b x - f x) =ᵐ[μ₀] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg
        ((integrable_measurableStrategyPayoff_of_mem hμ hint_ψ b).sub
          (f.integrable μ₀))).mp hint0
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp hx

end Papers.arxiv_2404_02343

end
