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

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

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
* `Papers.arxiv_2404_02343.IsDerivativePortfolioCoercive`,
  `Papers.arxiv_2404_02343.isDerivativePortfolioCoercive_def`,
  `Papers.arxiv_2404_02343.exists_measurableStrategy_attaining_of_coercive`, and
  `Papers.arxiv_2404_02343.exists_measurableStrategy_ae_eq_iff_integral_eq_of_coercive`:
  derivative portfolio coercivity, primal attainment in `measurableSuperhedgingStrategies`,
  and the resulting optimality characterization without an external attainment hypothesis.

## Source correspondence

Formalizes Section 3 (lines 771–812) of `main.tex` (`arXiv:2404.02343v1`). See
`Papers.arxiv_2404_02343.StaircaseCounterexample` for the 2-asset counterexample refuting
primal attainment in `C_b(ℝ)` and the unrepaired necessity direction `(2) ⇒ (1)`.

## Formalization Notes

* Section 3 (Proposition 3.1, `arXiv:2404.02343v1`, lines 775–789): Lines 775–776 cite
  Bartl, Kupper, Lux, Papapantoleon, and Eckstein (2022, Proposition 2.8) to obtain primal
  attainment in `Θ(f)` with continuous bounded components `ψ⋆ j ∈ C_b(ℝ)`, and the Proposition
  on lines 779–789 states unconditionally that optimality `Φ(f) = ∫ f dμ⋆` implies existence of a
  `μ⋆`-a.e. replicating strategy `(ψ, b) ∈ Θ(f)`. The counterexample in
  `Papers.arxiv_2404_02343.StaircaseCounterexample` satisfies all standing, no-arbitrage, and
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
`measurableSuperhedgingStrategies ν φ f` (as in Bartl et al. 2022, Proposition 2.8), a consistent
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

/-! ### Coercivity and Primal Attainment in the Relaxed `L¹(ν)` Borel Strategy Class -/

/-- Derivative portfolio coercivity for `(ν, φ, p)`: for every nonzero derivative position
`b : ι → ℝ`, there exists a probability coupling `μ` of the marginals `ν` whose expected
portfolio payoff `∑ i, b i * ∫ φ i dμ` is strictly less than its market price
`∑ i, b i * p i`. -/
@[expose]
def IsDerivativePortfolioCoercive {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) : Prop :=
  ∀ b : ι → ℝ, b ≠ 0 →
    ∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧
      (∀ j, μ.map (Function.eval j) = ν j) ∧
      (∑ i, b i * ∫ x, φ i x ∂μ) < ∑ i, b i * p i

/-- Definitional equivalence for `IsDerivativePortfolioCoercive`. -/
theorem isDerivativePortfolioCoercive_def {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) :
    IsDerivativePortfolioCoercive ν φ p ↔
      ∀ b : ι → ℝ, b ≠ 0 →
        ∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧
          (∀ j, μ.map (Function.eval j) = ν j) ∧
          (∑ i, b i * ∫ x, φ i x ∂μ) < ∑ i, b i * p i := by
  rfl

private lemma integral_strategyPayoff_of_marginal {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] (hmarg : ∀ j, μ.map (Function.eval j) = ν j)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    ∫ x, strategyPayoff φ ψ b x ∂μ =
      (∑ j : Fin d, ∫ y, ψ j y ∂(ν j)) + ∑ i : ι, b i * ∫ x, φ i x ∂μ := by
  let f₁ : (Fin d → ℝ) →ᵇ ℝ :=
    ∑ j : Fin d, (ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩
  let f₂ : (Fin d → ℝ) →ᵇ ℝ := ∑ i : ι, b i • φ i
  have hpayoff : strategyPayoff φ ψ b = f₁ + f₂ := strategyPayoff_def φ ψ b
  rw [hpayoff]
  have hadd : ∫ x, (f₁ + f₂) x ∂μ = (∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ := by
    simpa only [add_apply] using integral_add (f₁.integrable μ) (f₂.integrable μ)
  rw [hadd]
  congr 1
  · have hsum : ∀ x, f₁ x =
        ∑ j : Fin d, ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩) x :=
      fun x ↦ by simp [f₁]
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩).integrable μ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hmarg j]
    exact (integral_map (measurable_pi_apply j).aemeasurable
      (ψ j).continuous.aestronglyMeasurable).symm
  · have hsum : ∀ x, f₂ x = ∑ i : ι, (b i • φ i) x := fun x ↦ by simp [f₂]
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (b i • φ i).integrable μ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, integral_const_mul]

private lemma exists_minimizing_seq_superhedging {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ}
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ (ψ : ℕ → Fin d → (ℝ →ᵇ ℝ)) (b : ℕ → ι → ℝ),
      (∀ n, (ψ n, b n) ∈ superhedgingStrategies φ f) ∧
      ∀ n, strategyCost ν p (ψ n) (b n) < superhedgingPrice ν φ p f + 1 / ((n : ℝ) + 1) := by
  have hchoose : ∀ n : ℕ, ∃ sb ∈ superhedgingStrategies φ f,
      strategyCost ν p sb.1 sb.2 < superhedgingPrice ν φ p f + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : superhedgingPrice ν φ p f < superhedgingPrice ν φ p f + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    rw [superhedgingPrice_def] at hlt
    obtain ⟨_, ⟨sb, hsb, rfl⟩, hcost⟩ :=
      exists_lt_of_csInf_lt ((superhedgingStrategies_nonempty hd φ f).image _) hlt
    exact ⟨sb, hsb, by rw [superhedgingPrice_def]; exact hcost⟩
  choose sb hsb hcost using hchoose
  exact ⟨fun n ↦ (sb n).1, fun n ↦ (sb n).2, hsb, hcost⟩

private lemma isBounded_positions_of_coercive {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ}
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hcoerc : IsDerivativePortfolioCoercive ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ)
    {ψ : ℕ → Fin d → (ℝ →ᵇ ℝ)} {b : ℕ → ι → ℝ}
    (hsuper : ∀ n, (ψ n, b n) ∈ superhedgingStrategies φ f) {C : ℝ}
    (hcost : ∀ n, strategyCost ν p (ψ n) (b n) ≤ C) :
    Bornology.IsBounded (Set.range b) := by
  by_contra hnb
  have hunb : ∀ (m : ℕ) (R : ℝ), ∃ n, m < n ∧ R < ‖b n‖ := by
    intro m R
    by_contra hle
    push Not at hle
    let R' : ℝ := max R (∑ k ∈ Finset.range (m + 1), ‖b k‖)
    refine hnb (isBounded_iff_forall_norm_le.mpr ⟨R', ?_⟩)
    rintro _ ⟨n, rfl⟩
    by_cases hn : m < n
    · exact (hle n hn).trans (le_max_left _ _)
    · have hmem : n ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hn))
      have hsum : ‖b n‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖b k‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (b k)) hmem
      exact hsum.trans (le_max_right _ _)
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hunb 0 1))
    (fun k prev ↦ Classical.choose (hunb prev ((k : ℝ) + 2)))
  have hstep_lt : ∀ k, step k < step (k + 1) := fun k ↦
    (Classical.choose_spec (hunb (step k) ((k : ℝ) + 2))).1
  have hstep_strict : StrictMono step := strictMono_nat_of_lt_succ hstep_lt
  have hstep_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖b (step k)‖ := by
    intro k
    cases k with
    | zero => simpa [step] using (Classical.choose_spec (hunb 0 1)).2
    | succ k =>
      have hspec := (Classical.choose_spec (hunb (step k) ((k : ℝ) + 2))).2
      simpa [step, Nat.cast_add, Nat.cast_one, add_assoc] using by linarith
  let u : ℕ → ι → ℝ := fun k ↦ ‖b (step k)‖⁻¹ • b (step k)
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    intro k
    have hpos : 0 < ‖b (step k)‖ := lt_trans (by positivity) (hstep_norm k)
    simp only [u, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  obtain ⟨u_lim, hu_mem, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hu_sphere
  have hu_ne : u_lim ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu_mem
    norm_num at hu_mem
  obtain ⟨μ, hprob, hmarg, hcoerc_lt⟩ := hcoerc u_lim hu_ne
  have hineq : ∀ k : ℕ,
      (∫ x, f x ∂μ - C) * ‖b (step (σ k))‖⁻¹ ≤
        ∑ i : ι, u (σ k) i * (∫ x, φ i x ∂μ - p i) := by
    intro k
    let n := step (σ k)
    have hpos : 0 < ‖b n‖ := lt_trans (by positivity) (hstep_norm (σ k))
    have hmono : ∫ x, f x ∂μ ≤ ∫ x, strategyPayoff φ (ψ n) (b n) x ∂μ :=
      integral_mono (f.integrable μ) ((strategyPayoff φ (ψ n) (b n)).integrable μ) (hsuper n)
    rw [integral_strategyPayoff_of_marginal hmarg] at hmono
    have hcost_n := hcost n
    rw [strategyCost_def] at hcost_n
    have hdiff : ∫ x, f x ∂μ - C ≤ ∑ i : ι, b n i * (∫ x, φ i x ∂μ - p i) := by
      calc ∫ x, f x ∂μ - C
          ≤ (∑ j, ∫ y, ψ n j y ∂(ν j) + ∑ i, b n i * ∫ x, φ i x ∂μ) -
              (∑ j, ∫ y, ψ n j y ∂(ν j) + ∑ i, b n i * p i) := sub_le_sub hmono hcost_n
        _ = ∑ i : ι, b n i * (∫ x, φ i x ∂μ - p i) := by
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    have hmul := mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr hpos.le)
    refine hmul.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, n, Pi.smul_apply, smul_eq_mul]
    ring
  have hinv_lim : Tendsto (fun k ↦ (∫ x, f x ∂μ - C) * ‖b (step (σ k))‖⁻¹) atTop (𝓝 0) := by
    have hnorm_top : Tendsto (fun k ↦ ‖b (step (σ k))‖) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun R ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt R
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 : (N : ℝ) ≤ (σ k : ℝ) + 1 := by
        have hle : N ≤ σ k := hk.trans (hσ_mono.id_le k)
        exact_mod_cast le_trans hle (Nat.le_succ _)
      exact (hN.le.trans h1).trans (hstep_norm (σ k)).le
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm_top)
  have hrhs_lim : Tendsto (fun k ↦ ∑ i : ι, u (σ k) i * (∫ x, φ i x ∂μ - p i)) atTop
      (𝓝 (∑ i : ι, u_lim i * (∫ x, φ i x ∂μ - p i))) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((continuous_apply i).tendsto u_lim |>.comp hσ_lim).mul_const _
  have hle_lim : 0 ≤ ∑ i : ι, u_lim i * (∫ x, φ i x ∂μ - p i) :=
    le_of_tendsto_of_tendsto hinv_lim hrhs_lim (Eventually.of_forall hineq)
  have hsum_sub : ∑ i : ι, u_lim i * (∫ x, φ i x ∂μ - p i) =
      (∑ i : ι, u_lim i * ∫ x, φ i x ∂μ) - ∑ i : ι, u_lim i * p i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private noncomputable def clampTopBCF (g : ℝ →ᵇ ℝ) (a c : ℝ) (hg : ∀ y, a ≤ g y)
    (hac : a ≤ c) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y ↦ min (g y) c, g.continuous.min continuous_const⟩ (c - a)
    (fun s t ↦ by
      rw [Real.dist_eq]
      change |min (g s) c - min (g t) c| ≤ c - a
      have hs0 : a ≤ min (g s) c := le_min (hg s) hac
      have hs1 : min (g s) c ≤ c := min_le_right _ _
      have ht0 : a ≤ min (g t) c := le_min (hg t) hac
      have ht1 : min (g t) c ≤ c := min_le_right _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma clampTopBCF_apply (g : ℝ →ᵇ ℝ) (a c : ℝ) (hg : ∀ y, a ≤ g y)
    (hac : a ≤ c) (y : ℝ) : clampTopBCF g a c hg hac y = min (g y) c :=
  rfl

private lemma exists_bounded_truncation_of_superhedging {d : ℕ} (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {f_tilde : (Fin d → ℝ) →ᵇ ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f_tilde x| ≤ M)
    {ψ : Fin d → (ℝ →ᵇ ℝ)} (hdom : ∀ x, f_tilde x ≤ ∑ j, ψ j (x j)) :
    ∃ ψ_hat : Fin d → (ℝ →ᵇ ℝ),
      (∀ y, -M ≤ ψ_hat ⟨0, hd⟩ y ∧ ψ_hat ⟨0, hd⟩ y ≤ M) ∧
      (∀ j, j ≠ ⟨0, hd⟩ → ∀ y, 0 ≤ ψ_hat j y ∧ ψ_hat j y ≤ 2 * M) ∧
      (∀ x, f_tilde x ≤ ∑ j, ψ_hat j (x j)) ∧
      (∑ j, ∫ y, ψ_hat j y ∂(ν j) ≤ ∑ j, ∫ y, ψ j y ∂(ν j)) := by
  let j₀ : Fin d := ⟨0, hd⟩
  let m : Fin d → ℝ := fun j ↦ ⨅ y : ℝ, ψ j y
  have hbdd : ∀ j : Fin d, BddBelow (Set.range (ψ j)) := fun j ↦
    ⟨-‖ψ j‖, by
      rintro _ ⟨y, rfl⟩
      exact neg_le_of_abs_le ((ψ j).norm_coe_le_norm y)⟩
  let shift : ℝ := ∑ j ∈ Finset.univ.erase j₀, m j
  let ψ₁ : Fin d → (ℝ →ᵇ ℝ) := fun j ↦
    if j = j₀ then ψ j₀ + BoundedContinuousFunction.const ℝ shift
    else ψ j - BoundedContinuousFunction.const ℝ (m j)
  have hψ₁_sum : ∀ x : Fin d → ℝ, ∑ j : Fin d, ψ₁ j (x j) = ∑ j : Fin d, ψ j (x j) := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ (fun j ↦ ψ j (x j)) (Finset.mem_univ j₀)]
    have h0 : ψ₁ j₀ (x j₀) = ψ j₀ (x j₀) + ∑ j ∈ Finset.univ.erase j₀, m j := by
      simp [ψ₁, shift]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, ψ₁ j (x j) =
        (∑ j ∈ Finset.univ.erase j₀, ψ j (x j)) - ∑ j ∈ Finset.univ.erase j₀, m j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [ψ₁, (Finset.mem_erase.mp hj).1]
    rw [h0, hrest]
    ring
  have hψ₁_nonneg : ∀ j, j ≠ j₀ → ∀ y : ℝ, 0 ≤ ψ₁ j y := by
    intro j hj y
    have hle : m j ≤ ψ j y := ciInf_le (hbdd j) y
    simp only [ψ₁, hj, ↓reduceIte, sub_apply, BoundedContinuousFunction.const_apply]
    linarith
  have hψ₁_j₀_ge : ∀ y₀ : ℝ, -M ≤ ψ₁ j₀ y₀ := by
    intro y₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hchoose : ∀ j : Fin d, j ≠ j₀ → ∃ y : ℝ, ψ₁ j y ≤ ε / (d : ℝ) := by
      intro j hj
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (ψ j))
        (lt_add_of_pos_right (m j) (div_pos hε (Nat.cast_pos.mpr hd)))
      refine ⟨y, ?_⟩
      simp only [ψ₁, hj, ↓reduceIte, sub_apply, BoundedContinuousFunction.const_apply]
      linarith
    choose y_fun hy_fun using fun j : {j : Fin d // j ≠ j₀} ↦ hchoose j.1 j.2
    let x : Fin d → ℝ := fun j ↦ if h : j = j₀ then y₀ else y_fun ⟨j, h⟩
    have hx_j₀ : x j₀ = y₀ := by simp [x]
    have hsum_le : ∑ j ∈ Finset.univ.erase j₀, ψ₁ j (x j) ≤ ε := by
      calc ∑ j ∈ Finset.univ.erase j₀, ψ₁ j (x j)
          ≤ ∑ _ ∈ Finset.univ.erase j₀, (ε / (d : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simpa [x, hj_ne] using hy_fun ⟨j, hj_ne⟩
        _ = ((Finset.univ.erase j₀).card : ℝ) * (ε / (d : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (ε / (d : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hε.le (Nat.cast_nonneg d))
            exact_mod_cast (Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)).le.trans
              (by simp)
        _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hd.ne')
    have hnegM : -M ≤ f_tilde x := neg_le_of_abs_le (hM x)
    have hfx : f_tilde x ≤ ψ₁ j₀ y₀ + ∑ j ∈ Finset.univ.erase j₀, ψ₁ j (x j) := by
      calc f_tilde x ≤ ∑ j, ψ j (x j) := hdom x
        _ = ∑ j, ψ₁ j (x j) := (hψ₁_sum x).symm
        _ = ψ₁ j₀ (x j₀) + ∑ j ∈ Finset.univ.erase j₀, ψ₁ j (x j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        _ = ψ₁ j₀ y₀ + ∑ j ∈ Finset.univ.erase j₀, ψ₁ j (x j) := by rw [hx_j₀]
    linarith
  let ψ_hat : Fin d → (ℝ →ᵇ ℝ) := fun j ↦
    if hj : j = j₀ then clampTopBCF (ψ₁ j₀) (-M) M hψ₁_j₀_ge (by linarith)
    else clampTopBCF (ψ₁ j) 0 (2 * M) (hψ₁_nonneg j hj) (by linarith)
  have hψ_hat_j₀ : ∀ y, ψ_hat j₀ y = min (ψ₁ j₀ y) M := fun y ↦ by
    simp [ψ_hat, clampTopBCF_apply]
  have hψ_hat_ne : ∀ j, j ≠ j₀ → ∀ y, ψ_hat j y = min (ψ₁ j y) (2 * M) := fun j hj y ↦ by
    simp [ψ_hat, hj, clampTopBCF_apply]
  have hψ_hat_j₀_bnd : ∀ y, -M ≤ ψ_hat j₀ y ∧ ψ_hat j₀ y ≤ M := fun y ↦ by
    rw [hψ_hat_j₀]
    exact ⟨le_min (hψ₁_j₀_ge y) (by linarith), min_le_right _ _⟩
  have hψ_hat_ne_bnd : ∀ j, j ≠ j₀ → ∀ y, 0 ≤ ψ_hat j y ∧ ψ_hat j y ≤ 2 * M := fun j hj y ↦ by
    rw [hψ_hat_ne j hj]
    exact ⟨le_min (hψ₁_nonneg j hj y) (by linarith), min_le_right _ _⟩
  refine ⟨ψ_hat, hψ_hat_j₀_bnd, hψ_hat_ne_bnd, ?_, ?_⟩
  · intro x
    have hfx_le_M : f_tilde x ≤ M := (le_abs_self _).trans (hM x)
    by_cases h0 : M ≤ ψ₁ j₀ (x j₀)
    · have hj₀_eq : ψ_hat j₀ (x j₀) = M := by
        rw [hψ_hat_j₀, min_eq_right h0]
      have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, ψ_hat j (x j) :=
        Finset.sum_nonneg fun j hj ↦ (hψ_hat_ne_bnd j (Finset.mem_erase.mp hj).1 (x j)).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀_eq]
      linarith
    · push Not at h0
      by_cases h1 : ∃ j₁ ∈ Finset.univ.erase j₀, 2 * M ≤ ψ₁ j₁ (x j₁)
      · obtain ⟨j₁, hj₁_mem, hj₁_ge⟩ := h1
        have hj₁_ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁_mem).1
        have hj₁_eq : ψ_hat j₁ (x j₁) = 2 * M := by
          rw [hψ_hat_ne j₁ hj₁_ne, min_eq_right hj₁_ge]
        have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase j₀).erase j₁, ψ_hat j (x j) :=
          Finset.sum_nonneg fun j hj ↦
            (hψ_hat_ne_bnd j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (x j)).1
        have hj₀_ge : -M ≤ ψ_hat j₀ (x j₀) := (hψ_hat_j₀_bnd (x j₀)).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun j ↦ ψ_hat j (x j)) hj₁_mem, hj₁_eq]
        linarith
      · push Not at h1
        have heq : ∀ j : Fin d, ψ_hat j (x j) = ψ₁ j (x j) := by
          intro j
          by_cases hj : j = j₀
          · subst hj
            rw [hψ_hat_j₀, min_eq_left h0.le]
          · rw [hψ_hat_ne j hj]
            exact min_eq_left (h1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).le
        simp_rw [heq, hψ₁_sum]
        exact hdom x
  · have hle_ψ₁ : ∀ j : Fin d, ∫ y, ψ_hat j y ∂(ν j) ≤ ∫ y, ψ₁ j y ∂(ν j) := by
      intro j
      refine integral_mono ((ψ_hat j).integrable (ν j)) ((ψ₁ j).integrable (ν j)) fun y ↦ ?_
      by_cases hj : j = j₀
      · subst hj
        rw [hψ_hat_j₀]
        exact min_le_left _ _
      · rw [hψ_hat_ne j hj]
        exact min_le_left _ _
    have hint_eq : ∑ j : Fin d, ∫ y, ψ₁ j y ∂(ν j) = ∑ j : Fin d, ∫ y, ψ j y ∂(ν j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ (fun j ↦ ∫ y, ψ j y ∂(ν j)) (Finset.mem_univ j₀)]
      have h0 : ∫ y, ψ₁ j₀ y ∂(ν j₀) = (∫ y, ψ j₀ y ∂(ν j₀)) + shift := by
        simp only [ψ₁, ↓reduceIte]
        have hadd : ∫ y, (ψ j₀ + BoundedContinuousFunction.const ℝ shift) y ∂(ν j₀) =
            (∫ y, ψ j₀ y ∂(ν j₀)) + ∫ y, BoundedContinuousFunction.const ℝ shift y ∂(ν j₀) := by
          simpa only [add_apply] using
            integral_add ((ψ j₀).integrable (ν j₀))
              ((BoundedContinuousFunction.const ℝ shift).integrable (ν j₀))
        rw [hadd]
        simp [integral_const]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, ∫ y, ψ₁ j y ∂(ν j) =
          (∑ j ∈ Finset.univ.erase j₀, ∫ y, ψ j y ∂(ν j)) - shift := by
        have hterm : ∀ j ∈ Finset.univ.erase j₀,
            ∫ y, ψ₁ j y ∂(ν j) = (∫ y, ψ j y ∂(ν j)) - m j := by
          intro j hj
          have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hfun :
              (ψ₁ j : ℝ → ℝ) = fun y ↦ (ψ j - BoundedContinuousFunction.const ℝ (m j)) y := by
            funext y
            simp [ψ₁, hj_ne]
          rw [hfun]
          have hsub : ∫ y, (ψ j - BoundedContinuousFunction.const ℝ (m j)) y ∂(ν j) =
              (∫ y, ψ j y ∂(ν j)) - ∫ y, BoundedContinuousFunction.const ℝ (m j) y ∂(ν j) := by
            simpa only [sub_apply] using
              integral_sub ((ψ j).integrable (ν j))
                ((BoundedContinuousFunction.const ℝ (m j)).integrable (ν j))
          rw [hsub]
          simp [integral_const]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      rw [h0, hrest]
      ring
    exact (Finset.sum_le_sum fun j _ ↦ hle_ψ₁ j).trans_eq hint_eq

private lemma exists_subseq_forall_tendsto_ae {d : ℕ} {ν : Fin d → Measure ℝ}
    {g : ℕ → Fin d → ℝ → ℝ} {L : Fin d → ℝ → ℝ}
    (hm : ∀ j : Fin d, TendstoInMeasure (ν j) (fun n ↦ g n j) atTop (L j)) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ j : Fin d, ∀ᵐ y ∂(ν j), Tendsto (fun k ↦ g (ρ k) j y) atTop (𝓝 (L j y)) := by
  suffices h : ∀ k : ℕ, k ≤ d → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ j : Fin d, j.val < k → ∀ᵐ y ∂(ν j), Tendsto (fun m ↦ g (ρ m) j y) atTop (𝓝 (L j y)) by
    obtain ⟨ρ, hρ_mono, hρ_ae⟩ := h d le_rfl
    exact ⟨ρ, hρ_mono, fun j ↦ hρ_ae j j.isLt⟩
  intro k hk
  induction k with
  | zero => exact ⟨id, strictMono_id, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ρ, hρ_mono, hρ_ae⟩ := ih (Nat.le_of_succ_le hk)
    let j₁ : Fin d := ⟨k, hk⟩
    have hm_sub : TendstoInMeasure (ν j₁) (fun n ↦ g (ρ n) j₁) atTop (L j₁) := by
      intro ε hε
      exact (hm j₁ ε hε).comp hρ_mono.tendsto_atTop
    obtain ⟨ρ', hρ'_mono, hρ'_ae⟩ := hm_sub.exists_seq_tendsto_ae
    refine ⟨ρ ∘ ρ', hρ_mono.comp hρ'_mono, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
    · filter_upwards [hρ_ae j hj_lt] with y hy
      exact hy.comp hρ'_mono.tendsto_atTop
    · have hj_fin : j = j₁ := Fin.ext hj_eq
      subst hj_fin
      exact hρ'_ae

private lemma measurableSet_tendsto_exists (F : ℕ → ℝ → ℝ) (hF : ∀ k, Measurable (F k)) :
    MeasurableSet {y : ℝ | ∃ c : ℝ, Tendsto (fun k ↦ F k y) atTop (𝓝 c)} := by
  have heq : {y : ℝ | ∃ c : ℝ, Tendsto (fun k ↦ F k y) atTop (𝓝 c)} =
      ⋂ N : ℕ, ⋃ K : ℕ, ⋂ m ≥ K, ⋂ n ≥ K,
        {y : ℝ | |F m y - F n y| ≤ 1 / ((N : ℝ) + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩ N
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (1 / ((N : ℝ) + 1)) (by positivity)
      exact ⟨K, fun m hm n hn ↦ (hK m hm n hn).le⟩
    · intro hcauchy
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      obtain ⟨K, hK⟩ := hcauchy N
      exact ⟨K, fun m hm n hn ↦ lt_of_le_of_lt (hK m hm n hn) hN⟩
  rw [heq]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun K ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le ((hF m).sub (hF n)).norm measurable_const

private lemma exists_l2_convex_comb_of_bounded {d : ℕ} {ν : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] (ψ_hat : ℕ → Fin d → (ℝ →ᵇ ℝ)) (M : ℝ) (hM0 : 0 ≤ M)
    (hbound : ∀ k j y, |ψ_hat k j y| ≤ 2 * M) :
    ∃ (x_lim : PiLp 2 (fun j : Fin d ↦ Lp ℝ 2 (ν j))) (σ : ℕ → ℕ)
      (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      StrictMono σ ∧ (∀ m i, i ∈ s m → 0 ≤ w m i) ∧ (∀ m, ∑ i ∈ s m, w m i = 1) ∧
      ∀ j : Fin d, Tendsto
        (fun m ↦ ∑ i ∈ s m, w m i •
          ((MemLp.of_bound (ψ_hat (σ (m + i)) j).continuous.aestronglyMeasurable (2 * M)
            (Eventually.of_forall fun y ↦ by simpa using hbound (σ (m + i)) j y)).toLp
              (ψ_hat (σ (m + i)) j)))
        atTop (𝓝 (x_lim j)) := by
  let E := PiLp 2 (fun j : Fin d ↦ Lp ℝ 2 (ν j))
  let lpFn : ℕ → ∀ j : Fin d, Lp ℝ 2 (ν j) := fun k j ↦
    (MemLp.of_bound (ψ_hat k j).continuous.aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun y ↦ by simpa using hbound k j y)).toLp (ψ_hat k j)
  let u : ℕ → E := fun k ↦ WithLp.toLp 2 (lpFn k)
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d * (2 * M), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hcoord : ∀ j : Fin d, ‖u k j‖ ≤ 2 * M := by
      intro j
      change ‖lpFn k j‖ ≤ 2 * M
      rw [Lp.norm_toLp]
      have h1 : eLpNorm (ψ_hat k j) 2 (ν j) ≤
          (ν j Set.univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (2 * M) :=
        eLpNorm_le_of_ae_bound (ψ_hat k j).continuous.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by simpa using hbound k j y)
      rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
      calc (eLpNorm (ψ_hat k j) 2 (ν j)).toReal
          ≤ (ENNReal.ofReal (2 * M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = 2 * M := ENNReal.toReal_ofReal (by positivity)
    have hsq : ‖u k‖ ^ 2 ≤ (Real.sqrt d * (2 * M)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ j : Fin d, ‖u k j‖ ^ 2
          ≤ ∑ _j : Fin d, (2 * M) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
        _ = (d : ℝ) * (2 * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu_bdd
  obtain ⟨x_lim, σ, hσ_mono, hσ_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (fun k ↦ Set.mem_range_self k)
  obtain ⟨s, w, hw_nonneg, hw_sum, hw_lim⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hσ_weak
  refine ⟨x_lim, σ, s, w, hσ_mono, hw_nonneg, hw_sum, fun j ↦ ?_⟩
  have hcoord_lim : Tendsto (fun m ↦ (∑ i ∈ s m, w m i • u (σ (m + i))) j) atTop (𝓝 (x_lim j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim)
    have hle := PiLp.norm_apply_le ((∑ i ∈ s m, w m i • u (σ (m + i))) - x_lim) j
    rwa [PiLp.sub_apply] at hle
  have hconv : (fun m ↦ (∑ i ∈ s m, w m i • u (σ (m + i))) j) =
      fun m ↦ ∑ i ∈ s m, w m i • lpFn (σ (m + i)) j := by
    funext m
    change (WithLp.ofLp (∑ i ∈ s m, w m i • u (σ (m + i)))) j =
      ∑ i ∈ s m, w m i • lpFn (σ (m + i)) j
    rw [WithLp.ofLp_sum (p := 2) (V := ∀ j : Fin d, Lp ℝ 2 (ν j)), Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  rw [hconv] at hcoord_lim
  exact hcoord_lim

private lemma exists_ae_convergent_limit_of_bounded {d : ℕ} (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {f_tilde : (Fin d → ℝ) →ᵇ ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f_tilde x| ≤ M)
    (ψ_hat : ℕ → Fin d → (ℝ →ᵇ ℝ))
    (hψ_hat_j₀ : ∀ k y, -M ≤ ψ_hat k ⟨0, hd⟩ y ∧ ψ_hat k ⟨0, hd⟩ y ≤ M)
    (hψ_hat_ne : ∀ k j, j ≠ ⟨0, hd⟩ → ∀ y, 0 ≤ ψ_hat k j y ∧ ψ_hat k j y ≤ 2 * M)
    (hψ_hat_dom : ∀ k x, f_tilde x ≤ ∑ j, ψ_hat k j (x j))
    {C_lim : ℝ} {err : ℕ → ℝ} (herr_lim : Tendsto err atTop (𝓝 0))
    (hψ_hat_cost : ∀ k, ∑ j, ∫ y, ψ_hat k j y ∂(ν j) ≤ C_lim + err k) :
    ∃ ψLim : Fin d → ℝ → ℝ,
      (∀ j, Measurable (ψLim j)) ∧ (∀ j, Integrable (ψLim j) (ν j)) ∧
      (∀ x, f_tilde x ≤ ∑ j, ψLim j (x j)) ∧
      (∑ j, ∫ y, ψLim j y ∂(ν j) ≤ C_lim) := by
  classical
  let j₀ : Fin d := ⟨0, hd⟩
  have hψ_hat_abs : ∀ k j y, |ψ_hat k j y| ≤ 2 * M := by
    intro k j y
    by_cases hj : j = j₀
    · subst hj
      obtain ⟨hl, hu⟩ := hψ_hat_j₀ k y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨hl, hu⟩ := hψ_hat_ne k j hj y
      exact abs_le.mpr ⟨by linarith, hu⟩
  obtain ⟨x_lim, σ, s, w, hσ_mono, hw_nonneg, hw_sum, hw_l2_lim⟩ :=
    exists_l2_convex_comb_of_bounded (ν := ν) ψ_hat M hM0 hψ_hat_abs
  let g : ℕ → Fin d → (ℝ →ᵇ ℝ) := fun m j ↦ ∑ i ∈ s m, w m i • ψ_hat (σ (m + i)) j
  let hmem : ∀ k j, MemLp (ψ_hat k j) 2 (ν j) := fun k j ↦
    MemLp.of_bound (ψ_hat k j).continuous.aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun y ↦ by simpa using hψ_hat_abs k j y)
  let lpFn : ℕ → ∀ j : Fin d, Lp ℝ 2 (ν j) := fun k j ↦ (hmem k j).toLp (ψ_hat k j)
  let v : ℕ → ∀ j : Fin d, Lp ℝ 2 (ν j) := fun m j ↦ ∑ i ∈ s m, w m i • lpFn (σ (m + i)) j
  have hv_ae_eq : ∀ m j, ((v m j : ℝ → ℝ)) =ᵐ[ν j] g m j := by
    intro m j
    have hterm : ∀ i ∈ s m,
        ((w m i • lpFn (σ (m + i)) j : Lp ℝ 2 (ν j)) : ℝ → ℝ) =ᵐ[ν j]
          fun y ↦ w m i * ψ_hat (σ (m + i)) j y := by
      intro i _
      refine (Lp.coeFn_smul (w m i) _).trans ?_
      filter_upwards [(hmem (σ (m + i)) j).coeFn_toLp] with y hy
      rw [Pi.smul_apply, smul_eq_mul, hy]
    refine (Lp.coeFn_finsetSum (s m) fun i ↦ w m i • lpFn (σ (m + i)) j).trans ?_
    have hall : ∀ᵐ y ∂(ν j), ∀ i ∈ s m,
        ((w m i • lpFn (σ (m + i)) j : Lp ℝ 2 (ν j)) : ℝ → ℝ) y =
          w m i * ψ_hat (σ (m + i)) j y :=
      (ae_ball_iff (s m).countable_toSet).mpr hterm
    filter_upwards [hall] with y hy
    simp only [Finset.sum_apply, g, FunLike.coe_sum, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl hy
  have hm_v : ∀ j : Fin d, TendstoInMeasure (ν j) (fun m ↦ (v m j : ℝ → ℝ)) atTop (x_lim j) :=
    fun j ↦ tendstoInMeasure_of_tendsto_Lp (hw_l2_lim j)
  obtain ⟨ρ, hρ_mono, hρ_ae_v⟩ := exists_subseq_forall_tendsto_ae hm_v
  have hρ_ae : ∀ j : Fin d, ∀ᵐ y ∂(ν j),
      Tendsto (fun k ↦ g (ρ k) j y) atTop (𝓝 ((x_lim j : ℝ → ℝ) y)) := by
    intro j
    have hae_eq : ∀ᵐ y ∂(ν j), ∀ k, (v (ρ k) j : ℝ → ℝ) y = g (ρ k) j y :=
      ae_all_iff.mpr fun k ↦ hv_ae_eq (ρ k) j
    filter_upwards [hρ_ae_v j, hae_eq] with y hy_lim hy_eq
    simpa only [← hy_eq] using hy_lim
  let F : ℕ → Fin d → ℝ → ℝ := fun k j y ↦ g (ρ k) j y
  have hF_meas : ∀ k j, Measurable (F k j) := fun k j ↦ (g (ρ k) j).continuous.measurable
  let S : Fin d → Set ℝ := fun j ↦ {y : ℝ | ∃ c : ℝ, Tendsto (fun k ↦ F k j y) atTop (𝓝 c)}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
    measurableSet_tendsto_exists (fun k ↦ F k j) (fun k ↦ hF_meas k j)
  let c_def : Fin d → ℝ := fun j ↦ if j = j₀ then M else 2 * M
  let ψLim : Fin d → ℝ → ℝ := fun j y ↦
    if y ∈ S j then limUnder atTop (fun k ↦ F k j y) else c_def j
  have hψLim_meas : ∀ j, Measurable (ψLim j) := by
    intro j
    let H : ℕ → ℝ → ℝ := fun k y ↦ if y ∈ S j then F k j y else c_def j
    have hH_meas : ∀ k, Measurable (H k) := fun k ↦
      Measurable.ite (hS_meas j) (hF_meas k j) measurable_const
    have hH_lim : Tendsto H atTop (𝓝 (ψLim j)) := by
      refine tendsto_pi_nhds.mpr fun y ↦ ?_
      by_cases hy : y ∈ S j
      · simp only [H, ψLim, hy, ↓reduceIte]
        exact tendsto_nhds_limUnder hy
      · simp only [H, ψLim, hy, ↓reduceIte, tendsto_const_nhds]
    exact measurable_of_tendsto_metrizable hH_meas hH_lim
  have hg_j₀_bnd : ∀ m y, -M ≤ g m j₀ y ∧ g m j₀ y ≤ M := by
    intro m y
    have hsum1 : ∑ i ∈ s m, w m i = 1 := hw_sum m
    simp only [g, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    constructor
    · calc -M = ∑ i ∈ s m, w m i * (-M) := by rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ i ∈ s m, w m i * ψ_hat (σ (m + i)) j₀ y :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (hψ_hat_j₀ (σ (m + i)) y).1 (hw_nonneg m i hi)
    · calc ∑ i ∈ s m, w m i * ψ_hat (σ (m + i)) j₀ y
          ≤ ∑ i ∈ s m, w m i * M :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (hψ_hat_j₀ (σ (m + i)) y).2 (hw_nonneg m i hi)
        _ = M := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hg_ne_bnd : ∀ m j, j ≠ j₀ → ∀ y, 0 ≤ g m j y ∧ g m j y ≤ 2 * M := by
    intro m j hj y
    have hsum1 : ∑ i ∈ s m, w m i = 1 := hw_sum m
    simp only [g, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    constructor
    · exact Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hw_nonneg m i hi) (hψ_hat_ne (σ (m + i)) j hj y).1
    · calc ∑ i ∈ s m, w m i * ψ_hat (σ (m + i)) j y
          ≤ ∑ i ∈ s m, w m i * (2 * M) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (hψ_hat_ne (σ (m + i)) j hj y).2 (hw_nonneg m i hi)
        _ = 2 * M := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hψLim_j₀_bnd : ∀ y, -M ≤ ψLim j₀ y ∧ ψLim j₀ y ≤ M := by
    intro y
    by_cases hy : y ∈ S j₀
    · simp only [ψLim, hy, ↓reduceIte]
      have hlim := tendsto_nhds_limUnder hy
      exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hg_j₀_bnd (ρ k) y).1),
        le_of_tendsto hlim (Eventually.of_forall fun k ↦ (hg_j₀_bnd (ρ k) y).2)⟩
    · simp only [ψLim, hy, ↓reduceIte, c_def]
      exact ⟨by linarith, le_rfl⟩
  have hψLim_ne_bnd : ∀ j, j ≠ j₀ → ∀ y, 0 ≤ ψLim j y ∧ ψLim j y ≤ 2 * M := by
    intro j hj y
    by_cases hy : y ∈ S j
    · simp only [ψLim, hy, ↓reduceIte]
      have hlim := tendsto_nhds_limUnder hy
      exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hg_ne_bnd (ρ k) j hj y).1),
        le_of_tendsto hlim (Eventually.of_forall fun k ↦ (hg_ne_bnd (ρ k) j hj y).2)⟩
    · simp only [ψLim, hy, ↓reduceIte, c_def, hj]
      exact ⟨by linarith, le_rfl⟩
  have hψLim_int : ∀ j, Integrable (ψLim j) (ν j) := by
    intro j
    refine Integrable.of_bound (hψLim_meas j).aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    by_cases hj : j = j₀
    · subst hj
      obtain ⟨hl, hu⟩ := hψLim_j₀_bnd y
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hl, hu⟩ := hψLim_ne_bnd j hj y
      exact ⟨by linarith, hu⟩
  have hg_dom : ∀ m x, f_tilde x ≤ ∑ j, g m j (x j) := by
    intro m x
    have hsum1 : ∑ i ∈ s m, w m i = 1 := hw_sum m
    calc f_tilde x
        = ∑ i ∈ s m, w m i * f_tilde x := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ i ∈ s m, w m i * ∑ j, ψ_hat (σ (m + i)) j (x j) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hψ_hat_dom (σ (m + i)) x) (hw_nonneg m i hi)
      _ = ∑ j, ∑ i ∈ s m, w m i * ψ_hat (σ (m + i)) j (x j) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ j, g m j (x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [g, smul_apply]
  have hψLim_dom : ∀ x, f_tilde x ≤ ∑ j, ψLim j (x j) := by
    intro x
    have hfx_le_M : f_tilde x ≤ M := (le_abs_self _).trans (hM x)
    by_cases hall : ∀ j : Fin d, x j ∈ S j
    · have hlim : Tendsto (fun k ↦ ∑ j, F k j (x j)) atTop (𝓝 (∑ j, ψLim j (x j))) := by
        refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
        simp only [ψLim, hall j, ↓reduceIte]
        exact tendsto_nhds_limUnder (hall j)
      exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hg_dom (ρ k) x)
    · push Not at hall
      obtain ⟨j₁, hj₁_not⟩ := hall
      by_cases hj₁ : j₁ = j₀
      · subst hj₁
        have hj₀_eq : ψLim j₀ (x j₀) = M := by simp [ψLim, hj₁_not, c_def]
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, ψLim j (x j) :=
          Finset.sum_nonneg fun j hj ↦ (hψLim_ne_bnd j (Finset.mem_erase.mp hj).1 (x j)).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀_eq]
        linarith
      · have hj₁_eq : ψLim j₁ (x j₁) = 2 * M := by
          simp [ψLim, hj₁_not, c_def, hj₁]
        have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ :=
          Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩
        have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase j₀).erase j₁, ψLim j (x j) :=
          Finset.sum_nonneg fun j hj ↦
            (hψLim_ne_bnd j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (x j)).1
        have hj₀_ge : -M ≤ ψLim j₀ (x j₀) := (hψLim_j₀_bnd (x j₀)).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun j ↦ ψLim j (x j)) hj₁_mem, hj₁_eq]
        linarith
  have hF_ae_lim : ∀ j : Fin d, ∀ᵐ y ∂(ν j),
      Tendsto (fun k ↦ F k j y) atTop (𝓝 (ψLim j y)) := by
    intro j
    filter_upwards [hρ_ae j] with y hy
    have hyS : y ∈ S j := ⟨(x_lim j : ℝ → ℝ) y, hy⟩
    have hlim := tendsto_nhds_limUnder hyS
    simpa [ψLim, hyS] using hlim
  have hint_lim : ∀ j : Fin d,
      Tendsto (fun k ↦ ∫ y, F k j y ∂(ν j)) atTop (𝓝 (∫ y, ψLim j y ∂(ν j))) := by
    intro j
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
      (fun k ↦ (hF_meas k j).aestronglyMeasurable) (integrable_const (2 * M))
      (fun k ↦ Eventually.of_forall fun y ↦ ?_) (hF_ae_lim j)
    rw [Real.norm_eq_abs]
    by_cases hj : j = j₀
    · subst hj
      obtain ⟨hl, hu⟩ := hg_j₀_bnd (ρ k) y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨hl, hu⟩ := hg_ne_bnd (ρ k) j hj y
      exact abs_le.mpr ⟨by linarith, hu⟩
  have hint_le : ∑ j, ∫ y, ψLim j y ∂(ν j) ≤ C_lim := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp herr_lim δ hδ
    have hev : ∀ᶠ k in atTop, ∑ j, ∫ y, F k j y ∂(ν j) ≤ C_lim + δ := by
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hmK : K ≤ ρ k := hk.trans (hρ_mono.id_le k)
      have hterm : ∀ i ∈ s (ρ k),
          ∑ j, ∫ y, ψ_hat (σ (ρ k + i)) j y ∂(ν j) ≤ C_lim + δ := by
        intro i _
        have hidx : K ≤ σ (ρ k + i) :=
          (hmK.trans (Nat.le_add_right _ _)).trans (hσ_mono.id_le (ρ k + i))
        have herr_lt : err (σ (ρ k + i)) < δ := by
          have := hK (σ (ρ k + i)) hidx
          rw [Real.dist_eq, sub_zero] at this
          exact (le_abs_self _).trans_lt this
        exact (hψ_hat_cost (σ (ρ k + i))).trans (by linarith)
      have hsum_int : ∑ j, ∫ y, F k j y ∂(ν j) =
          ∑ i ∈ s (ρ k), w (ρ k) i * ∑ j, ∫ y, ψ_hat (σ (ρ k + i)) j y ∂(ν j) := by
        have hcoord : ∀ j : Fin d, ∫ y, F k j y ∂(ν j) =
            ∑ i ∈ s (ρ k), w (ρ k) i * ∫ y, ψ_hat (σ (ρ k + i)) j y ∂(ν j) := by
          intro j
          have hfun : (fun y ↦ F k j y) =
              fun y ↦ ∑ i ∈ s (ρ k), (w (ρ k) i • ψ_hat (σ (ρ k + i)) j) y := by
            ext y
            simp [F, g]
          rw [hfun, integral_finsetSum (s (ρ k)) fun i _ ↦
            ((w (ρ k) i • ψ_hat (σ (ρ k + i)) j)).integrable (ν j)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [smul_apply, smul_eq_mul, integral_const_mul]
        simp_rw [hcoord]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      have hsum1 : ∑ i ∈ s (ρ k), w (ρ k) i = 1 := hw_sum (ρ k)
      calc ∑ j, ∫ y, F k j y ∂(ν j)
          = ∑ i ∈ s (ρ k), w (ρ k) i * ∑ j, ∫ y, ψ_hat (σ (ρ k + i)) j y ∂(ν j) := hsum_int
        _ ≤ ∑ i ∈ s (ρ k), w (ρ k) i * (C_lim + δ) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hterm i hi) (hw_nonneg (ρ k) i hi)
        _ = C_lim + δ := by rw [← Finset.sum_mul, hsum1, one_mul]
    have hcost_lim : Tendsto (fun k ↦ ∑ j, ∫ y, F k j y ∂(ν j)) atTop
        (𝓝 (∑ j, ∫ y, ψLim j y ∂(ν j))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ hint_lim j
    exact le_of_tendsto hcost_lim hev
  exact ⟨ψLim, hψLim_meas, hψLim_int, hψLim_dom, hint_le⟩

/-- **Primal attainment in the relaxed `L¹(ν)` Borel strategy class** (Bartl, Kupper, Lux,
Papapantoleon, and Eckstein 2022, Proposition 2.8; cited in `main.tex:775–776`): under
nonemptiness of `consistentMeasures ν φ p` and `IsDerivativePortfolioCoercive`, the superhedging
price `superhedgingPrice ν φ p f` of any bounded continuous payoff `f` is attained by a
Borel-measurable, `ν`-integrable semi-static strategy in `measurableSuperhedgingStrategies ν φ f`.
-/
theorem exists_measurableStrategy_attaining_of_coercive {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hne : (consistentMeasures ν φ p).Nonempty)
    (hcoerc : IsDerivativePortfolioCoercive ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ sb ∈ measurableSuperhedgingStrategies ν φ f,
      measurableStrategyCost ν p sb.1 sb.2 = superhedgingPrice ν φ p f := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  have hna : ¬ ExistsUniformStrongArbitrage ν φ p := noArbitrage_of_mem hμ₀
  obtain ⟨ψ, b, hsuper, hcost_lt⟩ :=
    exists_minimizing_seq_superhedging (ι := ι) (ν := ν) (φ := φ) (p := p) hd f
  have hcost_le_one : ∀ n, strategyCost ν p (ψ n) (b n) ≤ superhedgingPrice ν φ p f + 1 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact (hcost_lt n).le.trans (by linarith)
  have hb_bdd : Bornology.IsBounded (Set.range b) :=
    isBounded_positions_of_coercive hcoerc f hsuper hcost_le_one
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb_bdd
  obtain ⟨bLim, _, τ, hτ_mono, hτ_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq
      (fun n ↦ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hR (b n) ⟨n, rfl⟩))
  let f_tilde : (Fin d → ℝ) →ᵇ ℝ := f - ∑ i : ι, bLim i • φ i
  let M : ℝ := ‖f_tilde‖
  have hM0 : 0 ≤ M := norm_nonneg f_tilde
  have hM : ∀ x, |f_tilde x| ≤ M := fun x ↦ f_tilde.norm_coe_le_norm x
  let eps : ℕ → ℝ := fun k ↦ ∑ i : ι, |b (τ k) i - bLim i| * ‖φ i‖
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ i : ι, |(0 : ℝ)| * ‖φ i‖ := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hi : Tendsto (fun k ↦ b (τ k) i - bLim i) atTop (𝓝 0) := by
      simpa using ((continuous_apply i).tendsto bLim |>.comp hτ_lim).sub_const (bLim i)
    simpa using hi.abs.mul_const ‖φ i‖
  let j₀ : Fin d := ⟨0, hd⟩
  let ψ' : ℕ → Fin d → (ℝ →ᵇ ℝ) := fun k j ↦
    if j = j₀ then ψ (τ k) j₀ + BoundedContinuousFunction.const ℝ (eps k)
    else ψ (τ k) j
  have hψ'_dom : ∀ k x, f_tilde x ≤ ∑ j, ψ' k j (x j) := by
    intro k x
    have hsum_ψ' : ∑ j, ψ' k j (x j) = (∑ j, ψ (τ k) j (x j)) + eps k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ (fun j ↦ ψ (τ k) j (x j)) (Finset.mem_univ j₀)]
      have h0 : ψ' k j₀ (x j₀) = ψ (τ k) j₀ (x j₀) + eps k := by simp [ψ']
      have hrest : ∑ j ∈ Finset.univ.erase j₀, ψ' k j (x j) =
          ∑ j ∈ Finset.univ.erase j₀, ψ (τ k) j (x j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [ψ', (Finset.mem_erase.mp hj).1]
      rw [h0, hrest]
      ring
    have hdiff : ∑ i : ι, (b (τ k) i - bLim i) * φ i x ≤ eps k := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc (b (τ k) i - bLim i) * φ i x
          ≤ |(b (τ k) i - bLim i) * φ i x| := le_abs_self _
        _ = |b (τ k) i - bLim i| * |φ i x| := abs_mul _ _
        _ ≤ |b (τ k) i - bLim i| * ‖φ i‖ :=
            mul_le_mul_of_nonneg_left ((φ i).norm_coe_le_norm x) (abs_nonneg _)
    have hsup := hsuper (τ k) x
    rw [strategyPayoff_apply] at hsup
    have hft : f_tilde x = f x - ∑ i : ι, bLim i * φ i x := by
      simp [f_tilde]
    have hsub_sum : ∑ i : ι, b (τ k) i * φ i x - ∑ i : ι, bLim i * φ i x =
        ∑ i : ι, (b (τ k) i - bLim i) * φ i x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  let err : ℕ → ℝ := fun k ↦
    1 / ((τ k : ℝ) + 1) + eps k + ∑ i : ι, (bLim i - b (τ k) i) * p i
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 / ((τ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hτ_mono.tendsto_atTop
    have h2 : Tendsto (fun k ↦ ∑ i : ι, (bLim i - b (τ k) i) * p i) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ i : ι, (bLim i - bLim i) * p i := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((tendsto_const_nhds.sub
        ((continuous_apply i).tendsto bLim |>.comp hτ_lim))).mul_const _
    simpa [err] using (h1.add heps_lim).add h2
  have hψ'_cost : ∀ k, ∑ j, ∫ y, ψ' k j y ∂(ν j) ≤
      (superhedgingPrice ν φ p f - ∑ i, bLim i * p i) + err k := by
    intro k
    have hsum_int : ∑ j, ∫ y, ψ' k j y ∂(ν j) = (∑ j, ∫ y, ψ (τ k) j y ∂(ν j)) + eps k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ (fun j ↦ ∫ y, ψ (τ k) j y ∂(ν j)) (Finset.mem_univ j₀)]
      have h0 : ∫ y, ψ' k j₀ y ∂(ν j₀) = (∫ y, ψ (τ k) j₀ y ∂(ν j₀)) + eps k := by
        simp only [ψ', ↓reduceIte]
        have hadd : ∫ y, (ψ (τ k) j₀ + BoundedContinuousFunction.const ℝ (eps k)) y ∂(ν j₀) =
            (∫ y, ψ (τ k) j₀ y ∂(ν j₀)) +
              ∫ y, BoundedContinuousFunction.const ℝ (eps k) y ∂(ν j₀) := by
          simpa only [add_apply] using
            integral_add ((ψ (τ k) j₀).integrable (ν j₀))
              ((BoundedContinuousFunction.const ℝ (eps k)).integrable (ν j₀))
        rw [hadd]
        simp [integral_const]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, ∫ y, ψ' k j y ∂(ν j) =
          ∑ j ∈ Finset.univ.erase j₀, ∫ y, ψ (τ k) j y ∂(ν j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [ψ', (Finset.mem_erase.mp hj).1]
      rw [h0, hrest]
      ring
    have hlt := hcost_lt (τ k)
    rw [strategyCost_def] at hlt
    have hsub_p : ∑ i : ι, bLim i * p i - ∑ i : ι, b (τ k) i * p i =
        ∑ i : ι, (bLim i - b (τ k) i) * p i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [err]
    linarith
  have htrunc : ∀ k, ∃ ψ_hat : Fin d → (ℝ →ᵇ ℝ),
      (∀ y, -M ≤ ψ_hat j₀ y ∧ ψ_hat j₀ y ≤ M) ∧
      (∀ j, j ≠ j₀ → ∀ y, 0 ≤ ψ_hat j y ∧ ψ_hat j y ≤ 2 * M) ∧
      (∀ x, f_tilde x ≤ ∑ j, ψ_hat j (x j)) ∧
      (∑ j, ∫ y, ψ_hat j y ∂(ν j) ≤ ∑ j, ∫ y, ψ' k j y ∂(ν j)) := fun k ↦
    exists_bounded_truncation_of_superhedging hd hM0 hM (hψ'_dom k)
  choose ψ_hat hψ_hat_j₀ hψ_hat_ne hψ_hat_dom hψ_hat_cost using htrunc
  have hψ_hat_cost' : ∀ k, ∑ j, ∫ y, ψ_hat k j y ∂(ν j) ≤
      (superhedgingPrice ν φ p f - ∑ i, bLim i * p i) + err k :=
    fun k ↦ (hψ_hat_cost k).trans (hψ'_cost k)
  obtain ⟨ψLim, hψLim_meas, hψLim_int, hψLim_ft_dom, hint_le⟩ :=
    exists_ae_convergent_limit_of_bounded (ν := ν) hd hM0 hM ψ_hat hψ_hat_j₀ hψ_hat_ne
      hψ_hat_dom herr_lim hψ_hat_cost'
  have hψLim_dom : ∀ x, f x ≤ measurableStrategyPayoff φ ψLim bLim x := by
    intro x
    have hft : f_tilde x = f x - ∑ i : ι, bLim i * φ i x := by simp [f_tilde]
    have hdom_x := hψLim_ft_dom x
    rw [measurableStrategyPayoff_apply]
    linarith
  have hcost_le_price : measurableStrategyCost ν p ψLim bLim ≤ superhedgingPrice ν φ p f := by
    rw [measurableStrategyCost_def]
    linarith
  obtain ⟨μ_max, hμ_max, _, hprice_max⟩ :=
    exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hna f
  have : IsProbabilityMeasure μ_max := hμ_max.1
  have hprice_le_cost : superhedgingPrice ν φ p f ≤ measurableStrategyCost ν p ψLim bLim := by
    rw [hprice_max]
    exact (integral_mono (f.integrable μ_max)
      (integrable_measurableStrategyPayoff_of_mem hμ_max hψLim_int bLim) hψLim_dom).trans_eq
      (integral_measurableStrategyPayoff_of_mem hμ_max hψLim_meas hψLim_int bLim)
  exact ⟨(ψLim, bLim), ⟨hψLim_meas, hψLim_int, hψLim_dom⟩,
    le_antisymm hcost_le_price hprice_le_cost⟩

/-- **Exact characterization of optimal pricing measures under coercivity**: under derivative
portfolio coercivity (`IsDerivativePortfolioCoercive`), a consistent pricing measure
`μ₀ ∈ consistentMeasures ν φ p` is optimal (`superhedgingPrice ν φ p f = ∫ f dμ₀`) if and only
if there exists a Borel-measurable `L¹(ν)` superhedging strategy in
`measurableSuperhedgingStrategies ν φ f` replicating `f` `μ₀`-almost everywhere. -/
theorem exists_measurableStrategy_ae_eq_iff_integral_eq_of_coercive
    {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ}
    {μ₀ : Measure (Fin d → ℝ)} (hμ : μ₀ ∈ consistentMeasures ν φ p)
    (hcoerc : IsDerivativePortfolioCoercive ν φ p) :
    (∃ sb ∈ measurableSuperhedgingStrategies ν φ f,
      ∀ᵐ x ∂μ₀, measurableStrategyPayoff φ sb.1 sb.2 x = f x) ↔
      superhedgingPrice ν φ p f = ∫ x, f x ∂μ₀ :=
  exists_measurableStrategy_ae_eq_iff_integral_eq hd hμ
    (exists_measurableStrategy_attaining_of_coercive hd ⟨μ₀, hμ⟩ hcoerc f)

end Papers.arxiv_2404_02343

end
