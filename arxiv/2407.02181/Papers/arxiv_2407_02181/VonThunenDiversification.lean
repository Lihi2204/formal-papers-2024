module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "A mathematical definition
   of complex adaptive system as interaction space", arXiv:2407.02181 (v1),
   https://arxiv.org/abs/2407.02181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_02181.EvolutionPrinciple
public import Papers.arxiv_2407_02181.PowerLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card

/-!
# Diversification Forces and Equal-Flux Equilibria in Land-Use Economies

This module formalizes the selling interaction space of a multi-commodity market economy,
deterministic annual production fluxes, the global commodity resource simplex, Bernoulli
diversification probabilities, Lagrange-multiplier stationarity, equal-flux diversification
maximization, the deduction of equal fluxes from `powerLaw_of_simplex_min` for constant costs, and
an end-to-end emergent-pattern realization on `sellingInteractionSpace` from Paolo Giordano,
*A mathematical definition of complex adaptive system as interaction space* (`arXiv:2407.02181v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_02181.MarketEntity`, `Papers.arxiv_2407_02181.sellingInteractionSpace`,
  `Papers.arxiv_2407_02181.commodityPopulation`,
  `Papers.arxiv_2407_02181.commodityInteractions`
- `Papers.arxiv_2407_02181.commodityResourceSimplex`,
  `Papers.arxiv_2407_02181.bernoulliFluxDist`, `Papers.arxiv_2407_02181.annualCommodityFlux`,
  `Papers.arxiv_2407_02181.annualCommodityDemand`,
  `Papers.arxiv_2407_02181.fluxDiversification`,
  `Papers.arxiv_2407_02181.commodityDiversificationProb`
- `Papers.arxiv_2407_02181.hasDerivAt_fluxDiversification_update`,
  `Papers.arxiv_2407_02181.equiFluxes_of_lagrange_multiplier`,
  `Papers.arxiv_2407_02181.max_fluxDiversification_iff_equiFluxes`,
  `Papers.arxiv_2407_02181.max_fluxDiversification_commodity_iff`,
  `Papers.arxiv_2407_02181.InteractionSpace.max_diversification_selling_iff_equiFluxes`
- `Papers.arxiv_2407_02181.equiFluxes_of_powerLaw_constant_cost`,
  `Papers.arxiv_2407_02181.exists_sellingIS_emergentPattern_equiFluxes`

## Source correspondence

- `IS_cas.tex` (`arXiv:2407.02181v1`), Subsection 7.2.2: `MarketEntity`,
  `sellingInteractionSpace`, `commodityPopulation`,
  `commodityInteractions`, `isPopulationInteractionFamily_sellingInteractionSpace`,
  `card_commodityPopulation`, `annualCommodityFlux`, `annualCommodityDemand`,
  `commodityResourceSimplex`, `equiFlux_mem_commodityResourceSimplex`, `bernoulliFluxDist`,
  `isProbDist_bernoulliFluxDist`, `fluxDiversification`,
  `fluxDiversification_eq_finiteShannonEntropy_div_log_two`,
  `fluxDiversification_eq_diversificationForceReal`, `hasDerivAt_fluxDiversification_update`,
  `equiFluxes_of_lagrange_multiplier`, `max_fluxDiversification_iff_equiFluxes`,
  `max_fluxDiversification_commodity_iff`,
  `InteractionSpace.max_diversification_selling_iff_equiFluxes`,
  `equiFluxes_of_powerLaw_constant_cost`, `exists_sellingIS_emergentPattern_equiFluxes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02181

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

/-! ### Selling interaction space, commodity populations, and adapting interactions -/

/-- Entity type combining producers `(b, a)` of `B` commodities with the market `Sum.inr ()`. -/
abbrev MarketEntity {B : ℕ} (n : Fin B → ℕ) : Type := (Σ b : Fin B, Fin (n b)) ⊕ Unit

/-- Selling interaction space over `MarketEntity n` in which each selling interaction `p = ⟨b, a⟩`
has producer `Sum.inl p` as sole agent and propagator and the market `Sum.inr ()` as patient. -/
def sellingInteractionSpace {B : ℕ} (n : Fin B → ℕ) :
    InteractionSpace (MarketEntity n) (Σ b : Fin B, Fin (n b)) :=
  ⟨0, 1, zero_le_one, fun p ↦ {Sum.inl p}, fun p ↦ Sum.inl p, fun _ ↦ Sum.inr (),
    fun _ ↦ ℝ, fun _ ↦ ℝ⟩

lemma sellingInteractionSpace_def {B : ℕ} (n : Fin B → ℕ) :
    sellingInteractionSpace n = ⟨0, 1, zero_le_one, fun p ↦ {Sum.inl p}, fun p ↦ Sum.inl p,
      fun _ ↦ Sum.inr (), fun _ ↦ ℝ, fun _ ↦ ℝ⟩ := by rfl

@[simp] lemma sellingInteractionSpace_tst {B : ℕ} (n : Fin B → ℕ) :
    (sellingInteractionSpace n).tst = 0 := by rfl

@[simp] lemma sellingInteractionSpace_tend {B : ℕ} (n : Fin B → ℕ) :
    (sellingInteractionSpace n).tend = 1 := by rfl

@[simp] lemma sellingInteractionSpace_agents {B : ℕ} (n : Fin B → ℕ) (p : Σ b : Fin B, Fin (n b)) :
    (sellingInteractionSpace n).agents p = {Sum.inl p} := by rfl

@[simp] lemma sellingInteractionSpace_propagator {B : ℕ} (n : Fin B → ℕ)
    (p : Σ b : Fin B, Fin (n b)) : (sellingInteractionSpace n).propagator p = Sum.inl p := by rfl

@[simp] lemma sellingInteractionSpace_patient {B : ℕ} (n : Fin B → ℕ)
    (p : Σ b : Fin B, Fin (n b)) : (sellingInteractionSpace n).patient p = Sum.inr () := by rfl

/-- Producer population `\mathcal{P}_b = {Sum.inl ⟨b, a⟩ | a : Fin (n b)}` of commodity `b`. -/
def commodityPopulation {B : ℕ} (n : Fin B → ℕ) (b : Fin B) : Set (MarketEntity n) :=
  {e | ∃ a : Fin (n b), e = Sum.inl ⟨b, a⟩}

lemma commodityPopulation_def {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    commodityPopulation n b = {e | ∃ a : Fin (n b), e = Sum.inl ⟨b, a⟩} := by rfl

@[simp] lemma mem_commodityPopulation_iff {B : ℕ} {n : Fin B → ℕ} {b : Fin B} {e : MarketEntity n} :
    e ∈ commodityPopulation n b ↔ ∃ a : Fin (n b), e = Sum.inl ⟨b, a⟩ := by rfl

/-- Adapting selling interactions `I_{\mathcal{P}_b} = {i | i.1 = b}` of commodity `b`. -/
def commodityInteractions {B : ℕ} (n : Fin B → ℕ) (b : Fin B) : Set (Σ b : Fin B, Fin (n b)) :=
  {i | i.1 = b}

lemma commodityInteractions_def {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    commodityInteractions n b = {i | i.1 = b} := by rfl

@[simp] lemma mem_commodityInteractions_iff {B : ℕ} {n : Fin B → ℕ} {b : Fin B}
    {i : Σ b : Fin B, Fin (n b)} : i ∈ commodityInteractions n b ↔ i.1 = b := by rfl

/-- Canonical bijection between `commodityPopulation n b` and `Fin (n b)`. -/
def commodityPopulationEquiv {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    commodityPopulation n b ≃ Fin (n b) where
  toFun e := match h : e.1 with
    | Sum.inl ⟨b', a⟩ => (by
        rcases e.2 with ⟨_, he⟩; rw [h] at he
        exact (Sigma.mk.inj (Sum.inl.inj he)).1 : b' = b) ▸ a
    | Sum.inr () => False.elim (by rcases e.2 with ⟨_, he⟩; rw [h] at he; cases he)
  invFun a := ⟨Sum.inl ⟨b, a⟩, mem_commodityPopulation_iff.mpr ⟨a, rfl⟩⟩
  left_inv := by rintro ⟨e, he⟩; rcases mem_commodityPopulation_iff.mp he with ⟨a, rfl⟩; rfl
  right_inv _ := rfl

/-- Canonical bijection between `commodityInteractions n b` and `Fin (n b)`. -/
def commodityInteractionsEquiv {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    commodityInteractions n b ≃ Fin (n b) where
  toFun i := (mem_commodityInteractions_iff.mp i.2) ▸ i.1.2
  invFun a := ⟨⟨b, a⟩, mem_commodityInteractions_iff.mpr rfl⟩
  left_inv := by rintro ⟨⟨b', a⟩, hi⟩; rcases mem_commodityInteractions_iff.mp hi with rfl; rfl
  right_inv _ := rfl

@[simp] lemma commodityInteractionsEquiv_symm_apply {B : ℕ} (n : Fin B → ℕ) (b : Fin B)
    (a : Fin (n b)) :
    (commodityInteractionsEquiv n b).symm a = ⟨⟨b, a⟩, mem_commodityInteractions_iff.mpr rfl⟩ := by
  rfl

instance instFintypeCommodityPopulation {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    Fintype (commodityPopulation n b) :=
  Fintype.ofEquiv (Fin (n b)) (commodityPopulationEquiv n b).symm

instance instFintypeCommodityInteractions {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    Fintype (commodityInteractions n b) :=
  Fintype.ofEquiv (Fin (n b)) (commodityInteractionsEquiv n b).symm

/-- Every selling interaction in `commodityInteractions n b` has its producer agent in
`commodityPopulation n b`. -/
theorem isPopulationInteractionFamily_sellingInteractionSpace {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    (sellingInteractionSpace n).IsPopulationInteractionFamily
      (commodityPopulation n b) (commodityInteractions n b) := by
  rw [InteractionSpace.isPopulationInteractionFamily_iff]
  rintro ⟨b', a⟩ hi; rcases mem_commodityInteractions_iff.mp hi with rfl
  exact ⟨Sum.inl ⟨b', a⟩, by simp, mem_commodityPopulation_iff.mpr ⟨a, rfl⟩⟩

/-- Cardinality `|\mathcal{P}_b| = n_b` of the `b`-th commodity producer population. -/
theorem card_commodityPopulation {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    Nat.card (commodityPopulation n b) = n b := by
  rw [Nat.card_congr (commodityPopulationEquiv n b), Nat.card_fin]

/-- Set `ncard` of `commodityPopulation n b`. -/
@[simp] theorem ncard_commodityPopulation {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    (commodityPopulation n b).ncard = n b := by
  rw [← Nat.card_coe_set_eq, card_commodityPopulation]

/-- Cardinality `|I_{\mathcal{P}_b}| = n_b` of the `b`-th commodity interaction family. -/
theorem card_commodityInteractions {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    Nat.card (commodityInteractions n b) = n b := by
  rw [Nat.card_congr (commodityInteractionsEquiv n b), Nat.card_fin]

/-- Set `ncard` of `commodityInteractions n b`. -/
@[simp] theorem ncard_commodityInteractions {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    (commodityInteractions n b).ncard = n b := by
  rw [← Nat.card_coe_set_eq, card_commodityInteractions]

/-! ### Commodity resource simplex, annual land-use fluxes, and Bernoulli diversification -/

/-- Global resource simplex `R_{\mathcal{P}_b} = {φ ∈ (0, Δ]^m | ∑_a φ_a = Δ}` of positive
commodity fluxes summing to market demand `Δ`. -/
def commodityResourceSimplex (m : ℕ) (Δ : ℝ) : Set (Fin m → ℝ) :=
  {φ | (∀ a : Fin m, 0 < φ a ∧ φ a ≤ Δ) ∧ ∑ a : Fin m, φ a = Δ}

lemma commodityResourceSimplex_def (m : ℕ) (Δ : ℝ) :
    commodityResourceSimplex m Δ =
      {φ | (∀ a : Fin m, 0 < φ a ∧ φ a ≤ Δ) ∧ ∑ a : Fin m, φ a = Δ} := by rfl

@[simp] lemma mem_commodityResourceSimplex_iff {m : ℕ} {Δ : ℝ} {φ : Fin m → ℝ} :
    φ ∈ commodityResourceSimplex m Δ ↔
      (∀ a : Fin m, 0 < φ a ∧ φ a ≤ Δ) ∧ ∑ a : Fin m, φ a = Δ := by rfl

/-- The equal-flux allocation `a ↦ Δ / m` belongs to `commodityResourceSimplex m Δ` whenever
`0 < m` and `0 < Δ`. -/
theorem equiFlux_mem_commodityResourceSimplex {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun _ : Fin m ↦ Δ / (m : ℝ)) ∈ commodityResourceSimplex m Δ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact mem_commodityResourceSimplex_iff.mpr
    ⟨fun _ ↦ ⟨div_pos hΔ hm_pos, div_le_self hΔ.le (Nat.one_le_cast.mpr hm)⟩,
      by simp [mul_div_cancel₀ Δ hm_pos.ne']⟩

/-- Deterministic annual commodity flux `\phi_b^a = y_b(x_b^a) \cdot s_b^a` of company `a`. -/
def annualCommodityFlux {Loc : Type*} {m : ℕ} (yield : Loc → ℝ) (loc : Fin m → Loc)
    (surface : Fin m → ℝ) (a : Fin m) : ℝ := yield (loc a) * surface a

lemma annualCommodityFlux_def {Loc : Type*} {m : ℕ} (yield : Loc → ℝ) (loc : Fin m → Loc)
    (surface : Fin m → ℝ) :
    annualCommodityFlux yield loc surface = fun a ↦ yield (loc a) * surface a := by rfl

@[simp] lemma annualCommodityFlux_apply {Loc : Type*} {m : ℕ} (yield : Loc → ℝ) (loc : Fin m → Loc)
    (surface : Fin m → ℝ) (a : Fin m) :
    annualCommodityFlux yield loc surface a = yield (loc a) * surface a := by rfl

/-- Total annual market demand `\Delta_b = \sum_{a=1}^m \phi_b^a` induced by company fluxes. -/
def annualCommodityDemand {Loc : Type*} {m : ℕ} (yield : Loc → ℝ) (loc : Fin m → Loc)
    (surface : Fin m → ℝ) : ℝ := ∑ a : Fin m, annualCommodityFlux yield loc surface a

lemma annualCommodityDemand_def {Loc : Type*} {m : ℕ} (yield : Loc → ℝ) (loc : Fin m → Loc)
    (surface : Fin m → ℝ) :
    annualCommodityDemand yield loc surface =
      ∑ a : Fin m, annualCommodityFlux yield loc surface a := by rfl

/-- Under `0 < m` and strictly positive yields and cultivated surfaces, total annual commodity
demand is strictly positive and the flux profile lies in `commodityResourceSimplex`. -/
theorem annualCommodityFlux_mem_commodityResourceSimplex {Loc : Type*} {m : ℕ} (hm : 0 < m)
    {yield : Loc → ℝ} {loc : Fin m → Loc} {surface : Fin m → ℝ}
    (hyield : ∀ a : Fin m, 0 < yield (loc a)) (hsurface : ∀ a : Fin m, 0 < surface a) :
    0 < annualCommodityDemand yield loc surface ∧
      annualCommodityFlux yield loc surface ∈
        commodityResourceSimplex m (annualCommodityDemand yield loc surface) := by
  have hpos : ∀ a : Fin m, 0 < annualCommodityFlux yield loc surface a :=
    fun a ↦ mul_pos (hyield a) (hsurface a)
  exact ⟨Finset.sum_pos (fun a _ ↦ hpos a) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩),
    mem_commodityResourceSimplex_iff.mpr
      ⟨fun a ↦ ⟨hpos a, Finset.single_le_sum (fun b _ ↦ (hpos b).le) (Finset.mem_univ a)⟩, rfl⟩⟩

/-- Bernoulli diversification probability `q_b^a = \phi_b^a / \Delta_b` of company `a`. -/
noncomputable def bernoulliFluxDist {m : ℕ} (Δ : ℝ) (φ : Fin m → ℝ) (a : Fin m) : ℝ := φ a / Δ

lemma bernoulliFluxDist_def {m : ℕ} (Δ : ℝ) (φ : Fin m → ℝ) :
    bernoulliFluxDist Δ φ = fun a ↦ φ a / Δ := by rfl

@[simp] lemma bernoulliFluxDist_apply {m : ℕ} (Δ : ℝ) (φ : Fin m → ℝ) (a : Fin m) :
    bernoulliFluxDist Δ φ a = φ a / Δ := by rfl

/-- For `0 < Δ` and `φ ∈ commodityResourceSimplex m Δ`, `bernoulliFluxDist Δ φ` is a valid finite
probability distribution on `Fin m`. -/
theorem isProbDist_bernoulliFluxDist {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {φ : Fin m → ℝ}
    (hφ : φ ∈ commodityResourceSimplex m Δ) : IsProbDist (bernoulliFluxDist Δ φ) := by
  rw [mem_commodityResourceSimplex_iff] at hφ
  refine isProbDist_iff.mpr ⟨fun a ↦ div_nonneg (hφ.1 a).1.le hΔ.le, ?_⟩
  simp_rw [bernoulliFluxDist_apply, ← Finset.sum_div, hφ.2, div_self hΔ.ne']

/-- Base-2 Shannon diversification functional
`D_{I_{\mathcal{P}_b}}(φ) = -\sum_{a=1}^m (\phi_a / \Delta) \log_2 (\phi_a / \Delta)`. -/
noncomputable def fluxDiversification {m : ℕ} (Δ : ℝ) (φ : Fin m → ℝ) : ℝ :=
  -∑ a : Fin m, bernoulliFluxDist Δ φ a * Real.logb 2 (bernoulliFluxDist Δ φ a)

lemma fluxDiversification_def {m : ℕ} (Δ : ℝ) (φ : Fin m → ℝ) :
    fluxDiversification Δ φ =
      -∑ a : Fin m, bernoulliFluxDist Δ φ a * Real.logb 2 (bernoulliFluxDist Δ φ a) := by rfl

/-- Bridge expressing `fluxDiversification` as `finiteShannonEntropy` divided by `Real.log 2`. -/
theorem fluxDiversification_eq_finiteShannonEntropy_div_log_two {m : ℕ} (Δ : ℝ) (φ : Fin m → ℝ) :
    fluxDiversification Δ φ = finiteShannonEntropy (bernoulliFluxDist Δ φ) / Real.log 2 := by
  rw [fluxDiversification_def, finiteShannonEntropy_def, neg_div, Finset.sum_div]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ by rw [Real.logb, mul_div_assoc])

/-- Bridge identifying `fluxDiversification Δ φ` with `diversificationForceReal`. -/
theorem fluxDiversification_eq_diversificationForceReal {m : ℕ} {Δ : ℝ} {φ : Fin m → ℝ}
    (hp : IsProbDist (bernoulliFluxDist Δ φ)) :
    fluxDiversification Δ φ = diversificationForceReal hp.toPMF.toMeasure.toProbabilityMeasure := by
  rw [fluxDiversification_eq_finiteShannonEntropy_div_log_two,
    hp.finiteShannonEntropy_eq_pmfShannonEntropyReal,
    diversificationForceReal_eq_shannonEntropyReal_div_log_two]
  simp [shannonEntropyReal_toMeasure]

/-- Probability measure on `commodityInteractions n b` induced by Bernoulli flux probabilities. -/
noncomputable def commodityDiversificationProb {B : ℕ} (n : Fin B → ℕ) (b : Fin B)
    {Δ : Fin B → ℝ} (hΔ : 0 < Δ b) {φ : Fin (n b) → ℝ}
    (hφ : φ ∈ commodityResourceSimplex (n b) (Δ b)) :
    ProbabilityMeasure (commodityInteractions n b) :=
  ((isProbDist_bernoulliFluxDist hΔ hφ).comp_equiv
    (commodityInteractionsEquiv n b)).toPMF.toMeasure.toProbabilityMeasure

private lemma measurableSingletonClass_commodityInteractions {B : ℕ} (n : Fin B → ℕ) (b : Fin B) :
    MeasurableSingletonClass (commodityInteractions n b) := ⟨fun i ↦ by
  have hsig : MeasurableSet ({i.1} : Set (Σ c : Fin B, Fin (n c))) := by
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
    exact fun c ↦ DiscreteMeasurableSpace.forall_measurableSet (Sigma.mk c ⁻¹' {i.1})
  have hpre : (Subtype.val ⁻¹' ({i.1} : Set _) : Set (commodityInteractions n b)) = {i} := by
    ext j; simp [Subtype.ext_iff]
  exact hpre ▸ measurable_subtype_coe hsig⟩

/-- Real diversification force of `commodityDiversificationProb` equals `fluxDiversification`. -/
theorem diversificationForceReal_commodityDiversificationProb {B : ℕ} (n : Fin B → ℕ) (b : Fin B)
    {Δ : Fin B → ℝ} (hΔ : 0 < Δ b) {φ : Fin (n b) → ℝ}
    (hφ : φ ∈ commodityResourceSimplex (n b) (Δ b)) :
    diversificationForceReal (commodityDiversificationProb n b hΔ hφ) =
      fluxDiversification (Δ b) φ := by
  have := measurableSingletonClass_commodityInteractions n b
  let hp := (isProbDist_bernoulliFluxDist hΔ hφ).comp_equiv (commodityInteractionsEquiv n b)
  rw [fluxDiversification_eq_finiteShannonEntropy_div_log_two,
    ← finiteShannonEntropy_comp_equiv (commodityInteractionsEquiv n b),
    hp.finiteShannonEntropy_eq_pmfShannonEntropyReal]
  change diversificationForceReal hp.toPMF.toMeasure.toProbabilityMeasure = _
  rw [diversificationForceReal_eq_shannonEntropyReal_div_log_two]
  simp [shannonEntropyReal_toMeasure]

/-- `ℝ≥0∞` diversification force of `commodityDiversificationProb` equals `ofReal` flux entropy. -/
theorem diversificationForce_commodityDiversificationProb {B : ℕ} (n : Fin B → ℕ) (b : Fin B)
    {Δ : Fin B → ℝ} (hΔ : 0 < Δ b) {φ : Fin (n b) → ℝ}
    (hφ : φ ∈ commodityResourceSimplex (n b) (Δ b)) :
    diversificationForce (commodityDiversificationProb n b hΔ hφ) =
      ENNReal.ofReal (fluxDiversification (Δ b) φ) := by
  rw [diversificationForce_eq_ofReal_diversificationForceReal,
    diversificationForceReal_commodityDiversificationProb]

/-! ### Lagrange stationarity and equal-flux maximization theorems -/

/-- Partial derivative of `fluxDiversification Δ` along coordinate `a : Fin m` at positive `φ`. -/
theorem hasDerivAt_fluxDiversification_update {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {φ : Fin m → ℝ}
    (hpos : ∀ b : Fin m, 0 < φ b) (a : Fin m) :
    HasDerivAt (fun t : ℝ ↦ fluxDiversification Δ (Function.update φ a t))
      (-(Real.log (φ a / Δ) + 1) / (Δ * Real.log 2)) (φ a) := by
  have hfn : (fun t : ℝ ↦ fluxDiversification Δ (Function.update φ a t)) =
      fun t : ℝ ↦ -(((t / Δ) * Real.log (t / Δ)) / Real.log 2 +
        ∑ b ∈ Finset.univ.erase a,
          bernoulliFluxDist Δ φ b * Real.logb 2 (bernoulliFluxDist Δ φ b)) := by
    ext t; rw [fluxDiversification_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact congrArg Neg.neg (congrArg₂ (· + ·) (by simp [Real.logb, mul_div_assoc])
      (Finset.sum_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]))
  rw [hfn]
  have hg : HasDerivAt (fun t : ℝ ↦ t / Δ) (1 / Δ) (φ a) := by
    simpa using (hasDerivAt_id (φ a)).div_const Δ
  have hmain := (hg.mul (hg.log (div_pos (hpos a) hΔ).ne')).div_const (Real.log 2)
  have hval : -((((1 / Δ) * Real.log (φ a / Δ) +
        (φ a / Δ) * ((1 / Δ) / (φ a / Δ))) / Real.log 2) + 0) =
      -(Real.log (φ a / Δ) + 1) / (Δ * Real.log 2) := by
    field_simp [hΔ.ne', (hpos a).ne', (Real.log_pos one_lt_two).ne']; ring
  exact hval ▸ (hmain.add (hasDerivAt_const (φ a) _)).neg

/-- Lagrange-multiplier stationarity of `fluxDiversification` on `∑_a φ_a = Δ` forces
`φ a = Δ / m`. -/
theorem equiFluxes_of_lagrange_multiplier {m : ℕ} {Δ μ : ℝ} (hΔ : 0 < Δ) {φ : Fin m → ℝ}
    (hpos : ∀ a : Fin m, 0 < φ a) (hsum : ∑ a : Fin m, φ a = Δ)
    (hlag : ∀ a : Fin m, -(Real.log (φ a / Δ) + 1) / (Δ * Real.log 2) = μ / Δ) :
    ∀ a : Fin m, φ a = Δ / (m : ℝ) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hconst : ∀ a : Fin m, φ a = Δ * Real.exp (-μ * Real.log 2 - 1) := fun a ↦ by
    have ha := hlag a
    have hlog_eq : Real.log (φ a / Δ) = -μ * Real.log 2 - 1 := by
      field_simp [hΔ.ne', hlog2] at ha; linarith
    have hexp := congrArg Real.exp hlog_eq
    rw [Real.exp_log (div_pos (hpos a) hΔ), div_eq_iff hΔ.ne'] at hexp; linarith
  intro a
  have hm_ne : (m : ℝ) ≠ 0 := fun hm0 ↦ Fin.elim0 (Nat.cast_eq_zero.mp hm0 ▸ a)
  have h1 : ∑ b : Fin m, φ b = ∑ _ : Fin m, (Δ * Real.exp (-μ * Real.log 2 - 1)) :=
    Finset.sum_congr rfl fun b _ ↦ hconst b
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [hconst a]; exact eq_div_of_mul_eq hm_ne (by linarith)

/-- Diversification entropy of the equal-flux allocation `fun _ ↦ Δ / m` equals `log_2 m`. -/
theorem fluxDiversification_equiFlux {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 0 < Δ) :
    fluxDiversification Δ (fun _ : Fin m ↦ Δ / (m : ℝ)) = Real.logb 2 m := by
  have hp := isProbDist_bernoulliFluxDist hΔ (equiFlux_mem_commodityResourceSimplex hm hΔ)
  have hunif : ∀ a : Fin m,
      bernoulliFluxDist Δ (fun _ : Fin m ↦ Δ / (m : ℝ)) a = (Fintype.card (Fin m) : ℝ)⁻¹ :=
    fun a ↦ by rw [bernoulliFluxDist_apply, Fintype.card_fin]; field_simp [hΔ.ne']
  rw [fluxDiversification_eq_finiteShannonEntropy_div_log_two,
    (finiteShannonEntropy_eq_log_card_iff hp).mpr hunif, Fintype.card_fin, Real.logb]

/-- A flux profile `φ ∈ commodityResourceSimplex m Δ` maximizes `fluxDiversification Δ` across
`commodityResourceSimplex m Δ` if and only if all fluxes are equal (`φ a = Δ / m`). -/
theorem max_fluxDiversification_iff_equiFluxes {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 0 < Δ)
    {φ : Fin m → ℝ} (hφ : φ ∈ commodityResourceSimplex m Δ) :
    (∀ ψ ∈ commodityResourceSimplex m Δ, fluxDiversification Δ ψ ≤ fluxDiversification Δ φ) ↔
      ∀ a : Fin m, φ a = Δ / (m : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpφ : IsProbDist (bernoulliFluxDist Δ φ) := isProbDist_bernoulliFluxDist hΔ hφ
  constructor
  · intro hmax
    have h := hmax _ (equiFlux_mem_commodityResourceSimplex hm hΔ)
    rw [fluxDiversification_equiFlux hm hΔ,
      fluxDiversification_eq_finiteShannonEntropy_div_log_two, Real.logb] at h
    have hle : finiteShannonEntropy (bernoulliFluxDist Δ φ) ≤ Real.log m := by
      simpa using finiteShannonEntropy_le_log_card hpφ
    have heq : finiteShannonEntropy (bernoulliFluxDist Δ φ) = Real.log (Fintype.card (Fin m)) := by
      rw [Fintype.card_fin]; exact le_antisymm hle ((div_le_div_iff_of_pos_right hlog2).mp h)
    intro a
    have ha := (finiteShannonEntropy_eq_log_card_iff hpφ).mp heq a
    rw [bernoulliFluxDist_apply, Fintype.card_fin, div_eq_iff hΔ.ne'] at ha
    rw [ha, inv_mul_eq_div]
  · intro hφ_eq ψ hψ
    rw [funext hφ_eq, fluxDiversification_equiFlux hm hΔ,
      fluxDiversification_eq_finiteShannonEntropy_div_log_two, Real.logb]
    exact div_le_div_of_nonneg_right
      (by simpa using finiteShannonEntropy_le_log_card (isProbDist_bernoulliFluxDist hΔ hψ))
      hlog2.le

/-- Commodity-indexed equal-flux theorem on `sellingInteractionSpace n` for commodity `b`. -/
theorem max_fluxDiversification_commodity_iff {B : ℕ} (n : Fin B → ℕ) (b : Fin B)
    (hn : 0 < n b) {Δ : Fin B → ℝ} (hΔ : 0 < Δ b) {φ : Fin (n b) → ℝ}
    (hφ : φ ∈ commodityResourceSimplex (n b) (Δ b)) :
    (∀ (ψ : Fin (n b) → ℝ) (hψ : ψ ∈ commodityResourceSimplex (n b) (Δ b)),
        diversificationForce (commodityDiversificationProb n b hΔ hψ) ≤
          diversificationForce (commodityDiversificationProb n b hΔ hφ)) ↔
      ∀ a : Fin (n b), φ a = Δ b / (n b : ℝ) := by
  rw [← max_fluxDiversification_iff_equiFluxes hn hΔ hφ]
  refine ⟨fun hmax ψ hψ ↦ ?_, fun hmax ψ hψ ↦ ?_⟩
  · have hle := (diversificationForce_le_iff_real _ _).mp (hmax ψ hψ)
    rwa [diversificationForceReal_commodityDiversificationProb,
      diversificationForceReal_commodityDiversificationProb] at hle
  · rw [diversificationForce_le_iff_real, diversificationForceReal_commodityDiversificationProb,
      diversificationForceReal_commodityDiversificationProb]
    exact hmax ψ hψ

/-- General interaction-space equal-flux theorem: in any interaction space `IS` over
`MarketEntity n` with adapting selling interactions `i_b : Fin (n b) ↪ I` initiated by the
companies `(a, b) ∈ commodityPopulation n b`, global resource simplex `commodityResourceSimplex`,
and Bernoulli diversification probabilities `Q_prob`, a goods state `γ : M.GoodsCarrier` maximizes
`diversificationForce` if and only if all company fluxes equal `Δ b / n b`. -/
theorem InteractionSpace.max_diversification_selling_iff_equiFluxes
    {B : ℕ} {n : Fin B → ℕ} {I : Type*} [MeasurableSpace I]
    (IS : InteractionSpace (MarketEntity n) I) (b : Fin B) (hn : 0 < n b)
    (i_b : Fin (n b) ↪ I)
    (hagent : ∀ a : Fin (n b), Sum.inl ⟨b, a⟩ ∈ IS.agents (i_b a))
    (M : IS.GlobalTrajectorySpace (commodityPopulation n b) (Set.range i_b))
    {Δ : Fin B → ℝ} (hΔ : 0 < Δ b)
    (fluxOf : M.GoodsCarrier → Fin (n b) → ℝ)
    (hR : Set.range fluxOf = commodityResourceSimplex (n b) (Δ b))
    (Q_prob : M.GoodsCarrier → ProbabilityMeasure (Set.range i_b))
    (hQ : ∀ (γ₀ : M.GoodsCarrier) (a : Fin (n b)),
      (Q_prob γ₀ : Measure (Set.range i_b)).real {⟨i_b a, ⟨a, rfl⟩⟩} =
        bernoulliFluxDist (Δ b) (fluxOf γ₀) a)
    (γ : M.GoodsCarrier) :
    IS.IsPopulationInteractionFamily (commodityPopulation n b) (Set.range i_b) ∧
      ((∀ γ' : M.GoodsCarrier,
          diversificationForce (Q_prob γ') ≤ diversificationForce (Q_prob γ)) ↔
        ∀ a : Fin (n b), fluxOf γ a = Δ b / (n b : ℝ)) := by
  have hpop : IS.IsPopulationInteractionFamily (commodityPopulation n b) (Set.range i_b) := by
    rw [IS.isPopulationInteractionFamily_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨Sum.inl ⟨b, a⟩, hagent a, mem_commodityPopulation_iff.mpr ⟨a, rfl⟩⟩
  let e : Fin (n b) ≃ Set.range i_b := Equiv.ofInjective i_b i_b.injective
  let : Fintype (Set.range i_b) := Fintype.ofEquiv (Fin (n b)) e
  have hreal : ∀ γ₀ : M.GoodsCarrier,
      diversificationForceReal (Q_prob γ₀) = fluxDiversification (Δ b) (fluxOf γ₀) := fun γ₀ ↦ by
    rw [diversificationForceReal_def, fluxDiversification_def]
    refine congrArg Neg.neg ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hea : e a = ⟨i_b a, ⟨a, rfl⟩⟩ := rfl
    rw [hea, hQ γ₀ a]
  have hγ_mem : fluxOf γ ∈ commodityResourceSimplex (n b) (Δ b) := hR ▸ ⟨γ, rfl⟩
  refine ⟨hpop, ?_⟩
  rw [← max_fluxDiversification_iff_equiFluxes hn hΔ hγ_mem]
  refine ⟨fun hmax ψ hψ ↦ ?_, fun hmax γ' ↦ ?_⟩
  · rcases hR.symm ▸ hψ with ⟨γ', rfl⟩
    have hle := (diversificationForce_le_iff_real (Q_prob γ') (Q_prob γ)).mp (hmax γ')
    rwa [hreal γ', hreal γ] at hle
  · rw [diversificationForce_le_iff_real (Q_prob γ') (Q_prob γ), hreal γ', hreal γ]
    exact hmax (fluxOf γ') (hR ▸ ⟨γ', rfl⟩)

/-! ### Deduction of equal commodity fluxes from the repaired power-law theorem -/

private lemma stateDiversification_coord_pos_of_three_le {m : ℕ} (hm : 3 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} (hx_pos : ∀ a : Fin m, 0 < x a) (hx_sum : ∑ a : Fin m, x a = 1) :
    0 < stateDiversification (fun a z ↦ z a) x := by
  let a0 : Fin m := ⟨0, by omega⟩
  let a1 : Fin m := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := fun h ↦ by simp [a0, a1] at h
  have hx0_lt : x a0 < 1 := by
    have hle : x a0 + x a1 ≤ ∑ a : Fin m, x a := by
      simpa [Finset.sum_pair ha01] using Finset.sum_le_sum_of_subset_of_nonneg
        (s := {a0, a1}) (Finset.subset_univ _) (fun a _ _ ↦ (hx_pos a).le)
    linarith [hx_pos a1]
  rw [stateDiversification_eq_finiteShannonEntropy_div_log_two]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  have hnonneg : ∀ a : Fin m, 0 ≤ Real.negMulLog (x a) := fun a ↦
    Real.negMulLog_nonneg (hx_pos a).le
      (hx_sum ▸ Finset.single_le_sum (fun b _ ↦ (hx_pos b).le) (Finset.mem_univ a))
  have ha0_pos : 0 < Real.negMulLog (x a0) := by
    rw [Real.negMulLog]; nlinarith [Real.log_neg (hx_pos a0) hx0_lt, hx_pos a0]
  exact lt_of_lt_of_le ha0_pos (Finset.single_le_sum (fun b _ ↦ hnonneg b) (Finset.mem_univ a0))

/-- Deduction of equal commodity fluxes directly from `powerLaw_of_simplex_min` for `3 ≤ m`
companies and constant positive unification cost `E_P = fun _ ↦ c` (`α = 0`), together with
`Real.exp 1 ≤ 1 / bernoulliFluxDist Δ φ ⟨0, _⟩`. -/
theorem equiFluxes_of_powerLaw_constant_cost {m : ℕ} (hm : 3 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    {c : ℝ} (hc : 0 < c) {φ : Fin m → ℝ} (hφ : φ ∈ commodityResourceSimplex m Δ)
    (hmax : ∀ ψ ∈ commodityResourceSimplex m Δ,
      fluxDiversification Δ ψ ≤ fluxDiversification Δ φ) :
    (∀ a : Fin m, φ a = Δ / (m : ℝ)) ∧
      bernoulliFluxDist Δ φ ⟨0, by omega⟩ = 1 / (m : ℝ) ∧
      Real.exp 1 ≤ 1 / bernoulliFluxDist Δ φ ⟨0, by omega⟩ := by
  have hm0 : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm0⟩
  obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image Finset.univ φ ⟨i0, Finset.mem_univ i0⟩
  let σ : Fin m ≃ Fin m := Equiv.swap i0 a_max
  let U : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ k : Fin m, 0 < x k}
  let q : Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦ x k
  let E_P : EuclideanSpace ℝ (Fin m) → ℝ := fun _ ↦ c
  let α : Fin m → EuclideanSpace ℝ (Fin m) → ℝ := 0
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ bernoulliFluxDist Δ φ (σ k))
  have hU : IsOpen U := by
    have hU_eq : U = ⋂ k : Fin m, {x : EuclideanSpace ℝ (Fin m) | 0 < x k} := by ext x; simp [U]
    exact hU_eq ▸ isOpen_iInter_of_finite fun k ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hφ_mem := mem_commodityResourceSimplex_iff.mp hφ
  have hy_pos : ∀ k : Fin m, 0 < y k := fun k ↦ div_pos (hφ_mem.1 (σ k)).1 hΔ
  have hy_sum : ∑ k : Fin m, y k = 1 := by
    change ∑ k : Fin m, bernoulliFluxDist Δ φ (σ k) = 1
    rw [Equiv.sum_comp σ]; exact (isProbDist_bernoulliFluxDist hΔ hφ).sum_eq_one
  have hy : y ∈ {x ∈ U | ∑ k : Fin m, x (k.castLE le_rfl) = 1} := ⟨hy_pos, hy_sum⟩
  have hDy_eq : stateDiversification q y = fluxDiversification Δ φ := by
    rw [stateDiversification_apply, fluxDiversification_def]
    exact congrArg Neg.neg (Equiv.sum_comp σ
      (fun a ↦ bernoulliFluxDist Δ φ a * Real.logb 2 (bernoulliFluxDist Δ φ a)))
  have hD_le : ∀ x ∈ {x ∈ U | ∑ k : Fin m, x (k.castLE le_rfl) = 1},
      stateDiversification q x ≤ stateDiversification q y := by
    intro x hx
    let ψ : Fin m → ℝ := fun a ↦ Δ * x (σ.symm a)
    have hψ : ψ ∈ commodityResourceSimplex m Δ := mem_commodityResourceSimplex_iff.mpr
      ⟨fun a ↦ ⟨mul_pos hΔ (hx.1 (σ.symm a)), mul_le_of_le_one_right hΔ.le
        (hx.2 ▸ Finset.single_le_sum (fun k _ ↦ (hx.1 k).le) (Finset.mem_univ (σ.symm a)))⟩,
        by rw [← Finset.mul_sum, Equiv.sum_comp σ.symm, show ∑ k : Fin m, x k = 1 from hx.2,
          mul_one]⟩
    have hψ_div : fluxDiversification Δ ψ = stateDiversification q x := by
      rw [fluxDiversification_def, stateDiversification_apply]
      simp_rw [show ∀ a : Fin m, bernoulliFluxDist Δ ψ a = x (σ.symm a) from
        fun a ↦ mul_div_cancel_left₀ _ hΔ.ne']
      exact congrArg Neg.neg (Equiv.sum_comp σ.symm (fun k ↦ x k * Real.logb 2 (x k)))
    rw [hDy_eq, ← hψ_div]; exact hmax ψ hψ
  have hratio := ratio_min_of_emergent_cost_and_diversification
    (S_P := {x ∈ U | ∑ k : Fin m, x (k.castLE le_rfl) = 1}) (y := y) (q := q) (E_P := E_P) hc
    (stateDiversification_coord_pos_of_three_le hm hy_pos hy_sum) (fun _ _ ↦ le_rfl) hD_le
  have hnorm_y : powerLawNorm q E_P α y = (m : ℝ) := by simp [powerLawNorm_apply, α]
  have hN : 1 / q i0 y ≤ powerLawNorm q E_P α y := by
    have hq0 : q i0 y = φ a_max / Δ := by
      change bernoulliFluxDist Δ φ (σ i0) = φ a_max / Δ; simp [σ, bernoulliFluxDist_apply]
    rw [hnorm_y, hq0, one_div_div, div_le_iff₀ (hφ_mem.1 a_max).1]
    simpa [hφ_mem.2] using
      (Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ ha_max a (Finset.mem_univ a))
  have hpl := powerLaw_of_simplex_min hm0 le_rfl hU hy
    (fun x hx ↦ ⟨fun k ↦ (hx.1 k).le, hx.2⟩) (fun _ _ _ ↦ rfl) contDiffOn_const
    (fun _ _ ↦ hc) hratio.1
    (fun x hx ↦ hratio.2 x hx (stateDiversification_coord_pos_of_three_le hm hx.1 hx.2))
    (fun k _ ↦ by simp [coordPartialDeriv_apply, α]) hN
  have hq0_eq : q i0 y = 1 / (m : ℝ) := hpl.2.trans (by rw [hnorm_y])
  have hbernoulli_all : ∀ a : Fin m, bernoulliFluxDist Δ φ a = 1 / (m : ℝ) := fun a ↦ by
    have hk := hpl.1 (σ.symm a)
    simp only [α, Pi.zero_apply, neg_zero, zero_mul, Real.rpow_zero, mul_one] at hk
    exact (show q (σ.symm a) y = bernoulliFluxDist Δ φ a by
      change bernoulliFluxDist Δ φ (σ (σ.symm a)) = _; simp).symm.trans (hk.trans hq0_eq)
  have hφ_all : ∀ a : Fin m, φ a = Δ / (m : ℝ) := fun a ↦ by
    have ha := hbernoulli_all a
    rw [bernoulliFluxDist_apply, div_eq_iff hΔ.ne'] at ha; rw [ha]; ring
  refine ⟨hφ_all, hbernoulli_all i0, ?_⟩
  rw [hbernoulli_all i0, one_div_one_div]
  linarith [Real.exp_one_lt_d9, (Nat.ofNat_le_cast.mpr hm : (3 : ℝ) ≤ m)]

/-! ### End-to-end emergent-pattern instantiation on `sellingInteractionSpace` -/

/-- Concrete `B = 2`, `n = ![3, 3]` stochastic realization of `sellingInteractionSpace ![3, 3]`
on sample space `commodityResourceSimplex 3 Δ` characterizing emergent patterns
(`IsEmergentPattern`) under constant nonnegative cost `c₀` by equal fluxes `∀ a, φ a = Δ / 3`. -/
theorem exists_sellingIS_emergentPattern_equiFluxes {Δ : ℝ} (hΔ : 0 < Δ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ (proc : (sellingInteractionSpace ![3, 3]).StochasticRealization
          ↥(commodityResourceSimplex 3 Δ))
      (M : (sellingInteractionSpace ![3, 3]).GlobalTrajectorySpace
          (commodityPopulation ![3, 3] 0) (commodityInteractions ![3, 3] 0))
      (hM : proc.AdmitsTrajectorySpace M)
      (P_prob : M.Carrier → Fin 1 → ProbabilityMeasure (commodityPopulation ![3, 3] 0))
      (Q_prob : M.GoodsCarrier → ProbabilityMeasure (commodityInteractions ![3, 3] 0))
      (traj : ∀ φ : Fin 3 → ℝ, φ ∈ commodityResourceSimplex 3 Δ → M.Carrier),
      (∀ (φ : Fin 3 → ℝ) (hφ : φ ∈ commodityResourceSimplex 3 Δ),
        diversificationForce (Q_prob (M.goodsOf (traj φ hφ))) =
          ENNReal.ofReal (fluxDiversification Δ φ)) ∧
      (∀ (φ : Fin 3 → ℝ) (hφ : φ ∈ commodityResourceSimplex 3 Δ),
        (sellingInteractionSpace ![3, 3]).IsEmergentPattern proc M hM P_prob
            (fun _ _ _ ↦ c₀) Q_prob (traj φ hφ) ↔
          ∀ a : Fin 3, φ a = Δ / 3) := by
  let u0 : ↥(commodityResourceSimplex 3 Δ) :=
    ⟨fun _ : Fin 3 ↦ Δ / (3 : ℕ), equiFlux_mem_commodityResourceSimplex (by decide) hΔ⟩
  let act1 : (Σ b : Fin 2, Fin (![3, 3] b)) → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩
  let goodsVal : ↥(commodityResourceSimplex 3 Δ) →
      ∀ i : (Σ b : Fin 2, Fin (![3, 3] b)), (sellingInteractionSpace ![3, 3]).Resource i :=
    fun ω i ↦ show ℝ from Fin.cases (motive := fun b ↦ Fin (![3, 3] b) → ℝ)
      (fun a : Fin 3 ↦ ω.1 a) (fun _ _ ↦ Δ / 3) i.1 i.2
  let proc : (sellingInteractionSpace ![3, 3]).StochasticRealization
      ↥(commodityResourceSimplex 3 Δ) :=
    ⟨(Measure.dirac u0).toProbabilityMeasure,
      fun ω _ e ↦ (act1, goodsVal ω, show (sellingInteractionSpace ![3, 3]).ProperSpace e
        from (0 : ℝ)),
      fun _ _ t ↦ (t, t, t), fun _ _ _ ↦ Set.univ⟩
  let iOf : Fin 3 → commodityInteractions ![3, 3] 0 :=
    fun a ↦ ⟨⟨0, a⟩, mem_commodityInteractions_iff.mpr rfl⟩
  let extractFluxAt : ∀ {t : (sellingInteractionSpace ![3, 3]).timeInterval},
      (∀ i : commodityInteractions ![3, 3] 0, (sellingInteractionSpace ![3, 3]).upToInterval t →
        (sellingInteractionSpace ![3, 3]).Resource i.1) → (Fin 3 → ℝ) :=
    fun {t} g a ↦ g (iOf a) ⟨(sellingInteractionSpace ![3, 3]).tst, le_rfl, t.2.1⟩
  let M : (sellingInteractionSpace ![3, 3]).GlobalTrajectorySpace
      (commodityPopulation ![3, 3] 0) (commodityInteractions ![3, 3] 0) :=
    ⟨fun t ↦ {x | extractFluxAt ((sellingInteractionSpace ![3, 3]).extractGoodsAt x) ∈
      commodityResourceSimplex 3 Δ}, fun _ ↦ Set.univ, fun _ ↦ Set.univ⟩
  have heval_restrict : ∀ (ω : ↥(commodityResourceSimplex 3 Δ))
      (t : (sellingInteractionSpace ![3, 3]).timeInterval),
      extractFluxAt ((sellingInteractionSpace ![3, 3]).extractGoodsAt
        (proc.restrictEntityPath (commodityPopulation ![3, 3] 0)
          (commodityInteractions ![3, 3] 0) ω t)) = ω.1 := fun ω t ↦ by
    ext a
    simp only [extractFluxAt, iOf, proc, goodsVal,
      InteractionSpace.StochasticRealization.extractGoodsAt_restrictEntityPath,
      InteractionSpace.StochasticRealization.goodsProcess_apply]
    rfl
  have hM : proc.AdmitsTrajectorySpace M := fun ω t ↦
    ⟨by change extractFluxAt _ ∈ commodityResourceSimplex 3 Δ; rw [heval_restrict ω t]; exact ω.2,
      trivial, trivial⟩
  let e0 : commodityPopulation ![3, 3] 0 :=
    ⟨Sum.inl ⟨0, (0 : Fin 3)⟩, mem_commodityPopulation_iff.mpr ⟨(0 : Fin 3), rfl⟩⟩
  let P_prob : M.Carrier → Fin 1 → ProbabilityMeasure (commodityPopulation ![3, 3] 0) :=
    fun _ _ ↦ (Measure.dirac e0).toProbabilityMeasure
  have hflux_mem : ∀ γ : M.GoodsCarrier, extractFluxAt γ.2.1 ∈ commodityResourceSimplex 3 Δ := by
    rintro ⟨_, _, _, hx, rfl⟩; exact hx
  let Q_prob : M.GoodsCarrier → ProbabilityMeasure (commodityInteractions ![3, 3] 0) :=
    fun γ ↦ commodityDiversificationProb ![3, 3] 0 (Δ := fun _ ↦ Δ) hΔ (hflux_mem γ)
  let tEnd := (sellingInteractionSpace ![3, 3]).endTime
  let traj : ∀ φ : Fin 3 → ℝ, φ ∈ commodityResourceSimplex 3 Δ → M.Carrier :=
    fun φ hφ ↦ proc.sampleTrajectory hM ⟨φ, hφ⟩ tEnd
  have hQ_sample : ∀ (ω : ↥(commodityResourceSimplex 3 Δ))
      (s : (sellingInteractionSpace ![3, 3]).timeInterval),
      diversificationForce (Q_prob (proc.sampleGoods hM ω s)) =
        ENNReal.ofReal (fluxDiversification Δ ω.1) := fun ω s ↦
    (diversificationForce_commodityDiversificationProb ![3, 3] 0 (Δ := fun _ ↦ Δ) hΔ
      (hflux_mem (proc.sampleGoods hM ω s))).trans
      (congrArg (fun z ↦ ENNReal.ofReal (fluxDiversification Δ z)) (heval_restrict ω s))
  refine ⟨proc, M, hM, P_prob, Q_prob, traj, fun φ hφ ↦ hQ_sample ⟨φ, hφ⟩ tEnd, fun φ hφ ↦ ?_⟩
  rw [(sellingInteractionSpace ![3, 3]).isEmergentPattern_iff_of_const_cost proc M hM P_prob
    (fun _ ↦ c₀) (fun _ ↦ hc₀) Q_prob
    (isPopulationInteractionFamily_sellingInteractionSpace ![3, 3] 0) (traj φ hφ)]
  have hcast : ∀ a : Fin 3, (φ a = Δ / ((3 : ℕ) : ℝ)) ↔ φ a = Δ / 3 := by norm_num
  rw [show (∀ a : Fin 3, φ a = Δ / 3) ↔ ∀ a : Fin 3, φ a = Δ / ((3 : ℕ) : ℝ) from
    forall_congr' fun a ↦ (hcast a).symm,
    ← max_fluxDiversification_iff_equiFluxes (by decide) hΔ hφ]
  refine ⟨fun hdom ψ hψ ↦ ?_, fun hmax ω s ↦ ?_⟩
  · have hle := hdom ⟨ψ, hψ⟩ tEnd
    rw [hQ_sample ⟨ψ, hψ⟩ tEnd, show M.goodsOf (traj φ hφ) = proc.sampleGoods hM ⟨φ, hφ⟩ tEnd
      from rfl, hQ_sample ⟨φ, hφ⟩ tEnd] at hle
    have hφ_nonneg : 0 ≤ fluxDiversification Δ φ := by
      rw [fluxDiversification_eq_diversificationForceReal (isProbDist_bernoulliFluxDist hΔ hφ)]
      exact diversificationForceReal_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff hφ_nonneg).mp hle
  · rw [hQ_sample ω s, show M.goodsOf (traj φ hφ) = proc.sampleGoods hM ⟨φ, hφ⟩ tEnd from rfl,
      hQ_sample ⟨φ, hφ⟩ tEnd]
    exact ENNReal.ofReal_le_ofReal (hmax ω.1 ω.2)

end Papers.arxiv_2407_02181
