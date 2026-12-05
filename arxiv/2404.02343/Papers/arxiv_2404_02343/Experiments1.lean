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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2404_02343.Duality

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases

/-!
# Multi-Asset Option Payoffs, Gaussian Benchmark Model, and Experiment 1

This module formalizes multi-asset option payoffs and bounded continuous variants, nested
option-implied information monotonicity, the multivariate Gaussian benchmark pricing model, the
three-asset call-on-max option hierarchies of Experiment 1, concrete multi-asset superhedging
witnesses, and counterexamples to additivity of the superhedging strategy set and price functional
in Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.callOnMaxPayoff`, `callOnMinPayoff`, `putOnMinPayoff`,
  `basketCallPayoff`, `cappedCallOnMax`, `cappedCallOnMin`, `cappedPutOnMin`, `cappedBasketCall`.
* `Papers.arxiv_2404_02343.consistentMeasures_anti_of_embed`, `superhedgingPrice_anti_of_embed`,
  `superhedgingPrice_anti_of_subset`, and `reference_le_superhedgingPrice`.
* `Papers.arxiv_2404_02343.gaussianBenchmarkMeasure`, `instIsProbabilityMeasureGaussianBenchmark`,
  `posSemidef_exp1CorrelationMatrix`, `posSemidef_exp1CovarianceMatrix`,
  `exp1CaseBound_chain_one`, `exp1CaseBound_chain_two`, and `exp1CaseBound_supersedes`.
* `Papers.arxiv_2404_02343.threeAssetCallOnMaxWitness`, `twoAssetCallOnMaxWitness`,
  `superhedgingPrice_not_additive_witness`, and `superhedgingStrategies_not_additive_witness`.

## Source correspondence

Formalizes the Gaussian benchmark setup and Subsection 5.1 (`\label{sec:results}`,
`\eqref{eq:exp1}`, `\label{E11}`–`\label{E19}`) of
`main.tex` (`arXiv:2404.02343v1`), plus counterexamples to the
additivity remarks in Steps I and II of the proof of Proposition `dr`.

## Formalization Notes

Steps I and II of Proposition `dr` write `\Theta(f + g) = \Theta(f) + \Theta(g)` and
`\Phi(f + g) = \Phi(f) + \Phi(g)` rather than inclusion and subadditivity; see
`superhedgingStrategies_not_additive_witness` and `superhedgingPrice_not_additive_witness`.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Pointwise ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Multi-Asset Payoffs and Bounded Variants -/

/-- Payoff of a call-on-max option `(max_{j ∈ S} x_j - K)^+` on a nonempty asset subset `S`. -/
def callOnMaxPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (S.sup' hS x - K) 0
@[simp, grind =] theorem callOnMaxPayoff_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : callOnMaxPayoff S hS K x = max (S.sup' hS x - K) 0 := by rfl
/-- Payoff of a call-on-min option `(min_{j ∈ S} x_j - K)^+` on a nonempty asset subset `S`. -/
def callOnMinPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (S.inf' hS x - K) 0
@[simp, grind =] theorem callOnMinPayoff_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : callOnMinPayoff S hS K x = max (S.inf' hS x - K) 0 := by rfl
/-- Payoff of a put-on-min option `(K - min_{j ∈ S} x_j)^+` on a nonempty asset subset `S`. -/
def putOnMinPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (K - S.inf' hS x) 0
@[simp, grind =] theorem putOnMinPayoff_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : putOnMinPayoff S hS K x = max (K - S.inf' hS x) 0 := by rfl
/-- Payoff of an equally weighted basket call option `((1 / |S|) ∑_{j ∈ S} x_j - K)^+`. -/
def basketCallPayoff {d : ℕ} (S : Finset (Fin d)) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max ((∑ j ∈ S, x j) / (S.card : ℝ) - K) 0
@[simp, grind =] theorem basketCallPayoff_apply {d : ℕ} (S : Finset (Fin d)) (K : ℝ)
    (x : Fin d → ℝ) : basketCallPayoff S K x = max ((∑ j ∈ S, x j) / (S.card : ℝ) - K) 0 := by rfl

private lemma continuous_finset_sup' {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    Continuous (fun x : Fin d → ℝ ↦ S.sup' hS x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a s has hs ih =>
    exact (funext fun x ↦ Finset.sup'_cons hs x :
      (fun x : Fin d → ℝ ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) x) = _) ▸
      (continuous_apply a).max ih

private lemma continuous_finset_inf' {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    Continuous (fun x : Fin d → ℝ ↦ S.inf' hS x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a s has hs ih =>
    exact (funext fun x ↦ Finset.inf'_cons hs x :
      (fun x : Fin d → ℝ ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) x) = _) ▸
      (continuous_apply a).min ih

/-- Pointwise ordering between call-on-min and equally weighted basket call payoffs. -/
theorem callOnMinPayoff_le_basketCallPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : callOnMinPayoff S hS K x ≤ basketCallPayoff S K x := by
  have hsum : (S.card : ℝ) * S.inf' hS x ≤ ∑ j ∈ S, x j := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j hj ↦ Finset.inf'_le x hj : ∑ _j ∈ S, S.inf' hS x ≤ ∑ j ∈ S, x j)
  exact max_le_max_right 0 (sub_le_sub_right ((le_div_iff₀' (Nat.cast_pos.mpr hS.card_pos)).mpr
    hsum) K)

/-- Pointwise ordering between equally weighted basket call and call-on-max payoffs. -/
theorem basketCallPayoff_le_callOnMaxPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : basketCallPayoff S K x ≤ callOnMaxPayoff S hS K x := by
  have hsum : ∑ j ∈ S, x j ≤ S.sup' hS x * (S.card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum fun j hj ↦ Finset.le_sup' x hj : ∑ j ∈ S, x j ≤ ∑ _j ∈ S, S.sup' hS x)
  exact max_le_max_right 0 (sub_le_sub_right ((div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)).mpr
    hsum) K)

/-- Packages a nonnegative continuous payoff on `Fin d → ℝ` capped at `M ≥ 0` into BCF. -/
def cappedNonnegBCF {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg_cont : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (M : ℝ) (hM : 0 ≤ M) : (Fin d → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ min M (g x), continuous_const.min hg_cont⟩ M
    fun x y ↦ by
      rw [Real.dist_eq]; change |min M (g x) - min M (g y)| ≤ M
      have := le_min hM (hg_nonneg x); have := min_le_left M (g x)
      have := le_min hM (hg_nonneg y); have := min_le_left M (g y)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
@[simp, grind =] theorem cappedNonnegBCF_apply {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x) (M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedNonnegBCF g hg_cont hg_nonneg M hM x = min M (g x) := by rfl
/-- Bounded capped call-on-max payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedCallOnMax {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K M : ℝ) (hM : 0 ≤ M) :
    (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (callOnMaxPayoff S hS K)
    (((continuous_finset_sup' S hS).sub continuous_const).max continuous_const)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedCallOnMax_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedCallOnMax S hS K M hM x = min M (callOnMaxPayoff S hS K x) := by rfl
/-- Bounded capped call-on-min payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedCallOnMin {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K M : ℝ) (hM : 0 ≤ M) :
    (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (callOnMinPayoff S hS K)
    (((continuous_finset_inf' S hS).sub continuous_const).max continuous_const)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedCallOnMin_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedCallOnMin S hS K M hM x = min M (callOnMinPayoff S hS K x) := by rfl
/-- Bounded capped put-on-min payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedPutOnMin {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K M : ℝ) (hM : 0 ≤ M) :
    (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (putOnMinPayoff S hS K)
    ((continuous_const.sub (continuous_finset_inf' S hS)).max continuous_const)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedPutOnMin_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedPutOnMin S hS K M hM x = min M (putOnMinPayoff S hS K x) := by rfl
/-- Bounded capped basket call payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedBasketCall {d : ℕ} (S : Finset (Fin d)) (K M : ℝ) (hM : 0 ≤ M) : (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (basketCallPayoff S K) (by unfold basketCallPayoff; fun_prop)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedBasketCall_apply {d : ℕ} (S : Finset (Fin d)) (K M : ℝ)
    (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedBasketCall S K M hM x = min M (basketCallPayoff S K x) := by rfl
/-- Pointwise ordering between capped call-on-min and capped basket call payoffs. -/
theorem cappedCallOnMin_le_cappedBasketCall {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) : cappedCallOnMin S hS K M hM ≤ cappedBasketCall S K M hM :=
  fun x ↦ min_le_min_left M (callOnMinPayoff_le_basketCallPayoff S hS K x)
/-- Pointwise ordering between capped basket call and capped call-on-max payoffs. -/
theorem cappedBasketCall_le_cappedCallOnMax {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) : cappedBasketCall S K M hM ≤ cappedCallOnMax S hS K M hM :=
  fun x ↦ min_le_min_left M (basketCallPayoff_le_callOnMaxPayoff S hS K x)

/-! ### Nested Information Monotonicity and Reference-Model Lower Bound -/

/-- Adding traded multi-asset options shrinks `consistentMeasures` along `e : ι₁ ↪ ι₂`. -/
theorem consistentMeasures_anti_of_embed {d : ℕ} {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂)
    (ν : Fin d → Measure ℝ) (φ : ι₂ → (Fin d → ℝ) →ᵇ ℝ) (p : ι₂ → ℝ) :
    consistentMeasures ν φ p ⊆ consistentMeasures ν (φ ∘ e) (p ∘ e) :=
  fun _ ⟨hprob, hmarg, hint⟩ ↦ ⟨hprob, hmarg, fun i ↦ hint (e i)⟩
/-- Any consistent reference measure `μ_ref` lower-bounds `superhedgingPrice ν φ p f`. -/
theorem reference_le_superhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (μ_ref : Measure (Fin d → ℝ)) (hμ : μ_ref ∈ consistentMeasures ν φ p) :
    ∫ x, f x ∂μ_ref ≤ superhedgingPrice ν φ p f := by
  rw [superhedgingPrice_def]
  exact le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) fun _ ⟨⟨_, _⟩, hsb, h⟩ ↦
    h ▸ integral_le_strategyCost_of_mem_consistentMeasures hμ hsb
/-- Adding traded multi-asset options lowers `superhedgingPrice` along `e : ι₁ ↪ ι₂`. -/
theorem superhedgingPrice_anti_of_embed {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hd : 0 < d) (e : ι₁ ↪ ι₂) (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (φ : ι₂ → (Fin d → ℝ) →ᵇ ℝ) (p : ι₂ → ℝ)
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν φ p f ≤ superhedgingPrice ν (φ ∘ e) (p ∘ e) f := by
  obtain ⟨μ, hμ, _, heq⟩ := exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hNA f
  exact heq.trans_le (reference_le_superhedgingPrice hd ν (φ ∘ e) (p ∘ e) f μ
    (consistentMeasures_anti_of_embed e ν φ p hμ))
/-- Subset monotonicity of `superhedgingPrice` over finite option sets `I₁ ⊆ I₂`. -/
theorem superhedgingPrice_anti_of_subset {d : ℕ} {α : Type*} (hd : 0 < d) {I₁ I₂ : Finset α}
    (hsub : I₁ ⊆ I₂) (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (φ : α → (Fin d → ℝ) →ᵇ ℝ) (p : α → ℝ)
    (hNA : ¬ ExistsUniformStrongArbitrage ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1))
    (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) f ≤
      superhedgingPrice ν (fun i : ↥I₁ ↦ φ i.1) (fun i : ↥I₁ ↦ p i.1) f :=
  superhedgingPrice_anti_of_embed hd ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext
    (Subtype.mk.inj h)⟩ ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) hNA f
/-- For `∅ : Finset α`, `superhedgingPrice` equals the `Empty`-indexed base bound. -/
theorem superhedgingPrice_empty_finset_eq {d : ℕ} {α : Type*} (ν : Fin d → Measure ℝ)
    (φ : α → (Fin d → ℝ) →ᵇ ℝ) (p : α → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν (fun i : ↥(∅ : Finset α) ↦ φ i.1) (fun i : ↥(∅ : Finset α) ↦ p i.1) f =
      superhedgingPrice ν (Empty.elim : Empty → (Fin d → ℝ) →ᵇ ℝ) Empty.elim f := by
  rw [superhedgingPrice_def, superhedgingPrice_def]; congr 1; ext c
  simp only [Set.mem_image, Prod.exists, mem_superhedgingStrategies_iff, strategyPayoff_apply,
    strategyCost_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact ⟨fun ⟨ψ, _, h, hc⟩ ↦ ⟨ψ, Empty.elim, h, hc⟩,
    fun ⟨ψ, _, h, hc⟩ ↦ ⟨ψ, fun i ↦ (Finset.notMem_empty i.1 i.2).elim, h, hc⟩⟩
/-- Existence of a consistent pricing measure rules out uniform strong arbitrage. -/
theorem noArbitrage_of_mem_consistentMeasures {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {μ : Measure (Fin d → ℝ)}
    (hμ : μ ∈ consistentMeasures ν φ p) : ¬ ExistsUniformStrongArbitrage ν φ p := by
  rintro ⟨ψ, b, ε, hε, hsuper, hcost⟩; have _ : IsProbabilityMeasure μ := hμ.1
  have hle := integral_le_strategyCost_of_mem_consistentMeasures hμ hsuper
  have hint : ∫ x, BoundedContinuousFunction.const (Fin d → ℝ) ε x ∂μ = ε := by simp
  linarith
/-- One-dimensional marginal family induced by a reference measure `μ_ref` on `Fin d → ℝ`. -/
def benchmarkMarginals {d : ℕ} (μ_ref : Measure (Fin d → ℝ)) : Fin d → Measure ℝ :=
  fun j ↦ μ_ref.map (Function.eval j)
@[simp] theorem benchmarkMarginals_apply {d : ℕ} (μ_ref : Measure (Fin d → ℝ)) (j : Fin d) :
    benchmarkMarginals μ_ref j = μ_ref.map (Function.eval j) := by rfl
/-- Each marginal induced by a probability measure `μ_ref` is a probability measure. -/
instance instIsProbabilityMeasureBenchmarkMarginals {d : ℕ} (μ_ref : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ_ref] (j : Fin d) : IsProbabilityMeasure (benchmarkMarginals μ_ref j) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).mpr inferInstance
/-- Any probability measure `μ_ref` belongs to the consistent set of its generated market. -/
theorem mem_consistentMeasures_benchmarkMarginals {d : ℕ} {ι : Type*}
    (μ_ref : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ_ref] (φ : ι → (Fin d → ℝ) →ᵇ ℝ) :
    μ_ref ∈ consistentMeasures (benchmarkMarginals μ_ref) φ (fun i ↦ ∫ x, φ i x ∂μ_ref) :=
  ⟨inferInstance, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Multivariate Gaussian Benchmark Model and Experiment 1 -/

/-- Multivariate Gaussian benchmark measure on `Fin d → ℝ` with mean `μ` and covariance `S`. -/
def gaussianBenchmarkMeasure {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Measure (Fin d → ℝ) :=
  (ProbabilityTheory.multivariateGaussian μ S).map (EuclideanSpace.equiv (Fin d) ℝ)
/-- `gaussianBenchmarkMeasure μ S` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureGaussianBenchmark {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (gaussianBenchmarkMeasure μ S) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
/-- `gaussianBenchmarkMeasure` belongs to `consistentMeasures` for its generated prices. -/
theorem gaussianBenchmarkMeasure_mem_consistentMeasures {d : ℕ} {ι : Type*}
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) :
    gaussianBenchmarkMeasure μ S ∈
      consistentMeasures (fun j ↦ (gaussianBenchmarkMeasure μ S).map (Function.eval j)) φ
        (fun i ↦ ∫ x, φ i x ∂gaussianBenchmarkMeasure μ S) :=
  mem_consistentMeasures_benchmarkMarginals (gaussianBenchmarkMeasure μ S) φ
/-- Scaling a positive semidefinite correlation matrix `R` by `T ≥ 0` and volatilities `σ`
yields a positive semidefinite covariance matrix. -/
theorem posSemidef_covariance_of_correlation {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) :
    (Matrix.of fun i j ↦ T * σ i * σ j * R i j).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ T * σ i * σ j * R i j) =
      T • ((Matrix.diagonal σ)ᴴ * R * Matrix.diagonal σ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_conjTranspose, star_trivial, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  exact heq ▸ (hR.conjTranspose_mul_mul_same (Matrix.diagonal σ)).smul hT

/-- Initial asset price vector `S_0 = (10, 10, 10)` in Experiment 1. -/
def exp1InitialPrices : Fin 3 → ℝ := ![10, 10, 10]
/-- Option maturity `T = 1.5` years in Experiment 1. -/
def exp1Maturity : ℝ := 3 / 2
/-- Volatility vector `σ = (0.3, 0.4, 0.5)` in Experiment 1. -/
def exp1Volatilities : Fin 3 → ℝ := ![3 / 10, 4 / 10, 5 / 10]
/-- Correlation matrix `ρ` with `1` on the diagonal and `0.5` off-diagonal in Experiment 1. -/
def exp1CorrelationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
/-- Covariance matrix `Σ_{ij} = T * σ_i * σ_j * ρ_{ij}` in Experiment 1. -/
def exp1CovarianceMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ exp1Maturity * exp1Volatilities i * exp1Volatilities j *
    exp1CorrelationMatrix i j
/-- Three-asset Gaussian benchmark measure for Experiment 1 centered at `exp1InitialPrices`. -/
def exp1GaussianMeasure : Measure (Fin 3 → ℝ) :=
  gaussianBenchmarkMeasure ((EuclideanSpace.equiv (Fin 3) ℝ).symm exp1InitialPrices)
    exp1CovarianceMatrix
/-- `exp1GaussianMeasure` is a Borel probability measure on `Fin 3 → ℝ`. -/
instance instIsProbabilityMeasureExp1Gaussian : IsProbabilityMeasure exp1GaussianMeasure :=
  instIsProbabilityMeasureGaussianBenchmark _ _
/-- Positive semidefiniteness of `exp1CorrelationMatrix`. -/
theorem posSemidef_exp1CorrelationMatrix : exp1CorrelationMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [exp1CorrelationMatrix]) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, exp1CorrelationMatrix, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  rw [show x 0 * (1 * x 0 + 1 / 2 * x 1 + 1 / 2 * x 2) +
    x 1 * (1 / 2 * x 0 + 1 * x 1 + 1 / 2 * x 2) + x 2 * (1 / 2 * x 0 + 1 / 2 * x 1 + 1 * x 2) =
    (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 + x 1 + x 2) ^ 2) by ring]; positivity
/-- Positive semidefiniteness of `exp1CovarianceMatrix`. -/
theorem posSemidef_exp1CovarianceMatrix : exp1CovarianceMatrix.PosSemidef :=
  posSemidef_covariance_of_correlation (by norm_num [exp1Maturity]) exp1Volatilities
    posSemidef_exp1CorrelationMatrix
/-- Coordinate covariances and variances of `multivariateGaussian` for Experiment 1. -/
theorem covariance_and_variance_eval_exp1 (μ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    cov[fun x ↦ x i, fun x ↦ x j;
      ProbabilityTheory.multivariateGaussian μ exp1CorrelationMatrix] =
      (if i = j then 1 else 1 / 2) ∧
    cov[fun x ↦ x i, fun x ↦ x j;
      ProbabilityTheory.multivariateGaussian μ exp1CovarianceMatrix] = exp1CovarianceMatrix i j ∧
    Var[fun x ↦ x i; ProbabilityTheory.multivariateGaussian μ exp1CovarianceMatrix] =
      exp1Maturity * exp1Volatilities i ^ 2 := by
  refine ⟨ProbabilityTheory.covariance_eval_multivariateGaussian posSemidef_exp1CorrelationMatrix
    i j, ProbabilityTheory.covariance_eval_multivariateGaussian posSemidef_exp1CovarianceMatrix i j,
    ?_⟩
  rw [ProbabilityTheory.variance_eval_multivariateGaussian posSemidef_exp1CovarianceMatrix i]
  simp only [exp1CovarianceMatrix, exp1CorrelationMatrix, Matrix.of_apply, ↓reduceIte]; ring
/-- The four multi-asset call-on-max payoff families `φ₁, φ₂, φ₃, φ₄` in Experiment 1. -/
inductive Exp1OptionFamily : Type | max12 | max23 | max13 | max123 deriving DecidableEq

/-- Bounded capped payoff in `(Fin 3 → ℝ) →ᵇ ℝ` for an Experiment 1 option `(family, strike)`. -/
def exp1OptionPayoff (M : ℝ) (hM : 0 ≤ M) : Exp1OptionFamily × ℕ → (Fin 3 → ℝ) →ᵇ ℝ
  | (.max12, K) => cappedCallOnMax {0, 1} ⟨0, by decide⟩ K M hM
  | (.max23, K) => cappedCallOnMax {1, 2} ⟨1, by decide⟩ K M hM
  | (.max13, K) => cappedCallOnMax {0, 2} ⟨0, by decide⟩ K M hM
  | (.max123, K) => cappedCallOnMax Finset.univ ⟨0, by decide⟩ K M hM
/-- Target 3-asset call-on-max payoff `(x₀ ∨ x₁ ∨ x₂ - K)^+` capped at `M` in Experiment 1. -/
def exp1TargetPayoff (K M : ℝ) (hM : 0 ≤ M) : (Fin 3 → ℝ) →ᵇ ℝ :=
  cappedCallOnMax Finset.univ ⟨0, by decide⟩ K M hM
/-- Traded option sets for the nine Experiment 1 information cases indexed by `Fin 9`. -/
def exp1CaseOptions : Fin 9 → Finset (Exp1OptionFamily × ℕ)
  | 0 => ∅
  | 1 => {(.max12, 6)}
  | 2 => {(.max12, 6), (.max23, 6)}
  | 3 => {(.max12, 6), (.max23, 6), (.max13, 5), (.max13, 6), (.max13, 7)}
  | 4 => {(.max12, 6), (.max23, 6), (.max13, 5), (.max13, 6), (.max13, 7), (.max123, 5),
      (.max123, 7)}
  | 5 => ({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)
  | 6 => (({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)) ∪
      (({6, 11, 13, 15} : Finset ℕ).image (.max23, ·))
  | 7 => (({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)) ∪
      (({6, 11, 13, 15} : Finset ℕ).image (.max23, ·)) ∪
      (({5, 6, 7, 11, 13} : Finset ℕ).image (.max13, ·))
  | 8 => (({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)) ∪
      (({6, 11, 13, 15} : Finset ℕ).image (.max23, ·)) ∪
      (({5, 6, 7, 11, 13} : Finset ℕ).image (.max13, ·)) ∪
      (({5, 7} : Finset ℕ).image (.max123, ·))
/-- Exact option counts `0, 1, 2, 5, 7, 5, 9, 14, 16` across the nine Experiment 1 cases. -/
theorem card_exp1CaseOptions :
    (fun c : Fin 9 ↦ (exp1CaseOptions c).card) = ![0, 1, 2, 5, 7, 5, 9, 14, 16] := by
  ext c; fin_cases c <;> decide
/-- Model-free superhedging upper bound in Experiment 1 case `c : Fin 9` under `μ_ref`. -/
def exp1CaseBound (μ_ref : Measure (Fin 3 → ℝ)) (M : ℝ) (hM : 0 ≤ M) (c : Fin 9)
    (f : (Fin 3 → ℝ) →ᵇ ℝ) : ℝ :=
  superhedgingPrice (benchmarkMarginals μ_ref)
    (fun i : ↥(exp1CaseOptions c) ↦ exp1OptionPayoff M hM i.1)
    (fun i : ↥(exp1CaseOptions c) ↦ ∫ x, exp1OptionPayoff M hM i.1 x ∂μ_ref) f
/-- Case `0` of `exp1CaseBound` coincides with the marginal-only base bound. -/
theorem exp1CaseBound_zero_eq_base (μ_ref : Measure (Fin 3 → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1CaseBound μ_ref M hM 0 f = superhedgingPrice (benchmarkMarginals μ_ref)
      (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim f := by
  unfold exp1CaseBound
  exact superhedgingPrice_empty_finset_eq _ (exp1OptionPayoff M hM)
    (fun i ↦ ∫ x, exp1OptionPayoff M hM i x ∂μ_ref) f
private lemma ref_le_exp1CaseBound (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (c : Fin 9) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp1CaseBound μ_ref M hM c f := by
  unfold exp1CaseBound; exact reference_le_superhedgingPrice (by decide) _ _ _ f μ_ref
    (mem_consistentMeasures_benchmarkMarginals μ_ref _)
private lemma exp1CaseBound_le_of_subset (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (M : ℝ) (hM : 0 ≤ M) {c₁ c₂ : Fin 9}
    (hsub : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1CaseBound μ_ref M hM c₂ f ≤ exp1CaseBound μ_ref M hM c₁ f := by
  unfold exp1CaseBound
  exact superhedgingPrice_anti_of_subset (by decide) hsub (benchmarkMarginals μ_ref)
    (exp1OptionPayoff M hM) (fun i ↦ ∫ x, exp1OptionPayoff M hM i x ∂μ_ref)
    (noArbitrage_of_mem_consistentMeasures (mem_consistentMeasures_benchmarkMarginals μ_ref
      (fun i : ↥(exp1CaseOptions c₂) ↦ exp1OptionPayoff M hM i.1))) f
/-- Monotonicity chain `ref ≤ Case 4 ≤ Case 3 ≤ Case 2 ≤ Case 1 ≤ Base` in Experiment 1. -/
theorem exp1CaseBound_chain_one (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp1CaseBound μ_ref M hM 4 f ∧
    exp1CaseBound μ_ref M hM 4 f ≤ exp1CaseBound μ_ref M hM 3 f ∧
    exp1CaseBound μ_ref M hM 3 f ≤ exp1CaseBound μ_ref M hM 2 f ∧
    exp1CaseBound μ_ref M hM 2 f ≤ exp1CaseBound μ_ref M hM 1 f ∧
    exp1CaseBound μ_ref M hM 1 f ≤ exp1CaseBound μ_ref M hM 0 f :=
  ⟨ref_le_exp1CaseBound μ_ref M hM 4 f, exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f⟩
/-- Monotonicity chain `ref ≤ Case 8 ≤ Case 7 ≤ Case 6 ≤ Case 5 ≤ Base` in Experiment 1. -/
theorem exp1CaseBound_chain_two (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp1CaseBound μ_ref M hM 8 f ∧
    exp1CaseBound μ_ref M hM 8 f ≤ exp1CaseBound μ_ref M hM 7 f ∧
    exp1CaseBound μ_ref M hM 7 f ≤ exp1CaseBound μ_ref M hM 6 f ∧
    exp1CaseBound μ_ref M hM 6 f ≤ exp1CaseBound μ_ref M hM 5 f ∧
    exp1CaseBound μ_ref M hM 5 f ≤ exp1CaseBound μ_ref M hM 0 f :=
  ⟨ref_le_exp1CaseBound μ_ref M hM 8 f, exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f⟩
/-- Cross-chain refinement `Case 5 ≤ Case 1`, `Case 6 ≤ Case 2`, `Case 7 ≤ Case 3`, and
`Case 8 ≤ Case 4` showing the multi-strike hierarchy refines the initial Experiment 1 chain. -/
theorem exp1CaseBound_supersedes (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1CaseBound μ_ref M hM 5 f ≤ exp1CaseBound μ_ref M hM 1 f ∧
    exp1CaseBound μ_ref M hM 6 f ≤ exp1CaseBound μ_ref M hM 2 f ∧
    exp1CaseBound μ_ref M hM 7 f ≤ exp1CaseBound μ_ref M hM 3 f ∧
    exp1CaseBound μ_ref M hM 8 f ≤ exp1CaseBound μ_ref M hM 4 f :=
  ⟨exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f,
    exp1CaseBound_le_of_subset μ_ref M hM (by decide) f⟩

/-! ### Concrete Multi-Asset Market Witnesses and Non-Additivity Counterexamples -/

/-- Two-point marginal distribution `(1/2) δ_8 + (1/2) δ_{12}` on `ℝ` at the `S₀ = 10` scale. -/
def twoPointMarginal : Measure ℝ :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 8 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 12
/-- `twoPointMarginal` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTwoPointMarginal : IsProbabilityMeasure twoPointMarginal := by
  refine ⟨?_⟩; simp only [twoPointMarginal, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
/-- Closed-form integral of a bounded continuous function against `twoPointMarginal`. -/
theorem integral_twoPointMarginal (g : ℝ →ᵇ ℝ) :
    ∫ t, g t ∂twoPointMarginal = (1 / 2 : ℝ) * g 8 + (1 / 2 : ℝ) * g 12 := by
  let μ₁ : Measure ℝ := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (8 : ℝ)
  let μ₂ : Measure ℝ := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (12 : ℝ)
  have _ : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩; have _ : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  change ∫ t, g t ∂(μ₁ + μ₂) = _; rw [integral_add_measure (g.integrable _) (g.integrable _)]
  simp [μ₁, μ₂, integral_dirac, NNReal.smul_def]
/-- Integral of a bounded continuous function against a finite weighted sum of Dirac masses. -/
theorem integral_finsetSum_dirac {d n : ℕ} (c : Fin n → ℝ≥0) (pt : Fin n → Fin d → ℝ)
    (g : (Fin d → ℝ) →ᵇ ℝ) :
    ∫ x, g x ∂(∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k)) =
      ∑ k : Fin n, (c k : ℝ) * g (pt k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m₁ : Measure (Fin d → ℝ) := (c 0 : ℝ≥0∞) • Measure.dirac (pt 0)
    let m₂ : Measure (Fin d → ℝ) := ∑ k : Fin n, (c k.succ : ℝ≥0∞) • Measure.dirac (pt k.succ)
    have _ : IsFiniteMeasure m₁ := ⟨by simp [m₁]⟩
    have _ : IsFiniteMeasure m₂ := ⟨by simp [m₂, ENNReal.sum_lt_top]⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; change ∫ x, g x ∂(m₁ + m₂) = _
    rw [integral_add_measure (g.integrable _) (g.integrable _), show ∫ x, g x ∂m₂ =
      ∑ k : Fin n, (c k.succ : ℝ) * g (pt k.succ) from ih (fun k ↦ c k.succ) (fun k ↦ pt k.succ)]
    simp [m₁, integral_dirac, NNReal.smul_def]
private lemma map_eval_finsetSum_dirac {d n : ℕ} (c : Fin n → ℝ≥0) (pt : Fin n → Fin d → ℝ)
    (j : Fin d) :
    Measure.map (fun y : Fin d → ℝ ↦ y j) (∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k)) =
      ∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Measure.map (fun y : Fin d → ℝ ↦ y j) ((c 0 : ℝ≥0∞) • Measure.dirac (pt 0)) =
        (c 0 : ℝ≥0∞) • Measure.dirac (pt 0 j) := by
      rw [Measure.map_smul, Measure.map_dirac]; exact (measurable_pi_apply j).aemeasurable
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Measure.map_add _ _ (measurable_pi_apply j), hd,
      ih (fun k ↦ c k.succ) (fun k ↦ pt k.succ)]
/-- Criterion for a finite weighted sum of `{8, 12}^d` Dirac masses to belong to
`consistentMeasures (fun _ ↦ twoPointMarginal) φ p`. -/
theorem mem_consistentMeasures_twoPoint_dirac {d n : ℕ} {ι : Type*} (c : Fin n → ℝ≥0)
    (pt : Fin n → Fin d → ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (hc : ∑ k : Fin n, c k = 1) (hpt : ∀ k j, pt k j = 8 ∨ pt k j = 12)
    (hc8 : ∀ j, ∑ k : Fin n, (if pt k j = 8 then c k else 0) = 1 / 2)
    (hc12 : ∀ j, ∑ k : Fin n, (if pt k j = 12 then c k else 0) = 1 / 2)
    (hopt : ∀ i, ∑ k : Fin n, (c k : ℝ) * φ i (pt k) = p i) :
    (∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k)) ∈
      consistentMeasures (fun _ ↦ twoPointMarginal) φ p := by
  refine ⟨⟨?_⟩, fun j ↦ ?_, fun i ↦ (integral_finsetSum_dirac c pt (φ i)).trans (hopt i)⟩
  · simp only [Measure.coe_nnreal_smul, sum_apply, smul_apply, measure_univ, ENNReal.smul_one]
    exact_mod_cast hc
  · change Measure.map (fun y : Fin d → ℝ ↦ y j) _ = twoPointMarginal
    rw [map_eval_finsetSum_dirac]; ext s _
    have h812 : (8 : ℝ) ≠ 12 := by norm_num
    have h128 : (12 : ℝ) ≠ 8 := by norm_num
    have hsplit : ∀ k : Fin n, ((c k : ℝ≥0∞) • Measure.dirac (pt k j)) s =
        ((if pt k j = 8 then c k else 0 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 8 s +
          ((if pt k j = 12 then c k else 0 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 12 s := fun k ↦ by
      rcases hpt k j with h | h <;> simp only [h, h812, h128, smul_apply, smul_eq_mul, ↓reduceIte,
        ENNReal.coe_zero, zero_mul, add_zero, zero_add]
    simp only [sum_apply, hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, twoPointMarginal,
      add_apply, smul_apply, smul_eq_mul]
    rw [show (∑ k : Fin n, ((if pt k j = 8 then c k else 0 : ℝ≥0) : ℝ≥0∞)) =
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) by exact_mod_cast hc8 j,
      show (∑ k : Fin n, ((if pt k j = 12 then c k else 0 : ℝ≥0) : ℝ≥0∞)) =
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) by exact_mod_cast hc12 j]
/-- Primal-dual saddle-point certificate pinning `superhedgingPrice ν φ p f = c` from a matching
superhedging strategy `(ψ, b)` and consistent pricing measure `μ`. -/
theorem superhedgingPrice_eq_of_witness {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {φ : ι → (Fin d → ℝ) →ᵇ ℝ}
    {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ} {c : ℝ} {μ : Measure (Fin d → ℝ)}
    {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ} (hμ : μ ∈ consistentMeasures ν φ p)
    (hsb : (ψ, b) ∈ superhedgingStrategies φ f) (hcost : strategyCost ν p ψ b = c)
    (hint : ∫ x, f x ∂μ = c) : superhedgingPrice ν φ p f = c := by
  refine le_antisymm ?_ (hint ▸ reference_le_superhedgingPrice hd ν φ p f μ hμ)
  rw [superhedgingPrice_def, ← hcost]
  exact csInf_le (bddBelow_strategyCost_image hd (noArbitrage_of_mem_consistentMeasures hμ) f)
    ⟨(ψ, b), hsb, rfl⟩
/-- Packages a nonnegative continuous single-asset payoff on `ℝ` capped at `M ≥ 0` into BCF. -/
def capped1DBCF (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) (M : ℝ)
    (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun t ↦ min M (g t), continuous_const.min hg⟩ M fun s t ↦ by
    rw [Real.dist_eq]; change |min M (g s) - min M (g t)| ≤ M
    have := le_min hM (h0 s); have := min_le_left M (g s)
    have := le_min hM (h0 t); have := min_le_left M (g t)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
@[simp, grind =] theorem capped1DBCF_apply (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (M : ℝ) (hM : 0 ≤ M) (t : ℝ) : capped1DBCF g hg h0 M hM t = min M (g t) := by rfl
private def rampPayoffBCF : ℝ →ᵇ ℝ :=
  capped1DBCF (fun t ↦ max (t - 9) 0) (by fun_prop) (fun _ ↦ le_max_right _ 0) 10 (by norm_num)
private lemma monotone_rampPayoffBCF : Monotone rampPayoffBCF :=
  fun _ _ hab ↦ min_le_min_left 10 (max_le_max_right 0 (sub_le_sub_right hab 9))
private def threeAssetBasePsi : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.const ℝ 1 + (9 : ℝ) • capped1DBCF (fun t ↦ max (t - 12) 0)
    (by fun_prop) (fun _ ↦ le_max_right _ 0) 1 zero_le_one
private lemma monotone_threeAssetBasePsi : Monotone threeAssetBasePsi := fun _ _ hab ↦
  add_le_add_right (mul_le_mul_of_nonneg_left
    (min_le_min_left 1 (max_le_max_right 0 (sub_le_sub_right hab 12))) (by norm_num)) 1
/-- Marginal family `ν₃ : Fin 3 → Measure ℝ` for the 3-asset call-on-max market witness. -/
def threeAssetMarginal : Fin 3 → Measure ℝ := fun _ ↦ twoPointMarginal
/-- Traded 2-asset call-on-max options capped at `10` in the 3-asset market witness. -/
def threeAssetTradedPayoffs : Fin 3 → (Fin 3 → ℝ) →ᵇ ℝ
  | 0 => cappedCallOnMax {0, 1} ⟨0, by decide⟩ 9 10 (by norm_num)
  | 1 => cappedCallOnMax {1, 2} ⟨1, by decide⟩ 9 10 (by norm_num)
  | 2 => cappedCallOnMax {0, 2} ⟨0, by decide⟩ 9 10 (by norm_num)
/-- Traded option prices `p₃ i = 2` for the 3-asset call-on-max market witness. -/
def threeAssetTradedPrices : Fin 3 → ℝ := fun _ ↦ 2
/-- Target 3-asset call-on-max payoff `(x₀ ∨ x₁ ∨ x₂ - 9)⁺` capped at `10`. -/
def threeAssetTargetPayoff : (Fin 3 → ℝ) →ᵇ ℝ :=
  cappedCallOnMax Finset.univ ⟨0, by decide⟩ 9 10 (by norm_num)
private def threeAssetRefPts : Fin 5 → Fin 3 → ℝ
  | 0 => ![12, 12, 12] | 1 => ![12, 8, 8] | 2 => ![8, 12, 8] | 3 => ![8, 8, 12] | 4 => ![8, 8, 8]
private def threeAssetRefWeights : Fin 5 → ℝ≥0
  | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 1 / 6 | 3 => 1 / 6 | 4 => 1 / 6
/-- Explicit 3-asset consistent pricing measure matching `threeAssetMarginal` and prices `2`. -/
def threeAssetRefMeasure : Measure (Fin 3 → ℝ) :=
  ∑ k : Fin 5, (threeAssetRefWeights k : ℝ≥0∞) • Measure.dirac (threeAssetRefPts k)
private lemma eval_sup_pair (a b : Fin 3) (hab : a ≠ b)
    (hS : ({a, b} : Finset (Fin 3)).Nonempty) (x : Fin 3 → ℝ) :
    ({a, b} : Finset (Fin 3)).sup' hS x = max (x a) (x b) :=
  (Finset.sup'_congr hS (show ({a, b} : Finset (Fin 3)) = Finset.cons a {b} (by simp [hab]) by
    ext; simp) fun _ _ ↦ rfl).trans
    (by rw [Finset.sup'_cons (Finset.singleton_nonempty b), Finset.sup'_singleton])
private lemma threeAssetTradedPayoffs_eval (x : Fin 3 → ℝ) :
    threeAssetTradedPayoffs 0 x = min 10 (max (max (x 0) (x 1) - 9) 0) ∧
    threeAssetTradedPayoffs 1 x = min 10 (max (max (x 1) (x 2) - 9) 0) ∧
    threeAssetTradedPayoffs 2 x = min 10 (max (max (x 0) (x 2) - 9) 0) :=
  ⟨congrArg (fun u ↦ min 10 (max (u - 9) 0)) (eval_sup_pair 0 1 (by decide) _ x),
   congrArg (fun u ↦ min 10 (max (u - 9) 0)) (eval_sup_pair 1 2 (by decide) _ x),
   congrArg (fun u ↦ min 10 (max (u - 9) 0)) (eval_sup_pair 0 2 (by decide) _ x)⟩
private lemma threeAssetTargetPayoff_apply (x : Fin 3 → ℝ) :
    threeAssetTargetPayoff x = min 10 (max (max (x 0) (max (x 1) (x 2)) - 9) 0) := by
  have huniv : (Finset.univ : Finset (Fin 3)) =
      Finset.cons 0 (Finset.cons 1 ({2} : Finset (Fin 3)) (by decide)) (by decide) := by decide
  refine congrArg (fun u ↦ min 10 (max (u - 9) 0))
    ((Finset.sup'_congr _ huniv fun _ _ ↦ rfl).trans ?_)
  rw [Finset.sup'_cons (Finset.cons_nonempty (by decide)),
    Finset.sup'_cons (Finset.singleton_nonempty 2), Finset.sup'_singleton]

/-- `threeAssetRefMeasure` belongs to `consistentMeasures` for the 3-asset market witness. -/
theorem threeAssetRefMeasure_mem_consistentMeasures :
    threeAssetRefMeasure ∈
      consistentMeasures threeAssetMarginal threeAssetTradedPayoffs threeAssetTradedPrices := by
  have hz := fun x ↦ (threeAssetTradedPayoffs_eval x).1
  have ho := fun x ↦ (threeAssetTradedPayoffs_eval x).2.1
  have ht := fun x ↦ (threeAssetTradedPayoffs_eval x).2.2
  refine mem_consistentMeasures_twoPoint_dirac threeAssetRefWeights threeAssetRefPts
    threeAssetTradedPayoffs threeAssetTradedPrices
    (by norm_num [Fin.sum_univ_five, threeAssetRefWeights])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [threeAssetRefPts])
    (fun j ↦ by
      fin_cases j <;> norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights])
    (fun j ↦ by
      fin_cases j <;> norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights])
    fun i ↦ ?_
  fin_cases i <;> norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights, hz, ho, ht,
    threeAssetTradedPrices]

/-- Concrete 3-asset call-on-max market witness verifying joint consistency, absence of uniform
strong arbitrage, exact superhedging price `5 / 2`, and strict improvement over Base `3`. -/
theorem threeAssetCallOnMaxWitness :
    (∀ j, IsProbabilityMeasure (threeAssetMarginal j)) ∧
    (consistentMeasures threeAssetMarginal threeAssetTradedPayoffs
      threeAssetTradedPrices).Nonempty ∧
    ¬ ExistsUniformStrongArbitrage threeAssetMarginal threeAssetTradedPayoffs
      threeAssetTradedPrices ∧
    superhedgingPrice threeAssetMarginal threeAssetTradedPayoffs threeAssetTradedPrices
      threeAssetTargetPayoff = 5 / 2 ∧
    superhedgingPrice threeAssetMarginal (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim
      threeAssetTargetPayoff = 3 := by
  have hprob : ∀ j, IsProbabilityMeasure (threeAssetMarginal j) :=
    fun _ ↦ instIsProbabilityMeasureTwoPointMarginal
  refine ⟨hprob, ⟨threeAssetRefMeasure, threeAssetRefMeasure_mem_consistentMeasures⟩,
    noArbitrage_of_mem_consistentMeasures threeAssetRefMeasure_mem_consistentMeasures, ?_, ?_⟩
  · refine superhedgingPrice_eq_of_witness (by decide) threeAssetRefMeasure_mem_consistentMeasures
      (ψ := fun _ ↦ (-(1 / 3 : ℝ)) • rampPayoffBCF) (b := fun _ ↦ 2 / 3) (fun x ↦ ?_) ?_ ?_
    · obtain ⟨hz, ho, ht⟩ := threeAssetTradedPayoffs_eval x; rw [threeAssetTargetPayoff_apply]
      simp only [strategyPayoff_apply, Fin.sum_univ_three, smul_apply, smul_eq_mul, hz, ho, ht]
      change rampPayoffBCF (max (x 0) (max (x 1) (x 2))) ≤
        -(1 / 3) * rampPayoffBCF (x 0) + -(1 / 3) * rampPayoffBCF (x 1) +
          -(1 / 3) * rampPayoffBCF (x 2) + (2 / 3 * rampPayoffBCF (max (x 0) (x 1)) +
          2 / 3 * rampPayoffBCF (max (x 1) (x 2)) + 2 / 3 * rampPayoffBCF (max (x 0) (x 2)))
      simp_rw [monotone_rampPayoffBCF.map_max]
      set u := rampPayoffBCF (x 0); set v := rampPayoffBCF (x 1); set w := rampPayoffBCF (x 2)
      simp only [max_def]; split_ifs <;> linarith
    · simp only [strategyCost_def, Fin.sum_univ_three, threeAssetMarginal, threeAssetTradedPrices]
      rw [integral_twoPointMarginal]; simp [rampPayoffBCF]; norm_num
    · rw [threeAssetRefMeasure, integral_finsetSum_dirac]
      norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights,
        threeAssetTargetPayoff_apply]
  · let bPts : Fin 4 → Fin 3 → ℝ :=
      fun | 0 => ![12, 12, 12] | 1 => ![12, 8, 8] | 2 => ![8, 12, 8] | 3 => ![8, 8, 12]
    have hb_mem : (∑ k : Fin 4, ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (bPts k)) ∈
        consistentMeasures threeAssetMarginal (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim :=
      mem_consistentMeasures_twoPoint_dirac (fun _ ↦ 1 / 4) bPts _ Empty.elim
        (by norm_num [Fin.sum_univ_four]) (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [bPts])
        (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, bPts])
        (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, bPts]) fun i ↦ i.elim
    refine superhedgingPrice_eq_of_witness (by decide) hb_mem
      (ψ := fun _ ↦ threeAssetBasePsi) (b := 0) (fun x ↦ ?_) ?_ ?_
    · rw [threeAssetTargetPayoff_apply]
      simp only [strategyPayoff_apply, Fin.sum_univ_three, Fintype.sum_empty, add_zero]
      have hge : ∀ t : ℝ, 1 ≤ threeAssetBasePsi t := fun t ↦ by
        change 1 ≤ 1 + 9 * min 1 (max (t - 12) 0)
        linarith [le_min zero_le_one (le_max_right (t - 12) 0)]
      set m := max (x 0) (max (x 1) (x 2))
      have hbound : min 10 (max (m - 9) 0) ≤ threeAssetBasePsi m + 2 := by
        change min 10 (max (m - 9) 0) ≤ (1 + 9 * min 1 (max (m - 12) 0)) + 2
        simp only [min_def, max_def]; split_ifs <;> linarith
      have hsum : threeAssetBasePsi m + 2 ≤
          threeAssetBasePsi (x 0) + threeAssetBasePsi (x 1) + threeAssetBasePsi (x 2) := by
        rw [(monotone_threeAssetBasePsi.map_max).trans
          (congrArg _ monotone_threeAssetBasePsi.map_max)]
        have := hge (x 0); have := hge (x 1); have := hge (x 2)
        simp only [max_def]; split_ifs <;> linarith
      linarith
    · simp only [strategyCost_def, Fin.sum_univ_three, threeAssetMarginal, Fintype.sum_empty,
        add_zero]; rw [integral_twoPointMarginal]; simp [threeAssetBasePsi]; norm_num
    · rw [integral_finsetSum_dirac]
      norm_num [Fin.sum_univ_four, bPts, threeAssetTargetPayoff_apply]
/-- Counterexample showing `superhedgingPrice` is strictly subadditive: in the 3-asset Base
market, `Φ(f + -f) = 0 < 3 / 2 ≤ Φ(f) + Φ(-f)` for `f = threeAssetTargetPayoff`. -/
theorem superhedgingPrice_not_additive_witness :
    (∀ j, IsProbabilityMeasure (threeAssetMarginal j)) ∧
    ¬ ExistsUniformStrongArbitrage (ι := Empty) threeAssetMarginal Empty.elim Empty.elim ∧
    superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
      (threeAssetTargetPayoff + -threeAssetTargetPayoff) = 0 ∧
    3 / 2 ≤ superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        threeAssetTargetPayoff + superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim
        Empty.elim (-threeAssetTargetPayoff) ∧
    superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
      (threeAssetTargetPayoff + -threeAssetTargetPayoff) <
      superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        threeAssetTargetPayoff + superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim
        Empty.elim (-threeAssetTargetPayoff) := by
  have hprob : ∀ j, IsProbabilityMeasure (threeAssetMarginal j) :=
    fun _ ↦ instIsProbabilityMeasureTwoPointMarginal
  let cPts : Fin 2 → Fin 3 → ℝ := fun | 0 => ![8, 8, 8] | 1 => ![12, 12, 12]
  have hc_mem : (∑ k : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (cPts k)) ∈
      consistentMeasures threeAssetMarginal (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim :=
    mem_consistentMeasures_twoPoint_dirac (fun _ ↦ 1 / 2) cPts _ Empty.elim
      (by norm_num [Fin.sum_univ_two]) (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [cPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, cPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, cPts]) fun i ↦ i.elim
  have hNA := noArbitrage_of_mem_consistentMeasures hc_mem
  have h0 : superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
      (threeAssetTargetPayoff + -threeAssetTargetPayoff) = 0 := by
    rw [show threeAssetTargetPayoff + -threeAssetTargetPayoff =
      BoundedContinuousFunction.const (Fin 3 → ℝ) 0 by ext; simp,
      superhedgingPrice_const (by decide) hNA 0]
  have hint_neg : ∫ x, (-threeAssetTargetPayoff) x
      ∂(∑ k : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (cPts k)) = -(3 / 2 : ℝ) := by
    rw [integral_finsetSum_dirac]; norm_num [Fin.sum_univ_two, cPts, threeAssetTargetPayoff_apply]
  have hneg := hint_neg ▸ reference_le_superhedgingPrice (by decide) threeAssetMarginal Empty.elim
    Empty.elim (-threeAssetTargetPayoff) _ hc_mem
  have hf := threeAssetCallOnMaxWitness.2.2.2.2; exact ⟨hprob, hNA, h0, by linarith, by linarith⟩
/-- Counterexample showing `superhedgingStrategies` is not additive: `(0, 0)` belongs to
`Θ(f + -f) \ (Θ(f) + Θ(-f))` for `f = threeAssetTargetPayoff`. -/
theorem superhedgingStrategies_not_additive_witness :
    ((0 : Fin 3 → (ℝ →ᵇ ℝ)), (0 : Empty → ℝ)) ∈
      superhedgingStrategies (ι := Empty) Empty.elim
        (threeAssetTargetPayoff + -threeAssetTargetPayoff) \
      (superhedgingStrategies (ι := Empty) Empty.elim threeAssetTargetPayoff +
        superhedgingStrategies (ι := Empty) Empty.elim (-threeAssetTargetPayoff)) ∧
    superhedgingStrategies (ι := Empty) Empty.elim
        (threeAssetTargetPayoff + -threeAssetTargetPayoff) ≠
      superhedgingStrategies (ι := Empty) Empty.elim threeAssetTargetPayoff +
        superhedgingStrategies (ι := Empty) Empty.elim (-threeAssetTargetPayoff) := by
  obtain ⟨hprob, hNA, _, h32, _⟩ := superhedgingPrice_not_additive_witness
  have hmem : ((0 : Fin 3 → (ℝ →ᵇ ℝ)), (0 : Empty → ℝ)) ∈
      superhedgingStrategies (ι := Empty) Empty.elim
        (threeAssetTargetPayoff + -threeAssetTargetPayoff) := fun x ↦ by simp
  have hnot : ((0 : Fin 3 → (ℝ →ᵇ ℝ)), (0 : Empty → ℝ)) ∉
      superhedgingStrategies (ι := Empty) Empty.elim threeAssetTargetPayoff +
        superhedgingStrategies (ι := Empty) Empty.elim (-threeAssetTargetPayoff) := by
    rintro ⟨⟨ψ₁, b₁⟩, h₁, ⟨ψ₂, b₂⟩, h₂, hsum⟩
    have hc1 : superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        threeAssetTargetPayoff ≤ strategyCost threeAssetMarginal Empty.elim ψ₁ b₁ := by
      rw [superhedgingPrice_def]
      exact csInf_le (bddBelow_strategyCost_image (by decide) hNA _) ⟨(ψ₁, b₁), h₁, rfl⟩
    have hc2 : superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        (-threeAssetTargetPayoff) ≤ strategyCost threeAssetMarginal Empty.elim ψ₂ b₂ := by
      rw [superhedgingPrice_def]
      exact csInf_le (bddBelow_strategyCost_image (by decide) hNA _) ⟨(ψ₂, b₂), h₂, rfl⟩
    have h1 : ψ₁ + ψ₂ = 0 := congrArg Prod.fst hsum; have h2 : b₁ + b₂ = 0 := congrArg Prod.snd hsum
    have hcost0 : strategyCost threeAssetMarginal Empty.elim (ψ₁ + ψ₂) (b₁ + b₂) = 0 := by
      rw [h1, h2]; simp [strategyCost_def]
    rw [strategyCost_add] at hcost0; linarith
  exact ⟨⟨hmem, hnot⟩, fun heq ↦ hnot (heq ▸ hmem)⟩
/-- Marginal family `ν₂ : Fin 2 → Measure ℝ` for the 2-asset multi-asset option witness. -/
def twoAssetMarginal : Fin 2 → Measure ℝ := fun _ ↦ twoPointMarginal
/-- Traded 2-asset call-on-max option `(x₀ ∨ x₁ - 9)⁺` (capped at `10`) with price `2`. -/
def twoAssetTradedPayoff : Unit → (Fin 2 → ℝ) →ᵇ ℝ :=
  fun _ ↦ cappedCallOnMax Finset.univ ⟨0, by decide⟩ 9 10 (by norm_num)
/-- Traded price `2` for the 2-asset call-on-max option. -/
def twoAssetTradedPrice : Unit → ℝ := fun _ ↦ 2
/-- Target 2-asset call-on-min option `(x₀ ∧ x₁ - 9)⁺` (capped at `10`). -/
def twoAssetTargetPayoff : (Fin 2 → ℝ) →ᵇ ℝ :=
  cappedCallOnMin Finset.univ ⟨0, by decide⟩ 9 10 (by norm_num)
/-- Concrete 2-asset market witness verifying joint consistency, absence of uniform strong
arbitrage, and exact superhedging price `1` for call-on-min given call-on-max price `2`. -/
theorem twoAssetCallOnMaxWitness :
    (∀ j, IsProbabilityMeasure (twoAssetMarginal j)) ∧
    (consistentMeasures twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice).Nonempty ∧
    ¬ ExistsUniformStrongArbitrage twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice ∧
    superhedgingPrice twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice
      twoAssetTargetPayoff = 1 := by
  have hprob : ∀ j, IsProbabilityMeasure (twoAssetMarginal j) :=
    fun _ ↦ instIsProbabilityMeasureTwoPointMarginal
  have huniv : (Finset.univ : Finset (Fin 2)) =
      Finset.cons 0 ({1} : Finset (Fin 2)) (by decide) := by decide
  have htr : ∀ u x, twoAssetTradedPayoff u x = min 10 (max (max (x 0) (x 1) - 9) 0) := fun _ x ↦
    congrArg (fun z ↦ min 10 (max (z - 9) 0)) ((Finset.sup'_congr _ huniv fun _ _ ↦ rfl).trans
      (by rw [Finset.sup'_cons (Finset.singleton_nonempty 1), Finset.sup'_singleton]))
  have htg : ∀ x, twoAssetTargetPayoff x = min 10 (max (min (x 0) (x 1) - 9) 0) := fun x ↦
    congrArg (fun z ↦ min 10 (max (z - 9) 0)) ((Finset.inf'_congr _ huniv fun _ _ ↦ rfl).trans
      (by rw [Finset.inf'_cons (Finset.singleton_nonempty 1), Finset.inf'_singleton]))
  let rPts : Fin 4 → Fin 2 → ℝ :=
    fun | 0 => ![12, 12] | 1 => ![12, 8] | 2 => ![8, 12] | 3 => ![8, 8]
  let rW : Fin 4 → ℝ≥0 := fun | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 1 / 6 | 3 => 1 / 3
  have hμ : (∑ k : Fin 4, (rW k : ℝ≥0∞) • Measure.dirac (rPts k)) ∈
      consistentMeasures twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice :=
    mem_consistentMeasures_twoPoint_dirac rW rPts twoAssetTradedPayoff twoAssetTradedPrice
      (by norm_num [Fin.sum_univ_four, rW])
      (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [rPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, rPts, rW])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, rPts, rW])
      fun _ ↦ by norm_num [Fin.sum_univ_four, rPts, rW, htr, twoAssetTradedPrice]
  refine ⟨hprob, ⟨_, hμ⟩, noArbitrage_of_mem_consistentMeasures hμ, ?_⟩
  refine superhedgingPrice_eq_of_witness (by decide) hμ
    (ψ := fun _ ↦ rampPayoffBCF) (b := fun _ ↦ -1) (fun x ↦ ?_) ?_ ?_
  · rw [htg]; simp only [strategyPayoff_apply, Fin.sum_univ_two, Finset.univ_unique,
      Finset.sum_singleton, htr]
    change rampPayoffBCF (min (x 0) (x 1)) ≤
      rampPayoffBCF (x 0) + rampPayoffBCF (x 1) + -1 * rampPayoffBCF (max (x 0) (x 1))
    simp_rw [monotone_rampPayoffBCF.map_min, monotone_rampPayoffBCF.map_max]
    set u := rampPayoffBCF (x 0); set v := rampPayoffBCF (x 1)
    simp only [min_def, max_def]; split_ifs <;> linarith
  · simp only [strategyCost_def, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
      twoAssetMarginal, twoAssetTradedPrice]
    rw [integral_twoPointMarginal]; simp [rampPayoffBCF]; norm_num
  · rw [integral_finsetSum_dirac]; norm_num [Fin.sum_univ_four, rPts, rW, htg]

end Papers.arxiv_2404_02343

end
