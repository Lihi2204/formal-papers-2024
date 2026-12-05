module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heyang Gong, Chaochao Lu, Yu Zhang,
   "Distribution-consistency Structural Causal Models", arXiv:2401.15911 (v1),
   https://arxiv.org/abs/2401.15911. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Statistics.Causal.RecursiveSCM

/-!
# Core Definitions for Distribution-Consistency Structural Causal Models

This module provides the shared carrier definitions, model constructions, and foundational
equational interfaces for the formalization of Heyang Gong, Chaochao Lu, and Yu Zhang,
*Distribution-consistency Structural Causal Models* (`arXiv:2401.15911v1`), formalized under
standard Lean axioms inside `Papers.«arxiv-2401.15911»`:

1. **Discrete probability, expectation, conditional probability, and conditional expectation**:
   finite-sample-space operators `discreteProb`, `discreteExp`, `discreteCondProb`, and
   `discreteCondExp`.
2. **Outcome consistency, distribution-consistency, and personalized incentives**:
   pointwise outcome consistency `IsOutcomeConsistent`, distribution-consistency
   `IsDistConsistent`, the five-vertex personalized-incentive causal graph `incentiveDigraph` on
   `IncentiveVar`, the recursive structural causal model `incentiveSCM`, the multi-arm conditional
   average treatment effect `incentiveCATE`, and `IsBudgetFeasiblePolicy`.
3. **Distribution-consistency structural causal models (`DiscoSCM`)**:
   general `DiscoSCM` models separating unit selection `U` from exogenous noise `E`, the uniform
   unit distribution `uniformUnitDist`, canonical well-founded solutions `DiscoSCM.sol`, surgical
   interventions `DiscoSCM.intervene`, counterfactual outcomes `DiscoSCM.counterfactualOutcome`,
   empty-intervention outcomes `DiscoSCM.emptyInterventionOutcome`, the canonical embedding
   `DiscoSCM.toSCM` into `ProbabilityTheory.RecursiveSCM`, two-variable models (`TwoVar`,
   `DiscoSCM.ofTwoVar`, `TwoVarDiscoSCM`, `linearDiscoSCM`), the three-variable surrogate-paradox
   chain (`SurrogateVar`, `surrogateParadoxDiscoSCM`), and the three-variable
   feature-treatment-outcome model (`FeatureTrtOutVar`, `DiscoSCM.ofFeatureTrtOut`).
4. **Individual-level and population-level valuations and joint noise models**:
   individual-level Pearl Causal Hierarchy valuations (`discoLayer1Valuation`,
   `discoLayer2Valuation`, `discoLayer3Valuation`), population-level marginal valuations
   (`discoPopLayer1Valuation`, `discoPopLayer2Valuation`, `discoPopLayer3Valuation`), the joint
   factual-counterfactual distribution `discoJointPMF`, counterfactual-factual noise independence
   `IsIndepCounterfactualNoise`, the product noise distribution `discoProdPMF`, and conditional
   independence of features from treatment and outcome given `U` (`IsFeatureCondIndepGivenUnit`).

## Source correspondence

- `main.tex` (`\label{assump:consist}`, `\label{eg:incentive}`,
  `\label{fig:incentive}`, `\label{assump:distri-consist}`, lines 170–410):
  `discreteProb`, `discreteExp`, `discreteCondProb`, `discreteCondExp`, `IsOutcomeConsistent`,
  `IsDistConsistent`, `IncentiveVar`, `incentiveDigraph`, `incentiveSCM`, `incentiveCATE`,
  `IsBudgetFeasiblePolicy`.
- `main.tex` (`\label{def:discoscm}`, `\label{eq:unit_po}`,
  `\label{eq:assump:distri-consist_new}`, `\label{def:pc}`, lines 460–588):
  `DiscoSCM`, `uniformUnitDist`, `DiscoSCM.sol`, `DiscoSCM.intervene`,
  `DiscoSCM.counterfactualOutcome`, `DiscoSCM.emptyInterventionOutcome`, `DiscoSCM.toSCM`,
  `TwoVar`, `DiscoSCM.ofTwoVar`, `TwoVarDiscoSCM`, `linearDiscoSCM`, `SurrogateVar`,
  `surrogateParadoxDiscoSCM`.
- `main.tex` (`\label{def:semantics_new}`, `\label{asmp:indep}`,
  `\label{thm:iden_y_t_x}`, lines 611–1127):
  `FeatureTrtOutVar`, `DiscoSCM.ofFeatureTrtOut`, `discoLayer1Valuation`, `discoLayer2Valuation`,
  `discoLayer3Valuation`, `discoPopLayer1Valuation`, `discoPopLayer2Valuation`,
  `discoPopLayer3Valuation`, `discoJointPMF`, `IsIndepCounterfactualNoise`, `discoProdPMF`,
  `IsFeatureCondIndepGivenUnit`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-! ### Discrete Probability, Conditional Probability, and Conditional Expectation -/

/-- Total probability weight $\sum_{\omega : A(\omega)} P(\omega)$ of an event $A$ on a finite
sample space $\Omega$. -/
noncomputable def discreteProb {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ ω ∈ @Finset.filter Ω A (Classical.decPred A) Finset.univ, P ω

/-- Definitional unfolding of `discreteProb`. -/
theorem discreteProb_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] :
    discreteProb P A = ∑ ω ∈ Finset.univ.filter A, P ω := by
  unfold discreteProb
  congr 1
  ext ω
  simp

/-- Discrete expectation $\mathbb{E}_P[f] := \sum_{\omega \in \Omega} P(\omega) f(\omega)$ on a
finite sample space $\Omega$. -/
def discreteExp {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P ω * f ω

/-- Definitional unfolding of `discreteExp`. -/
theorem discreteExp_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ) :
    discreteExp P f = ∑ ω : Ω, P ω * f ω := by rfl

/-- Discrete conditional probability
$P(A \mid B) := (\sum_{\omega : A(\omega) \wedge B(\omega)} P(\omega)) /
(\sum_{\omega : B(\omega)} P(\omega))$ on a finite sample space $\Omega$. -/
noncomputable def discreteCondProb {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (A B : Ω → Prop) : ℝ :=
  discreteProb P (fun ω ↦ A ω ∧ B ω) / discreteProb P B

/-- Definitional unfolding of `discreteCondProb`. -/
theorem discreteCondProb_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B] :
    discreteCondProb P A B =
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ A ω ∧ B ω), P ω) /
        (∑ ω ∈ Finset.univ.filter B, P ω) := by
  unfold discreteCondProb
  rw [discreteProb_def, discreteProb_def]

/-- Ratio representation of `discreteCondProb` in terms of `discreteProb`. -/
theorem discreteCondProb_eq_div_discreteProb {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (A B : Ω → Prop) :
    discreteCondProb P A B = discreteProb P (fun ω ↦ A ω ∧ B ω) / discreteProb P B := by rfl

/-- Discrete conditional expectation
$\mathbb{E}_P[f \mid B] := (\sum_{\omega : B(\omega)} P(\omega) f(\omega)) /
(\sum_{\omega : B(\omega)} P(\omega))$ on a finite sample space $\Omega$. -/
noncomputable def discreteCondExp {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ)
    (B : Ω → Prop) : ℝ :=
  (∑ ω ∈ @Finset.filter Ω B (Classical.decPred B) Finset.univ, P ω * f ω) / discreteProb P B

/-- Definitional unfolding of `discreteCondExp`. -/
theorem discreteCondExp_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (f : Ω → ℝ)
    (B : Ω → Prop) [DecidablePred B] :
    discreteCondExp P f B =
      (∑ ω ∈ Finset.univ.filter B, P ω * f ω) / (∑ ω ∈ Finset.univ.filter B, P ω) := by
  unfold discreteCondExp
  rw [discreteProb_def]
  congr 2
  ext ω
  simp

/-- Congruence of `discreteProb` under pointwise equivalence of events. -/
theorem discreteProb_congr {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) {A A' : Ω → Prop}
    (hA : ∀ ω, A ω ↔ A' ω) :
    discreteProb P A = discreteProb P A' := by
  classical
  rw [discreteProb_def, discreteProb_def]
  congr 1
  ext ω
  simp [hA ω]

/-- Congruence of `discreteCondProb` under pointwise equivalence of numerator and conditioning
events. -/
theorem discreteCondProb_congr {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    {A A' B B' : Ω → Prop} (hA : ∀ ω, A ω ↔ A' ω) (hB : ∀ ω, B ω ↔ B' ω) :
    discreteCondProb P A B = discreteCondProb P A' B' := by
  rw [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb,
    discreteProb_congr P (fun ω ↦ and_congr (hA ω) (hB ω)), discreteProb_congr P hB]

/-- Law of total probability over the fibers of a map `U_var : Ω → U`. -/
theorem discreteProb_eq_sum_fiber {Ω U : Type*} [Fintype Ω] [Fintype U]
    (P : Ω → ℝ) (U_var : Ω → U) (C : Ω → Prop) :
    discreteProb P C = ∑ u : U, discreteProb P (fun ω ↦ C ω ∧ U_var ω = u) := by
  classical
  simp only [discreteProb_def, Finset.sum_filter]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (U_var ω)]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

/-- Factorization of a product-weighted sum over a rectangular event `p₁ p.1 ∧ p₂ p.2`. -/
theorem prod2_filter_all {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (P₁ : E₁ → ℝ) (P₂ : E₂ → ℝ) (p₁ : E₁ → Prop) [DecidablePred p₁]
    (p₂ : E₂ → Prop) [DecidablePred p₂] :
    ∑ p ∈ (Finset.univ : Finset (E₁ × E₂)).filter (fun p ↦ p₁ p.1 ∧ p₂ p.2), P₁ p.1 * P₂ p.2 =
      (∑ e₁ ∈ Finset.univ.filter p₁, P₁ e₁) * ∑ e₂ ∈ Finset.univ.filter p₂, P₂ e₂ := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  by_cases h₁ : p₁ e₁ <;> by_cases h₂ : p₂ e₂ <;> simp [h₁, h₂]

/-- Marginalization over the second coordinate of a product weight when `∑ e₂, P₂ e₂ = 1`. -/
theorem prod2_filter_fst {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {P₁ : E₁ → ℝ} {P₂ : E₂ → ℝ} (h₂ : ∑ e₂ : E₂, P₂ e₂ = 1)
    (p₁ : E₁ → Prop) [DecidablePred p₁] :
    ∑ p ∈ (Finset.univ : Finset (E₁ × E₂)).filter (fun p ↦ p₁ p.1), P₁ p.1 * P₂ p.2 =
      ∑ e₁ ∈ Finset.univ.filter p₁, P₁ e₁ := by
  have heq : (Finset.univ : Finset (E₁ × E₂)).filter (fun p ↦ p₁ p.1) =
      Finset.univ.filter (fun p ↦ p₁ p.1 ∧ True) := by ext p; simp
  rw [heq, prod2_filter_all P₁ P₂ p₁ (fun _ ↦ True), Finset.filter_true, h₂, mul_one]

/-- Marginalization over the first coordinate of a product weight when `∑ e₁, P₁ e₁ = 1`. -/
theorem prod2_filter_snd {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {P₁ : E₁ → ℝ} {P₂ : E₂ → ℝ} (h₁ : ∑ e₁ : E₁, P₁ e₁ = 1)
    (p₂ : E₂ → Prop) [DecidablePred p₂] :
    ∑ p ∈ (Finset.univ : Finset (E₁ × E₂)).filter (fun p ↦ p₂ p.2), P₁ p.1 * P₂ p.2 =
      ∑ e₂ ∈ Finset.univ.filter p₂, P₂ e₂ := by
  have heq : (Finset.univ : Finset (E₁ × E₂)).filter (fun p ↦ p₂ p.2) =
      Finset.univ.filter (fun p ↦ True ∧ p₂ p.2) := by ext p; simp
  rw [heq, prod2_filter_all P₁ P₂ (fun _ ↦ True) p₂, Finset.filter_true, h₁, one_mul]

/-- Total mass `1` for the product of two unit-sum weights on `E₁ × E₂`. -/
theorem sum_prod2_pmf {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {P₁ : E₁ → ℝ} {P₂ : E₂ → ℝ} (h₁ : ∑ e₁ : E₁, P₁ e₁ = 1) (h₂ : ∑ e₂ : E₂, P₂ e₂ = 1) :
    ∑ p : E₁ × E₂, P₁ p.1 * P₂ p.2 = 1 := by
  rw [← Finset.filter_true (s := (Finset.univ : Finset (E₁ × E₂))),
    prod2_filter_fst h₂ (fun _ ↦ True), Finset.filter_true, h₁]

/-- The product of two finite probability distributions satisfies `IsProbDist`. -/
theorem isProbDist_prod2 {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {P₁ : E₁ → ℝ} {P₂ : E₂ → ℝ} (h₁ : IsProbDist P₁) (h₂ : IsProbDist P₂) :
    IsProbDist (fun p : E₁ × E₂ ↦ P₁ p.1 * P₂ p.2) :=
  isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (h₁.nonneg p.1) (h₂.nonneg p.2),
    sum_prod2_pmf h₁.sum_eq_one h₂.sum_eq_one⟩

/-- Product of two finite sums expanded as a nested sum over `Finset.univ`. -/
theorem sum_univ_mul_sum_univ {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, f a) * (∑ b : β, g b) = ∑ a : α, ∑ b : β, f a * g b := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum Finset.univ g (f a)

/-- Triple product of finite sums expanded as a nested sum over `Finset.univ`. -/
theorem sum_univ_mul_sum_univ3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) :
    (∑ a : α, f a) * ((∑ b : β, g b) * (∑ c : γ, h c)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, f a * (g b * h c) := by
  rw [sum_univ_mul_sum_univ, sum_univ_mul_sum_univ]
  exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum Finset.univ (fun c ↦ g b * h c) (f a)

/-! ### Consistency, Distribution-Consistency, and Personalized Incentives -/

/-- Pointwise outcome consistency rule for potential outcomes: observing $T(\omega) = t$ implies
$Y(t)(\omega) = Y(\omega)$. -/
def IsOutcomeConsistent {Ω τ α : Type*} (T : Ω → τ) (Y_po : τ → Ω → α) (Y : Ω → α) : Prop :=
  ∀ ω t, T ω = t → Y_po t ω = Y ω

/-- Definitional unfolding of `IsOutcomeConsistent`. -/
theorem isOutcomeConsistent_def {Ω τ α : Type*} (T : Ω → τ) (Y_po : τ → Ω → α) (Y : Ω → α) :
    IsOutcomeConsistent T Y_po Y = (∀ ω t, T ω = t → Y_po t ω = Y ω) := by rfl

/-- Pointwise characterization of `IsOutcomeConsistent`. -/
@[simp, grind =]
theorem isOutcomeConsistent_iff {Ω τ α : Type*} {T : Ω → τ} {Y_po : τ → Ω → α} {Y : Ω → α} :
    IsOutcomeConsistent T Y_po Y ↔ ∀ ω t, T ω = t → Y_po t ω = Y ω := by rfl

/-- Distribution-consistency condition: conditioned on $\{X = x \wedge U = u\}$, counterfactual
outcome $Y(x)$ has the same conditional probability mass at $y$ as observed outcome $Y$. -/
def IsDistConsistent {Ω U τ α : Type*} [Fintype Ω] (P : Ω → ℝ) (U_var : Ω → U)
    (X_var : Ω → τ) (Y_var : Ω → α) (Y_cf : τ → Ω → α) : Prop :=
  ∀ u x y,
    discreteCondProb P (fun ω ↦ Y_cf x ω = y) (fun ω ↦ X_var ω = x ∧ U_var ω = u) =
      discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = x ∧ U_var ω = u)

/-- Definitional unfolding of `IsDistConsistent`. -/
theorem isDistConsistent_def {Ω U τ α : Type*} [Fintype Ω] (P : Ω → ℝ) (U_var : Ω → U)
    (X_var : Ω → τ) (Y_var : Ω → α) (Y_cf : τ → Ω → α) :
    IsDistConsistent P U_var X_var Y_var Y_cf =
      (∀ u x y,
        discreteCondProb P (fun ω ↦ Y_cf x ω = y) (fun ω ↦ X_var ω = x ∧ U_var ω = u) =
          discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = x ∧ U_var ω = u)) := by rfl

/-- Characterization of `IsDistConsistent` via conditional outcome probabilities given
$X = x$ and $U = u$. -/
@[simp, grind =]
theorem isDistConsistent_iff {Ω U τ α : Type*} [Fintype Ω] {P : Ω → ℝ} {U_var : Ω → U}
    {X_var : Ω → τ} {Y_var : Ω → α} {Y_cf : τ → Ω → α} :
    IsDistConsistent P U_var X_var Y_var Y_cf ↔
      ∀ u x y,
        discreteCondProb P (fun ω ↦ Y_cf x ω = y) (fun ω ↦ X_var ω = x ∧ U_var ω = u) =
          discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = x ∧ U_var ω = u) := by rfl

/-- Endogenous variable index type for the personalized-incentive causal model: experiment group
`S`, user representation `U`, pre-treatment user features `X`, incentive treatment `T`, and user
response outcome `Y`. -/
inductive IncentiveVar : Type
  | /-- Experiment group assignment $S$. -/ S
  | /-- User representation $U$ capturing individual-specific information. -/ U
  | /-- Pre-treatment user features $\mathbf{X}$. -/ X
  | /-- Incentive treatment assignment $T$. -/ T
  | /-- User response outcome $Y$. -/ Y
  deriving DecidableEq

/-- Explicit `Fintype` enumeration of `IncentiveVar`. -/
instance instFintypeIncentiveVar : Fintype IncentiveVar where
  elems := {.S, .U, .X, .T, .Y}
  complete v := by cases v <;> simp

/-- Topological ordering index on `IncentiveVar` satisfying `S < U < X < T < Y`. -/
def IncentiveVar.rank : IncentiveVar → ℕ
  | .S => 0
  | .U => 1
  | .X => 2
  | .T => 3
  | .Y => 4

/-- Definitional unfolding of `IncentiveVar.rank`. -/
theorem IncentiveVar.rank_def :
    IncentiveVar.rank = fun | .S => 0 | .U => 1 | .X => 2 | .T => 3 | .Y => 4 := by rfl

/-- Causal diagram on `IncentiveVar` with directed edges $S \to T$, $U \to T$, $U \to X$,
$U \to Y$, $X \to T$, and $T \to Y$. -/
def incentiveDigraph : Digraph IncentiveVar where
  Adj u v :=
    (u = .S ∧ v = .T) ∨ (u = .U ∧ v = .T) ∨ (u = .U ∧ v = .X) ∨
    (u = .U ∧ v = .Y) ∨ (u = .X ∧ v = .T) ∨ (u = .T ∧ v = .Y)

/-- Definitional unfolding of `incentiveDigraph`. -/
theorem incentiveDigraph_def :
    incentiveDigraph =
      ⟨fun u v ↦
        (u = .S ∧ v = .T) ∨ (u = .U ∧ v = .T) ∨ (u = .U ∧ v = .X) ∨
        (u = .U ∧ v = .Y) ∨ (u = .X ∧ v = .T) ∨ (u = .T ∧ v = .Y)⟩ := by rfl

/-- Adjacency predicate of `incentiveDigraph`. -/
@[simp, grind =]
theorem incentiveDigraph_adj (u v : IncentiveVar) :
    incentiveDigraph.Adj u v ↔
      (u = .S ∧ v = .T) ∨ (u = .U ∧ v = .T) ∨ (u = .U ∧ v = .X) ∨
      (u = .U ∧ v = .Y) ∨ (u = .X ∧ v = .T) ∨ (u = .T ∧ v = .Y) := by rfl

/-- Every directed edge in `incentiveDigraph` strictly increases `IncentiveVar.rank`. -/
theorem IncentiveVar.rank_lt_of_adj {u v : IncentiveVar} (h : incentiveDigraph.Adj u v) :
    u.rank < v.rank := by
  rw [incentiveDigraph_adj] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- Well-foundedness of the edge relation of `incentiveDigraph`. -/
theorem wellFounded_incentiveDigraph : WellFounded incentiveDigraph.Adj := by
  exact Subrelation.wf (fun {_ _} h ↦ IncentiveVar.rank_lt_of_adj h)
    (InvImage.wf IncentiveVar.rank wellFounded_lt)

/-- Concrete `RecursiveSCM` over `IncentiveVar` with causal diagram `incentiveDigraph`,
parameterized by value domains `Val : IncentiveVar → Type*` and mechanisms for `S`, `U`, `X`, `T`,
and `Y`. -/
def incentiveSCM {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) : RecursiveSCM IncentiveVar Val Ω_ex where
  parents v := {u | incentiveDigraph.Adj u v}
  hwf := wellFounded_incentiveDigraph
  mech v pa ω :=
    match v with
    | .S => fS ω
    | .U => fU ω
    | .X => fX (pa .U (by simp)) ω
    | .T => fT (pa .S (by simp)) (pa .U (by simp)) (pa .X (by simp)) ω
    | .Y => fY (pa .U (by simp)) (pa .T (by simp)) ω

/-- Definitional unfolding of `incentiveSCM`. -/
theorem incentiveSCM_def {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) :
    incentiveSCM fS fU fX fT fY =
      { parents := fun v ↦ {u | incentiveDigraph.Adj u v}
        hwf := wellFounded_incentiveDigraph
        mech := fun v pa ω ↦
          match v with
          | .S => fS ω
          | .U => fU ω
          | .X => fX (pa .U (by simp)) ω
          | .T => fT (pa .S (by simp)) (pa .U (by simp)) (pa .X (by simp)) ω
          | .Y => fY (pa .U (by simp)) (pa .T (by simp)) ω } := by rfl

/-- Parent set of variable `v` in `incentiveSCM`. -/
@[simp]
theorem incentiveSCM_parents {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) (v : IncentiveVar) :
    (incentiveSCM fS fU fX fT fY).parents v = {u | incentiveDigraph.Adj u v} := by rfl

/-- The induced causal diagram of `incentiveSCM` is `incentiveDigraph`. -/
@[simp]
theorem causalDiagram_incentiveSCM {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) :
    (incentiveSCM fS fU fX fT fY).causalDiagram = incentiveDigraph := by
  rw [RecursiveSCM.causalDiagram_def, incentiveDigraph_def]
  rfl

/-- Multi-arm conditional average treatment effect
$\tau_j(\mathbf{x}_u) := \mathbb{E}_P[Y(j) - Y(0) \mid \mathbf{X} = \mathbf{x}_u]$. -/
noncomputable def incentiveCATE {Ω χ : Type*} [Fintype Ω] {K : ℕ}
    (P : Ω → ℝ) (X_feat : Ω → χ) (Y_po : Fin (K + 1) → Ω → ℝ)
    (j : Fin (K + 1)) (x_u : χ) : ℝ :=
  discreteCondExp P (fun ω ↦ Y_po j ω - Y_po 0 ω) (fun ω ↦ X_feat ω = x_u)

/-- Definitional unfolding of `incentiveCATE`. -/
theorem incentiveCATE_def {Ω χ : Type*} [Fintype Ω] {K : ℕ}
    (P : Ω → ℝ) (X_feat : Ω → χ) (Y_po : Fin (K + 1) → Ω → ℝ)
    (j : Fin (K + 1)) (x_u : χ) :
    incentiveCATE P X_feat Y_po j x_u =
      discreteCondExp P (fun ω ↦ Y_po j ω - Y_po 0 ω) (fun ω ↦ X_feat ω = x_u) := by rfl

/-- Budget-feasibility predicate $\sum_{u \in U} c_{u, \pi(\mathbf{x}_u)} \le B$ for a
feature-based incentive assignment policy $\pi : \chi \to \tau$. -/
def IsBudgetFeasiblePolicy {U χ τ : Type*} [Fintype U]
    (X_feat : U → χ) (cost : U → τ → ℝ) (B : ℝ) (π : χ → τ) : Prop :=
  ∑ u : U, cost u (π (X_feat u)) ≤ B

/-- Definitional unfolding of `IsBudgetFeasiblePolicy`. -/
theorem isBudgetFeasiblePolicy_def {U χ τ : Type*} [Fintype U]
    (X_feat : U → χ) (cost : U → τ → ℝ) (B : ℝ) (π : χ → τ) :
    IsBudgetFeasiblePolicy X_feat cost B π = (∑ u : U, cost u (π (X_feat u)) ≤ B) := by rfl

/-- Characterization of `IsBudgetFeasiblePolicy` by total assignment cost at most `B`. -/
@[simp, grind =]
theorem isBudgetFeasiblePolicy_iff {U χ τ : Type*} [Fintype U]
    {X_feat : U → χ} {cost : U → τ → ℝ} {B : ℝ} {π : χ → τ} :
    IsBudgetFeasiblePolicy X_feat cost B π ↔ ∑ u : U, cost u (π (X_feat u)) ≤ B := by rfl

/-! ### Distribution-Consistency Structural Causal Models (`DiscoSCM`) -/

/-- A Distribution-consistency Structural Causal Model (`DiscoSCM`) over endogenous variable index
type `ι`, value domains `Val : ι → Type*`, unit selection space `U`, and noise space `E`.
Each variable `i : ι` depends on direct parents `parents i : Set ι` along a well-founded parent
relation `hwf` via a structural mechanism `mech i` taking parent realizations, noise `e : E`, and
unit `u : U`. -/
structure DiscoSCM (ι : Type*) (Val : ι → Type*) (U E : Type*) where
  /-- Set of direct endogenous parents $\mathrm{Pa}_i \subseteq \iota$ of variable $i$. -/
  parents : ι → Set ι
  /-- Well-foundedness of the parent dependency relation $j \in \mathrm{Pa}_i$. -/
  hwf : WellFounded (fun j i ↦ j ∈ parents i)
  /-- Structural mechanism $f_i(\mathrm{pa}_i, e; u)$ mapping parent values, exogenous noise
  $e \in E$, and individual unit $u \in U$ to `Val i`. -/
  mech : ∀ i : ι, (∀ j ∈ parents i, Val j) → E → U → Val i

/-- Uniform probability distribution $u \mapsto 1 / |U|$ on a finite unit population `U`. -/
noncomputable def uniformUnitDist (U : Type*) [Fintype U] : U → ℝ :=
  fun _ ↦ 1 / (Fintype.card U : ℝ)

/-- Definitional unfolding of `uniformUnitDist`. -/
theorem uniformUnitDist_def (U : Type*) [Fintype U] :
    uniformUnitDist U = fun _ ↦ 1 / (Fintype.card U : ℝ) := by rfl

/-- Pointwise evaluation of `uniformUnitDist` at a unit `u : U`. -/
@[simp, grind =]
theorem uniformUnitDist_apply {U : Type*} [Fintype U] (u : U) :
    uniformUnitDist U u = 1 / (Fintype.card U : ℝ) := by rfl

namespace DiscoSCM

variable {ι : Type*} {Val : ι → Type*} {U E : Type*}

/-- Canonical endogenous solution $\mathbf{V}(u, e) : \prod_{i : \iota} \mathrm{Val}_i$ of a
`DiscoSCM` at unit $u \in U$ and noise realization $e \in E$. -/
def sol (M : DiscoSCM ι Val U E) (u : U) (e : E) : ∀ i : ι, Val i :=
  M.hwf.fix (fun i rec ↦ M.mech i rec e u)

/-- Definitional unfolding of `DiscoSCM.sol`. -/
theorem sol_def (M : DiscoSCM ι Val U E) (u : U) (e : E) :
    M.sol u e = M.hwf.fix (fun i rec ↦ M.mech i rec e u) := by rfl

/-- Structural fixed-point equation $v_i = f_i(\mathrm{pa}_i, e; u)$ satisfied by `M.sol u e`. -/
theorem sol_eq (M : DiscoSCM ι Val U E) (u : U) (e : E) (i : ι) :
    M.sol u e i = M.mech i (fun j _ ↦ M.sol u e j) e u := by
  exact M.hwf.fix_eq (fun i rec ↦ M.mech i rec e u) i

/-- Uniqueness of the recursive solution: any endogenous profile `v` satisfying all structural
equations at `(u, e)` equals `M.sol u e`. -/
theorem sol_unique (M : DiscoSCM ι Val U E) (u : U) (e : E) {v : ∀ i : ι, Val i}
    (hv : ∀ i : ι, v i = M.mech i (fun j _ ↦ v j) e u) :
    v = M.sol u e := by
  funext i
  induction i using M.hwf.induction with
  | h i ih =>
    rw [hv i, M.sol_eq]
    congr 1
    funext j hj
    exact ih j hj

/-- Interventional submodel $\mathcal{M}_{\mathbf{x}}$ induced by $\mathrm{do}(\mathbf{X} = x)$:
variables $i \in X$ have their parent set cleared to $\emptyset$ and mechanism fixed to $x_i$,
while variables $i \notin X$ retain their original parents and mechanisms. -/
noncomputable def intervene (M : DiscoSCM ι Val U E) (X : Set ι)
    (x : ∀ i : ι, Val i) : DiscoSCM ι Val U E where
  parents i := @ite _ (i ∈ X) (Classical.propDecidable (i ∈ X)) ∅ (M.parents i)
  hwf := Subrelation.wf (fun {_ i} h ↦ by
    classical
    by_cases hi : i ∈ X <;> simp_all) M.hwf
  mech i pa e u :=
    @dite _ (i ∈ X) (Classical.propDecidable (i ∈ X))
      (fun _ ↦ x i)
      (fun h ↦ M.mech i (fun j hj ↦ pa j (by simp [h, hj])) e u)

/-- Definitional unfolding of `DiscoSCM.intervene`. -/
theorem intervene_def (M : DiscoSCM ι Val U E) (X : Set ι) (x : ∀ i : ι, Val i) :
    M.intervene X x =
      { parents := fun i ↦ @ite _ (i ∈ X) (Classical.propDecidable (i ∈ X)) ∅ (M.parents i)
        hwf := Subrelation.wf (fun {_ i} h ↦ by
          classical
          by_cases hi : i ∈ X <;> simp_all) M.hwf
        mech := fun i pa e u ↦
          @dite _ (i ∈ X) (Classical.propDecidable (i ∈ X))
            (fun _ ↦ x i)
            (fun h ↦ M.mech i (fun j hj ↦ pa j (by simp [h, hj])) e u) } := by rfl

/-- Parent set of variable `i` in `M.intervene X x`. -/
@[simp, grind =]
theorem intervene_parents (M : DiscoSCM ι Val U E) (X : Set ι) [DecidablePred (· ∈ X)]
    (x : ∀ i : ι, Val i) (i : ι) :
    (M.intervene X x).parents i = if i ∈ X then ∅ else M.parents i := by
  dsimp only [intervene]
  congr

/-- Counterfactual outcome $\mathbf{V}^d_u(\mathbf{x})(e_{\mathrm{cf}})$ in a `DiscoSCM` under
$\mathrm{do}(\mathbf{X} = \mathbf{x})$ for unit $u \in U$ and counterfactual noise realization
$e_{\mathrm{cf}} \in E$. -/
noncomputable def counterfactualOutcome (M : DiscoSCM ι Val U E) (X : Set ι)
    (x : ∀ i : ι, Val i) (u : U) (e_cf : E) : ∀ i : ι, Val i :=
  (M.intervene X x).sol u e_cf

/-- Definitional unfolding of `DiscoSCM.counterfactualOutcome`. -/
theorem counterfactualOutcome_def (M : DiscoSCM ι Val U E) (X : Set ι)
    (x : ∀ i : ι, Val i) (u : U) (e_cf : E) :
    M.counterfactualOutcome X x u e_cf = (M.intervene X x).sol u e_cf := by rfl

/-- At any intervened variable $i \in X$, `M.counterfactualOutcome X x u e_cf i` equals `x i`. -/
@[simp, grind =]
theorem counterfactualOutcome_of_mem (M : DiscoSCM ι Val U E) (X : Set ι)
    (x : ∀ i : ι, Val i) (u : U) (e_cf : E) {i : ι} (hi : i ∈ X) :
    M.counterfactualOutcome X x u e_cf i = x i := by
  rw [counterfactualOutcome_def, sol_eq]
  simp [intervene, hi]

/-- At any non-intervened variable $i \notin X$, `M.counterfactualOutcome X x u e_cf i` evaluates
via `M.mech i` driven by counterfactual parent values and counterfactual noise `e_cf`. -/
theorem counterfactualOutcome_of_notMem (M : DiscoSCM ι Val U E) (X : Set ι)
    (x : ∀ i : ι, Val i) (u : U) (e_cf : E) {i : ι} (hi : i ∉ X) :
    M.counterfactualOutcome X x u e_cf i =
      M.mech i (fun j _ ↦ M.counterfactualOutcome X x u e_cf j) e_cf u := by
  rw [counterfactualOutcome_def, sol_eq]
  simp [intervene, hi]

/-- Counterfactual outcome $\mathbf{Y}^d$ under the empty intervention $\mathbf{X} = \emptyset$,
driven by an independent noise realization $e_d \in E$. -/
def emptyInterventionOutcome (M : DiscoSCM ι Val U E) (u : U) (e_d : E) : ∀ i : ι, Val i :=
  M.sol u e_d

/-- Definitional unfolding of `DiscoSCM.emptyInterventionOutcome`. -/
theorem emptyInterventionOutcome_def (M : DiscoSCM ι Val U E) (u : U) (e_d : E) :
    M.emptyInterventionOutcome u e_d = M.sol u e_d := by rfl

/-- Under the empty intervention $\emptyset$, `M.counterfactualOutcome ∅ x u e_d` coincides with
`M.emptyInterventionOutcome u e_d`. -/
@[simp, grind =]
theorem counterfactualOutcome_empty (M : DiscoSCM ι Val U E)
    (x : ∀ i : ι, Val i) (u : U) (e_d : E) :
    M.counterfactualOutcome ∅ x u e_d = M.emptyInterventionOutcome u e_d := by
  rw [emptyInterventionOutcome_def]
  refine M.sol_unique u e_d fun i ↦ ?_
  exact M.counterfactualOutcome_of_notMem ∅ x u e_d (Set.notMem_empty i)

/-- Canonical representation of a `DiscoSCM` as a `ProbabilityTheory.RecursiveSCM` with product
exogenous space `U × E` pairing unit selection `u` and noise realization `e`. -/
def toSCM (M : DiscoSCM ι Val U E) : RecursiveSCM ι Val (U × E) where
  parents := M.parents
  hwf := M.hwf
  mech i pa ue := M.mech i pa ue.2 ue.1

/-- Definitional unfolding of `DiscoSCM.toSCM`. -/
theorem toSCM_def (M : DiscoSCM ι Val U E) :
    M.toSCM =
      { parents := M.parents
        hwf := M.hwf
        mech := fun i pa ue ↦ M.mech i pa ue.2 ue.1 } := by rfl

/-- `M.toSCM` has the same parent sets as `M`. -/
@[simp, grind =]
theorem toSCM_parents (M : DiscoSCM ι Val U E) :
    (M.toSCM).parents = M.parents := by rfl

/-- The canonical solution of `M.toSCM` at `(u, e)` equals `M.sol u e`. -/
@[simp, grind =]
theorem toSCM_sol (M : DiscoSCM ι Val U E) (u : U) (e : E) :
    (M.toSCM).sol (u, e) = M.sol u e := by
  symm
  refine (M.toSCM).sol_unique (u, e) fun i ↦ ?_
  exact M.sol_eq u e i

/-- The potential outcome of `M.toSCM` under $\mathrm{do}(X = x)$ at `(u, e)` coincides with the
`DiscoSCM` counterfactual outcome `M.counterfactualOutcome X x u e`. -/
@[simp, grind =]
theorem toSCM_potentialOutcome (M : DiscoSCM ι Val U E) (X : Set ι) (x : ∀ i : ι, Val i)
    (u : U) (e : E) :
    (M.toSCM).potentialOutcome X x (u, e) = M.counterfactualOutcome X x u e := by
  funext i
  induction i using M.hwf.induction with
  | h i ih =>
    by_cases hi : i ∈ X
    · rw [(M.toSCM).potentialOutcome_of_mem x (u, e) hi,
        M.counterfactualOutcome_of_mem X x u e hi]
    · rw [(M.toSCM).potentialOutcome_of_notMem x (u, e) hi,
        M.counterfactualOutcome_of_notMem X x u e hi]
      change M.mech i (fun j _ ↦ (M.toSCM).potentialOutcome X x (u, e) j) e u =
        M.mech i (fun j _ ↦ M.counterfactualOutcome X x u e j) e u
      congr 1
      funext j hj
      exact ih j hj

end DiscoSCM

/-! ### Two-Variable ($X \to Y$) DiscoSCMs and Linear Additive Model -/

/-- Endogenous variable index type for a two-variable causal system $X \to Y$ with treatment `trt`
and outcome `out`. -/
inductive TwoVar : Type
  | /-- Treatment variable $X$. -/ trt
  | /-- Outcome variable $Y$. -/ out
  deriving DecidableEq

/-- Explicit `Fintype` enumeration of `TwoVar`. -/
instance instFintypeTwoVar : Fintype TwoVar where
  elems := {.trt, .out}
  complete i := by cases i <;> simp

/-- Dependent value family on `TwoVar` assigning treatment type `τ` to `.trt` and outcome type
`α` to `.out`. -/
abbrev TwoVar.Val (τ α : Type u) : TwoVar → Type u
  | .trt => τ
  | .out => α

/-- Assemble an endogenous profile on `TwoVar` from `x : τ` and `y : α`. -/
def TwoVar.mkVal {τ α : Type u} (x : τ) (y : α) : ∀ i : TwoVar, TwoVar.Val τ α i
  | .trt => x
  | .out => y

/-- Evaluating `TwoVar.mkVal x y` at `.trt` yields `x`. -/
@[simp, grind =]
theorem TwoVar.mkVal_trt {τ α : Type u} (x : τ) (y : α) :
    TwoVar.mkVal x y .trt = x := by rfl

/-- Evaluating `TwoVar.mkVal x y` at `.out` yields `y`. -/
@[simp, grind =]
theorem TwoVar.mkVal_out {τ α : Type u} (x : τ) (y : α) :
    TwoVar.mkVal x y .out = y := by rfl

/-- Construct a two-variable `DiscoSCM` ($X \to Y$) with structural mechanisms
$X = f_1(E_1; U)$ and $Y = f_2(X, E_2; U)$. -/
def DiscoSCM.ofTwoVar {U E₁ E₂ : Type*} {τ α : Type u}
    (f₁ : E₁ → U → τ) (f₂ : τ → E₂ → U → α) :
    DiscoSCM TwoVar (TwoVar.Val τ α) U (E₁ × E₂) where
  parents
    | .trt => ∅
    | .out => {TwoVar.trt}
  hwf := by
    constructor
    have htrt : Acc
        (fun j i : TwoVar ↦
          j ∈ (match i with | .trt => (∅ : Set TwoVar) | .out => {TwoVar.trt}))
        .trt := Acc.intro _ fun _ hj ↦ False.elim hj
    intro i
    cases i with
    | trt => exact htrt
    | out =>
      refine Acc.intro _ fun j hj ↦ ?_
      rcases Set.mem_singleton_iff.mp hj with rfl
      exact htrt
  mech
    | .trt, _, e, u => f₁ e.1 u
    | .out, pa, e, u => f₂ (pa .trt (Set.mem_singleton TwoVar.trt)) e.2 u

/-- Factual treatment coordinate in `DiscoSCM.ofTwoVar f₁ f₂`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofTwoVar_trt {U E₁ E₂ : Type*} {τ α : Type u}
    (f₁ : E₁ → U → τ) (f₂ : τ → E₂ → U → α) (u : U) (p : E₁ × E₂) :
    (DiscoSCM.ofTwoVar f₁ f₂).sol u p .trt = f₁ p.1 u := by
  rw [DiscoSCM.sol_eq]
  rfl

/-- Factual outcome coordinate in `DiscoSCM.ofTwoVar f₁ f₂`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofTwoVar_out {U E₁ E₂ : Type*} {τ α : Type u}
    (f₁ : E₁ → U → τ) (f₂ : τ → E₂ → U → α) (u : U) (p : E₁ × E₂) :
    (DiscoSCM.ofTwoVar f₁ f₂).sol u p .out = f₂ (f₁ p.1 u) p.2 u := by
  rw [DiscoSCM.sol_eq]
  exact congrArg (fun z ↦ f₂ z p.2 u) (DiscoSCM.sol_ofTwoVar_trt f₁ f₂ u p)

/-- Counterfactual treatment coordinate in `DiscoSCM.ofTwoVar` under $\mathrm{do}(X = x)$. -/
@[grind =]
theorem DiscoSCM.counterfactualOutcome_ofTwoVar_trt {U E₁ E₂ : Type*} {τ α : Type u}
    (f₁ : E₁ → U → τ) (f₂ : τ → E₂ → U → α) (x : τ) (y₀ : α) (u : U) (p : E₁ × E₂) :
    (DiscoSCM.ofTwoVar f₁ f₂).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) u p .trt = x := by
  simp

/-- Counterfactual outcome coordinate in `DiscoSCM.ofTwoVar f₁ f₂` under $\mathrm{do}(X = x)$. -/
@[simp, grind =]
theorem DiscoSCM.counterfactualOutcome_ofTwoVar_out {U E₁ E₂ : Type*} {τ α : Type u}
    (f₁ : E₁ → U → τ) (f₂ : τ → E₂ → U → α) (x : τ) (y₀ : α) (u : U) (p : E₁ × E₂) :
    (DiscoSCM.ofTwoVar f₁ f₂).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) u p .out =
      f₂ x p.2 u := by
  have hout : (TwoVar.out : TwoVar) ∉ ({TwoVar.trt} : Set TwoVar) := by simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hout]
  exact congrArg (fun z ↦ f₂ z p.2 u) (DiscoSCM.counterfactualOutcome_ofTwoVar_trt f₁ f₂ x y₀ u p)

/-- Probabilistic two-variable ($X \to Y$) `DiscoSCM` bundling unit distribution `unitDist`,
noise distributions `trtNoiseDist` and `outNoiseDist`, and mechanisms `f₁` and `f₂`. -/
structure TwoVarDiscoSCM (U E₁ E₂ : Type*) (τ α : Type u) where
  /-- Probability distribution $P(u)$ over unit selection $U$. -/
  unitDist : U → ℝ
  /-- Probability distribution $P(e_1)$ over treatment noise $E_1$. -/
  trtNoiseDist : E₁ → ℝ
  /-- Probability distribution $P(e_2)$ over outcome noise $E_2$. -/
  outNoiseDist : E₂ → ℝ
  /-- Treatment structural mechanism $f_1(e_1; u)$. -/
  f₁ : E₁ → U → τ
  /-- Outcome structural mechanism $f_2(x, e_2; u)$. -/
  f₂ : τ → E₂ → U → α

namespace TwoVarDiscoSCM

variable {U E₁ E₂ : Type*} {τ α : Type u}

/-- Underlying `DiscoSCM` of a `TwoVarDiscoSCM`. -/
def toDiscoSCM (D : TwoVarDiscoSCM U E₁ E₂ τ α) :
    DiscoSCM TwoVar (TwoVar.Val τ α) U (E₁ × E₂) :=
  DiscoSCM.ofTwoVar D.f₁ D.f₂

/-- Definitional unfolding of `TwoVarDiscoSCM.toDiscoSCM`. -/
theorem toDiscoSCM_def (D : TwoVarDiscoSCM U E₁ E₂ τ α) :
    D.toDiscoSCM = DiscoSCM.ofTwoVar D.f₁ D.f₂ := by rfl

/-- Unit-level treatment probability $P(X = x \mid U = u) = P(f_1(E_1; u) = x)$. -/
noncomputable def trtProb (D : TwoVarDiscoSCM U E₁ E₂ τ α) [Fintype E₁]
    (u : U) (x : τ) : ℝ :=
  ∑ e₁ ∈ @Finset.filter E₁ (fun e₁ ↦ D.f₁ e₁ u = x)
    (fun e₁ ↦ Classical.propDecidable (D.f₁ e₁ u = x)) Finset.univ, D.trtNoiseDist e₁

/-- Definitional unfolding of `TwoVarDiscoSCM.trtProb`. -/
theorem trtProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α) [Fintype E₁] [DecidableEq τ]
    (u : U) (x : τ) :
    D.trtProb u x =
      ∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ D.f₁ e₁ u = x), D.trtNoiseDist e₁ := by
  unfold trtProb
  congr 1
  ext e₁
  simp

/-- Unit-level counterfactual outcome probability $P(y_x; u) = P(f_2(x, E_2(x); u) = y)$. -/
def indivOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α) [Fintype E₂] [DecidableEq α]
    (u : U) (x : τ) (y : α) : ℝ :=
  ∑ e₂ ∈ Finset.univ.filter (fun e₂ ↦ D.f₂ x e₂ u = y), D.outNoiseDist e₂

/-- Definitional unfolding of `TwoVarDiscoSCM.indivOutcomeProb`. -/
theorem indivOutcomeProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α) [Fintype E₂] [DecidableEq α]
    (u : U) (x : τ) (y : α) :
    D.indivOutcomeProb u x y =
      ∑ e₂ ∈ Finset.univ.filter (fun e₂ ↦ D.f₂ x e₂ u = y), D.outNoiseDist e₂ := by rfl

/-- Joint factual probability $P(Y = y, X = x, U = u)$ in `D`. -/
def jointFactualProb (D : TwoVarDiscoSCM U E₁ E₂ τ α) [Fintype E₁] [Fintype E₂]
    [DecidableEq τ] [DecidableEq α] (u : U) (x : τ) (y : α) : ℝ :=
  D.unitDist u * ∑ p ∈ (Finset.univ : Finset (E₁ × E₂)).filter
    (fun p ↦ D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y),
    D.trtNoiseDist p.1 * D.outNoiseDist p.2

/-- Definitional unfolding of `TwoVarDiscoSCM.jointFactualProb`. -/
theorem jointFactualProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α) [Fintype E₁] [Fintype E₂]
    [DecidableEq τ] [DecidableEq α] (u : U) (x : τ) (y : α) :
    D.jointFactualProb u x y =
      D.unitDist u * ∑ p ∈ (Finset.univ : Finset (E₁ × E₂)).filter
        (fun p ↦ D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y),
        D.trtNoiseDist p.1 * D.outNoiseDist p.2 := by rfl

/-- Conditional factual outcome probability
$P(Y = y \mid X = x, U = u) = P(Y = y, X = x, U = u) / (P(u) P(X = x \mid U = u))$. -/
noncomputable def condFactualOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α] (u : U) (x : τ) (y : α) : ℝ :=
  D.jointFactualProb u x y / (D.unitDist u * D.trtProb u x)

/-- Definitional unfolding of `TwoVarDiscoSCM.condFactualOutcomeProb`. -/
theorem condFactualOutcomeProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α] (u : U) (x : τ) (y : α) :
    D.condFactualOutcomeProb u x y =
      D.jointFactualProb u x y / (D.unitDist u * D.trtProb u x) := by rfl

/-- Joint counterfactual-factual probability
$P(Y^d(x_{\mathrm{cf}}) = y_{\mathrm{cf}}, X = x_{\mathrm{obs}}, Y = y_{\mathrm{obs}}, U = u)$
under independent counterfactual outcome noise sharing `D.outNoiseDist`. -/
def jointCounterfactualFactualProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x_cf x_obs : τ) (y_cf y_obs : α) : ℝ :=
  D.unitDist u * ∑ q ∈ (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
    (fun q ↦ D.f₂ x_cf q.2 u = y_cf ∧ D.f₁ q.1.1 u = x_obs ∧
      D.f₂ (D.f₁ q.1.1 u) q.1.2 u = y_obs),
    D.trtNoiseDist q.1.1 * D.outNoiseDist q.1.2 * D.outNoiseDist q.2

/-- Definitional unfolding of `TwoVarDiscoSCM.jointCounterfactualFactualProb`. -/
theorem jointCounterfactualFactualProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x_cf x_obs : τ) (y_cf y_obs : α) :
    D.jointCounterfactualFactualProb u x_cf x_obs y_cf y_obs =
      D.unitDist u * ∑ q ∈ (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
        (fun q ↦ D.f₂ x_cf q.2 u = y_cf ∧ D.f₁ q.1.1 u = x_obs ∧
          D.f₂ (D.f₁ q.1.1 u) q.1.2 u = y_obs),
        D.trtNoiseDist q.1.1 * D.outNoiseDist q.1.2 * D.outNoiseDist q.2 := by rfl

/-- Joint probability $P(Y^d(x_{\mathrm{cf}}) = y_{\mathrm{cf}}, X = x_{\mathrm{obs}}, U = u)$ of
counterfactual outcome and observed treatment at unit `u`. -/
def jointCounterfactualTrtProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x_cf x_obs : τ) (y_cf : α) : ℝ :=
  D.unitDist u * ∑ q ∈ (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
    (fun q ↦ D.f₂ x_cf q.2 u = y_cf ∧ D.f₁ q.1.1 u = x_obs),
    D.trtNoiseDist q.1.1 * D.outNoiseDist q.1.2 * D.outNoiseDist q.2

/-- Definitional unfolding of `TwoVarDiscoSCM.jointCounterfactualTrtProb`. -/
theorem jointCounterfactualTrtProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x_cf x_obs : τ) (y_cf : α) :
    D.jointCounterfactualTrtProb u x_cf x_obs y_cf =
      D.unitDist u * ∑ q ∈ (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
        (fun q ↦ D.f₂ x_cf q.2 u = y_cf ∧ D.f₁ q.1.1 u = x_obs),
        D.trtNoiseDist q.1.1 * D.outNoiseDist q.1.2 * D.outNoiseDist q.2 := by rfl

/-- Conditional counterfactual outcome probability
$P(Y^d(x_{\mathrm{cf}}) = y_{\mathrm{cf}} \mid X = x_{\mathrm{obs}}, U = u)$. -/
noncomputable def condCounterfactualTrtProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x_cf x_obs : τ) (y_cf : α) : ℝ :=
  D.jointCounterfactualTrtProb u x_cf x_obs y_cf / (D.unitDist u * D.trtProb u x_obs)

/-- Definitional unfolding of `TwoVarDiscoSCM.condCounterfactualTrtProb`. -/
theorem condCounterfactualTrtProb_def (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x_cf x_obs : τ) (y_cf : α) :
    D.condCounterfactualTrtProb u x_cf x_obs y_cf =
      D.jointCounterfactualTrtProb u x_cf x_obs y_cf /
        (D.unitDist u * D.trtProb u x_obs) := by rfl

/-- Probability of consistency
$\mathrm{PC}(u) := P(Y^d(x) = y \mid X = x, Y = y, U = u)$ at unit `u`, treatment `x`, and
outcome `y`. -/
noncomputable def probConsistency (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x : τ) (y : α) : ℝ :=
  D.jointCounterfactualFactualProb u x x y y / D.jointFactualProb u x y

/-- Definitional unfolding of `TwoVarDiscoSCM.probConsistency`. -/
theorem probConsistency_def (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (u : U) (x : τ) (y : α) :
    D.probConsistency u x y =
      D.jointCounterfactualFactualProb u x x y y / D.jointFactualProb u x y := by rfl

end TwoVarDiscoSCM

/-- Linear additive two-variable `DiscoSCM` with structural equations $X = U + E_1$ and
$Y = X + U + E_2$. -/
def linearDiscoSCM (R : Type u) [Add R] :
    DiscoSCM TwoVar (TwoVar.Val R R) R (R × R) :=
  DiscoSCM.ofTwoVar (fun e₁ u ↦ u + e₁) (fun x e₂ u ↦ x + u + e₂)

/-- Definitional unfolding of `linearDiscoSCM`. -/
theorem linearDiscoSCM_def (R : Type u) [Add R] :
    linearDiscoSCM R = DiscoSCM.ofTwoVar (fun e₁ u ↦ u + e₁) (fun x e₂ u ↦ x + u + e₂) := by rfl

/-- Factual treatment value in `linearDiscoSCM R`: $X(u, (e_1, e_2)) = u + e_1$. -/
@[simp, grind =]
theorem linearDiscoSCM_sol_trt {R : Type u} [Add R] (u e₁ e₂ : R) :
    (linearDiscoSCM R).sol u (e₁, e₂) .trt = u + e₁ := by
  simp [linearDiscoSCM]

/-- Factual outcome value in `linearDiscoSCM R`: $Y(u, (e_1, e_2)) = (u + e_1) + u + e_2$. -/
@[simp, grind =]
theorem linearDiscoSCM_sol_out {R : Type u} [Add R] (u e₁ e₂ : R) :
    (linearDiscoSCM R).sol u (e₁, e₂) .out = (u + e₁) + u + e₂ := by
  simp [linearDiscoSCM]

/-- Interventional treatment coordinate in `linearDiscoSCM R` under $\mathrm{do}(X = x)$. -/
@[grind =]
theorem linearDiscoSCM_counterfactualOutcome_trt {R : Type u} [Add R] (x y₀ u e₁' e₂' : R) :
    (linearDiscoSCM R).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) u (e₁', e₂') .trt =
      x := by
  simp [linearDiscoSCM]

/-- Counterfactual outcome coordinate in `linearDiscoSCM R` under $\mathrm{do}(X = x)$:
$Y^d_u(x) = x + u + e_2'$. -/
@[simp, grind =]
theorem linearDiscoSCM_counterfactualOutcome_out {R : Type u} [Add R] (x y₀ u e₁' e₂' : R) :
    (linearDiscoSCM R).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) u (e₁', e₂') .out =
      x + u + e₂' := by
  simp [linearDiscoSCM]

/-! ### Surrogate Paradox DiscoSCM and Feature-Treatment-Outcome DiscoSCM -/

/-- Endogenous variable index type for the three-variable surrogate-paradox causal chain
$T \to S \to Y$. -/
inductive SurrogateVar : Type
  | /-- Treatment variable $T$. -/ trt
  | /-- Surrogate variable $S$. -/ surr
  | /-- Primary outcome variable $Y$. -/ out
  deriving DecidableEq

/-- Explicit `Fintype` enumeration of `SurrogateVar`. -/
instance instFintypeSurrogateVar : Fintype SurrogateVar where
  elems := {.trt, .surr, .out}
  complete i := by cases i <;> simp

/-- Three-variable surrogate-paradox `DiscoSCM` with structural equations
$T = g_1(x, E_1; U)$, $S = (T + g_2(x, E_2)) \mathbf{1}_{U \in A}$, and
$Y = (S + g_3(x, E_3)) \mathbf{1}_{U \notin A}$. -/
noncomputable def surrogateParadoxDiscoSCM {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) (x : X) :
    DiscoSCM SurrogateVar (fun _ ↦ R) U (E₁ × E₂ × E₃) where
  parents
    | .trt => ∅
    | .surr => {SurrogateVar.trt}
    | .out => {SurrogateVar.surr}
  hwf := by
    constructor
    have htrt : Acc
        (fun j i : SurrogateVar ↦
          j ∈ (match i with
            | .trt => (∅ : Set SurrogateVar)
            | .surr => {SurrogateVar.trt}
            | .out => {SurrogateVar.surr})) .trt := Acc.intro _ fun _ hj ↦ False.elim hj
    have hsurr : Acc
        (fun j i : SurrogateVar ↦
          j ∈ (match i with
            | .trt => (∅ : Set SurrogateVar)
            | .surr => {SurrogateVar.trt}
            | .out => {SurrogateVar.surr})) .surr := by
      refine Acc.intro _ fun j hj ↦ ?_
      rcases Set.mem_singleton_iff.mp hj with rfl
      exact htrt
    intro i
    cases i with
    | trt => exact htrt
    | surr => exact hsurr
    | out =>
      refine Acc.intro _ fun j hj ↦ ?_
      rcases Set.mem_singleton_iff.mp hj with rfl
      exact hsurr
  mech
    | .trt, _, e, u => g₁ x e.1 u
    | .surr, pa, e, u =>
      @ite _ (u ∈ A) (Classical.propDecidable (u ∈ A))
        (pa .trt (Set.mem_singleton SurrogateVar.trt) + g₂ x e.2.1) 0
    | .out, pa, e, u =>
      @ite _ (u ∈ A) (Classical.propDecidable (u ∈ A))
        0 (pa .surr (Set.mem_singleton SurrogateVar.surr) + g₃ x e.2.2)

/-- Parent set of `.trt` in `surrogateParadoxDiscoSCM`. -/
@[simp, grind =]
theorem surrogateParadox_parents_trt {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R) (A : Set U) (x : X) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).parents .trt = ∅ := by rfl

/-- Parent set of `.surr` in `surrogateParadoxDiscoSCM`. -/
@[simp, grind =]
theorem surrogateParadox_parents_surr {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R) (A : Set U) (x : X) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).parents .surr = {SurrogateVar.trt} := by rfl

/-- Parent set of `.out` in `surrogateParadoxDiscoSCM`. -/
@[simp, grind =]
theorem surrogateParadox_parents_out {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R) (A : Set U) (x : X) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).parents .out = {SurrogateVar.surr} := by rfl

/-- Factual treatment coordinate in `surrogateParadoxDiscoSCM`. -/
@[simp, grind =]
theorem surrogateParadox_sol_trt {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) (x : X) (u : U) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).sol u (e₁, e₂, e₃) .trt = g₁ x e₁ u := by
  rw [DiscoSCM.sol_eq]
  rfl

/-- Surrogate structural mechanism equation in `surrogateParadoxDiscoSCM`. -/
theorem surrogateParadox_mech_surr {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X)
    (pa : ∀ j ∈ (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).parents .surr, R)
    (e : E₁ × E₂ × E₃) (u : U) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).mech .surr pa e u =
      if u ∈ A then
        pa .trt ((surrogateParadox_parents_surr g₁ g₂ g₃ A x).symm ▸
          Set.mem_singleton SurrogateVar.trt) + g₂ x e.2.1
      else 0 := by
  dsimp only [surrogateParadoxDiscoSCM]
  congr

/-- Outcome structural mechanism equation in `surrogateParadoxDiscoSCM`. -/
theorem surrogateParadox_mech_out {U X E₁ E₂ E₃ R : Type*} [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X)
    (pa : ∀ j ∈ (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).parents .out, R)
    (e : E₁ × E₂ × E₃) (u : U) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).mech .out pa e u =
      if u ∈ A then 0
      else
        pa .surr ((surrogateParadox_parents_out g₁ g₂ g₃ A x).symm ▸
          Set.mem_singleton SurrogateVar.surr) + g₃ x e.2.2 := by
  dsimp only [surrogateParadoxDiscoSCM]
  congr

/-- Endogenous variable index type for a three-variable feature-treatment-outcome system with
feature `feat` ($X$), treatment `trt` ($T$), and outcome `out` ($Y$) where $T \to Y$. -/
inductive FeatureTrtOutVar : Type
  | /-- Pre-treatment feature variable $X$. -/ feat
  | /-- Treatment variable $T$. -/ trt
  | /-- Outcome variable $Y$. -/ out
  deriving DecidableEq

/-- Explicit `Fintype` enumeration of `FeatureTrtOutVar`. -/
instance instFintypeFeatureTrtOutVar : Fintype FeatureTrtOutVar where
  elems := {.feat, .trt, .out}
  complete i := by cases i <;> simp

/-- Dependent value family on `FeatureTrtOutVar` assigning feature type `χ` to `.feat`, treatment
type `τ` to `.trt`, and outcome type `α` to `.out`. -/
abbrev FeatureTrtOutVar.Val (χ τ α : Type u) : FeatureTrtOutVar → Type u
  | .feat => χ
  | .trt => τ
  | .out => α

/-- Assemble an endogenous profile on `FeatureTrtOutVar` from `x : χ`, `t : τ`, and `y : α`. -/
def FeatureTrtOutVar.mkVal {χ τ α : Type u} (x : χ) (t : τ) (y : α) :
    ∀ i : FeatureTrtOutVar, FeatureTrtOutVar.Val χ τ α i
  | .feat => x
  | .trt => t
  | .out => y

/-- Evaluating `FeatureTrtOutVar.mkVal x t y` at `.feat` yields `x`. -/
@[simp, grind =]
theorem FeatureTrtOutVar.mkVal_feat {χ τ α : Type u} (x : χ) (t : τ) (y : α) :
    FeatureTrtOutVar.mkVal x t y .feat = x := by rfl

/-- Evaluating `FeatureTrtOutVar.mkVal x t y` at `.trt` yields `t`. -/
@[simp, grind =]
theorem FeatureTrtOutVar.mkVal_trt {χ τ α : Type u} (x : χ) (t : τ) (y : α) :
    FeatureTrtOutVar.mkVal x t y .trt = t := by rfl

/-- Evaluating `FeatureTrtOutVar.mkVal x t y` at `.out` yields `y`. -/
@[simp, grind =]
theorem FeatureTrtOutVar.mkVal_out {χ τ α : Type u} (x : χ) (t : τ) (y : α) :
    FeatureTrtOutVar.mkVal x t y .out = y := by rfl

/-- Construct a three-variable feature-treatment-outcome `DiscoSCM` with structural equations
$X = f_X(E_X; U)$, $T = f_T(E_T; U)$, and $Y = f_Y(T, E_Y; U)$, with $\mathrm{Pa}_X = \emptyset$,
$\mathrm{Pa}_T = \emptyset$, and $\mathrm{Pa}_Y = \{T\}$. -/
def DiscoSCM.ofFeatureTrtOut {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α) :
    DiscoSCM FeatureTrtOutVar (FeatureTrtOutVar.Val χ τ α) U (E_X × E_T × E_Y) where
  parents
    | .feat => ∅
    | .trt => ∅
    | .out => {FeatureTrtOutVar.trt}
  hwf := by
    constructor
    have hfeat : Acc
        (fun j i : FeatureTrtOutVar ↦
          j ∈ (match i with
            | .feat => (∅ : Set FeatureTrtOutVar)
            | .trt => ∅
            | .out => {FeatureTrtOutVar.trt})) .feat := Acc.intro _ fun _ hj ↦ False.elim hj
    have htrt : Acc
        (fun j i : FeatureTrtOutVar ↦
          j ∈ (match i with
            | .feat => (∅ : Set FeatureTrtOutVar)
            | .trt => ∅
            | .out => {FeatureTrtOutVar.trt})) .trt := Acc.intro _ fun _ hj ↦ False.elim hj
    intro i
    cases i with
    | feat => exact hfeat
    | trt => exact htrt
    | out =>
      refine Acc.intro _ fun j hj ↦ ?_
      rcases Set.mem_singleton_iff.mp hj with rfl
      exact htrt
  mech
    | .feat, _, e, u => fX e.1 u
    | .trt, _, e, u => fT e.2.1 u
    | .out, pa, e, u => fY (pa .trt (Set.mem_singleton FeatureTrtOutVar.trt)) e.2.2 u

/-- Parent set of `.feat` in `DiscoSCM.ofFeatureTrtOut`. -/
@[simp, grind =]
theorem DiscoSCM.ofFeatureTrtOut_parents_feat {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).parents .feat = ∅ := by rfl

/-- Parent set of `.trt` in `DiscoSCM.ofFeatureTrtOut`. -/
@[simp, grind =]
theorem DiscoSCM.ofFeatureTrtOut_parents_trt {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).parents .trt = ∅ := by rfl

/-- Parent set of `.out` in `DiscoSCM.ofFeatureTrtOut`. -/
@[simp, grind =]
theorem DiscoSCM.ofFeatureTrtOut_parents_out {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).parents .out = {FeatureTrtOutVar.trt} := by rfl

/-- Factual feature coordinate in `DiscoSCM.ofFeatureTrtOut fX fT fY`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofFeatureTrtOut_feat {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (u : U) (p : E_X × E_T × E_Y) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).sol u p .feat = fX p.1 u := by
  rw [DiscoSCM.sol_eq]
  rfl

/-- Factual treatment coordinate in `DiscoSCM.ofFeatureTrtOut fX fT fY`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofFeatureTrtOut_trt {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (u : U) (p : E_X × E_T × E_Y) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).sol u p .trt = fT p.2.1 u := by
  rw [DiscoSCM.sol_eq]
  rfl

/-- Factual outcome coordinate in `DiscoSCM.ofFeatureTrtOut fX fT fY`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofFeatureTrtOut_out {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (u : U) (p : E_X × E_T × E_Y) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).sol u p .out = fY (fT p.2.1 u) p.2.2 u := by
  rw [DiscoSCM.sol_eq]
  exact congrArg (fun z ↦ fY z p.2.2 u) (DiscoSCM.sol_ofFeatureTrtOut_trt fX fT fY u p)

/-- Counterfactual feature coordinate in `DiscoSCM.ofFeatureTrtOut fX fT fY` under
$\mathrm{do}(T = v(\mathrm{trt}))$. -/
@[simp, grind =]
theorem DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_feat
    {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (v : ∀ i : FeatureTrtOutVar, FeatureTrtOutVar.Val χ τ α i)
    (u : U) (p : E_X × E_T × E_Y) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).counterfactualOutcome {.trt} v u p .feat =
      fX p.1 u := by
  have hfeat : (FeatureTrtOutVar.feat : FeatureTrtOutVar) ∉
      ({FeatureTrtOutVar.trt} : Set FeatureTrtOutVar) := by simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hfeat]
  rfl

/-- Counterfactual treatment coordinate in `DiscoSCM.ofFeatureTrtOut fX fT fY` under
$\mathrm{do}(T = t)$. -/
@[grind =]
theorem DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_trt
    {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (x₀ : χ) (t : τ) (y₀ : α) (u : U) (p : E_X × E_T × E_Y) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).counterfactualOutcome {.trt}
      (FeatureTrtOutVar.mkVal x₀ t y₀) u p .trt = t := by
  simp

/-- Counterfactual outcome coordinate in `DiscoSCM.ofFeatureTrtOut fX fT fY` under
$\mathrm{do}(T = v(\mathrm{trt}))$. -/
@[simp, grind =]
theorem DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_out
    {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (v : ∀ i : FeatureTrtOutVar, FeatureTrtOutVar.Val χ τ α i)
    (u : U) (p : E_X × E_T × E_Y) :
    (DiscoSCM.ofFeatureTrtOut fX fT fY).counterfactualOutcome {.trt} v u p .out =
      fY (v .trt) p.2.2 u := by
  have hout : (FeatureTrtOutVar.out : FeatureTrtOutVar) ∉
      ({FeatureTrtOutVar.trt} : Set FeatureTrtOutVar) := by simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hout]
  exact congrArg (fun z ↦ fY z p.2.2 u)
    (DiscoSCM.counterfactualOutcome_of_mem _ _ _ _ _ (Set.mem_singleton FeatureTrtOutVar.trt))

/-! ### Individual-Level and Population-Level Valuations and Joint Noise Distributions -/

section DiscoValuations

variable {ι : Type*} {Val : ι → Type*} {U E : Type*}

/-- Individual-level associational valuation $P(\mathbf{y}; u) = \sum_{e : \mathbf{Y}(u, e) \in
\mathrm{obs}} P_E(e)$ for unit $u \in U$ in a `DiscoSCM`. -/
def discoLayer1Valuation (M : DiscoSCM ι Val U E) [Fintype E] (P_E : E → ℝ) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ obs (M.sol u e)), P_E e

/-- Definitional unfolding of `discoLayer1Valuation`. -/
theorem discoLayer1Valuation_def (M : DiscoSCM ι Val U E) [Fintype E] (P_E : E → ℝ) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer1Valuation M P_E u obs =
      ∑ e ∈ Finset.univ.filter (fun e ↦ obs (M.sol u e)), P_E e := by rfl

/-- Individual-level interventional valuation
$P(\mathbf{y}_{\mathbf{x}}; u) = \sum_{e_{\mathbf{x}} : \mathbf{Y}^d_u(\mathbf{x})(e_{\mathbf{x}})
\in \mathrm{obs}} P_{E(\mathbf{x})}(e_{\mathbf{x}})$ for unit $u \in U$ in a `DiscoSCM`. -/
noncomputable def discoLayer2Valuation (M : DiscoSCM ι Val U E) [Fintype E] (P_E_cf : E → ℝ)
    (X : Set ι) (x : ∀ i, Val i) (u : U) (obs : (∀ i, Val i) → Prop)
    [DecidablePred obs] : ℝ :=
  ∑ e_x ∈ Finset.univ.filter (fun e_x ↦ obs (M.counterfactualOutcome X x u e_x)), P_E_cf e_x

/-- Definitional unfolding of `discoLayer2Valuation`. -/
theorem discoLayer2Valuation_def (M : DiscoSCM ι Val U E) [Fintype E] (P_E_cf : E → ℝ)
    (X : Set ι) (x : ∀ i, Val i) (u : U) (obs : (∀ i, Val i) → Prop)
    [DecidablePred obs] :
    discoLayer2Valuation M P_E_cf X x u obs =
      ∑ e_x ∈ Finset.univ.filter (fun e_x ↦ obs (M.counterfactualOutcome X x u e_x)),
        P_E_cf e_x := by rfl

/-- Individual-level counterfactual valuation across $k$ interventional worlds
$(X_r, x_r)_{r \in \mathrm{Fin}\;k}$ for unit $u \in U$ under joint counterfactual noise
distribution `P_cf`. -/
noncomputable def discoLayer3Valuation (M : DiscoSCM ι Val U E) [Fintype E] {k : ℕ}
    (P_cf : (Fin k → E) → ℝ) (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i) (u : U)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ e_vec ∈ Finset.univ.filter
    (fun e_vec ↦ obs (fun r ↦ M.counterfactualOutcome (X r) (x r) u (e_vec r))), P_cf e_vec

/-- Definitional unfolding of `discoLayer3Valuation`. -/
theorem discoLayer3Valuation_def (M : DiscoSCM ι Val U E) [Fintype E] {k : ℕ}
    (P_cf : (Fin k → E) → ℝ) (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i) (u : U)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer3Valuation M P_cf X x u obs =
      ∑ e_vec ∈ Finset.univ.filter
        (fun e_vec ↦ obs (fun r ↦ M.counterfactualOutcome (X r) (x r) u (e_vec r))),
        P_cf e_vec := by rfl

/-- Population-level associational valuation aggregating `discoLayer1Valuation` across unit
distribution `P_U`. -/
def discoPopLayer1Valuation (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    (P_U : U → ℝ) (P_E : E → ℝ) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ u : U, P_U u * discoLayer1Valuation M P_E u obs

/-- Definitional unfolding of `discoPopLayer1Valuation`. -/
theorem discoPopLayer1Valuation_def (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    (P_U : U → ℝ) (P_E : E → ℝ) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer1Valuation M P_U P_E obs =
      ∑ u : U, P_U u * discoLayer1Valuation M P_E u obs := by rfl

/-- Population-level interventional valuation aggregating `discoLayer2Valuation` across unit
distribution `P_U`. -/
noncomputable def discoPopLayer2Valuation (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    (P_U : U → ℝ) (P_E_cf : E → ℝ) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ u : U, P_U u * discoLayer2Valuation M P_E_cf X x u obs

/-- Definitional unfolding of `discoPopLayer2Valuation`. -/
theorem discoPopLayer2Valuation_def (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    (P_U : U → ℝ) (P_E_cf : E → ℝ) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer2Valuation M P_U P_E_cf X x obs =
      ∑ u : U, P_U u * discoLayer2Valuation M P_E_cf X x u obs := by rfl

/-- Population-level counterfactual valuation aggregating `discoLayer3Valuation` across unit
distribution `P_U`. -/
noncomputable def discoPopLayer3Valuation (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {k : ℕ} (P_U : U → ℝ) (P_cf : (Fin k → E) → ℝ) (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] : ℝ :=
  ∑ u : U, P_U u * discoLayer3Valuation M P_cf X x u obs

/-- Definitional unfolding of `discoPopLayer3Valuation`. -/
theorem discoPopLayer3Valuation_def (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {k : ℕ} (P_U : U → ℝ) (P_cf : (Fin k → E) → ℝ) (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer3Valuation M P_U P_cf X x obs =
      ∑ u : U, P_U u * discoLayer3Valuation M P_cf X x u obs := by rfl

end DiscoValuations

/-- Joint probability mass function on the factual-counterfactual sample space `U × (E × E)`
combining unit distribution `P_U` with joint factual-counterfactual noise distribution `P_noise`
(assuming $U$ is independent of the noise pair $(E, E(\mathbf{x}))$). -/
def discoJointPMF {U E : Type*} (P_U : U → ℝ) (P_noise : E × E → ℝ) (ω : U × (E × E)) : ℝ :=
  P_U ω.1 * P_noise ω.2

/-- Definitional unfolding of `discoJointPMF`. -/
theorem discoJointPMF_def {U E : Type*} (P_U : U → ℝ) (P_noise : E × E → ℝ) :
    discoJointPMF P_U P_noise = fun ω ↦ P_U ω.1 * P_noise ω.2 := by rfl

/-- Pointwise evaluation of `discoJointPMF`. -/
@[simp, grind =]
theorem discoJointPMF_apply {U E : Type*} (P_U : U → ℝ) (P_noise : E × E → ℝ)
    (ω : U × (E × E)) :
    discoJointPMF P_U P_noise ω = P_U ω.1 * P_noise ω.2 := by rfl

/-- Independence and identical marginal distribution of counterfactual noise
$\mathbf{E}(\mathbf{x})$ and factual noise $\mathbf{E}$:
$P_{\mathrm{noise}}(e, e_{\mathrm{cf}}) = P_E(e) P_E(e_{\mathrm{cf}})$ for all
$e, e_{\mathrm{cf}} \in E$. -/
def IsIndepCounterfactualNoise {E : Type*} (P_E : E → ℝ) (P_noise : E × E → ℝ) : Prop :=
  ∀ e e_cf, P_noise (e, e_cf) = P_E e * P_E e_cf

/-- Definitional unfolding of `IsIndepCounterfactualNoise`. -/
theorem isIndepCounterfactualNoise_def {E : Type*} (P_E : E → ℝ) (P_noise : E × E → ℝ) :
    IsIndepCounterfactualNoise P_E P_noise =
      (∀ e e_cf, P_noise (e, e_cf) = P_E e * P_E e_cf) := by rfl

/-- Pointwise factorization characterization of `IsIndepCounterfactualNoise`. -/
@[simp, grind =]
theorem isIndepCounterfactualNoise_iff {E : Type*} {P_E : E → ℝ} {P_noise : E × E → ℝ} :
    IsIndepCounterfactualNoise P_E P_noise ↔
      ∀ e e_cf, P_noise (e, e_cf) = P_E e * P_E e_cf := by rfl

/-- The product noise kernel `(p : E × E) ↦ P_E p.1 * P_E p.2` satisfies
`IsIndepCounterfactualNoise P_E`. -/
theorem isIndepCounterfactualNoise_prod {E : Type*} (P_E : E → ℝ) :
    IsIndepCounterfactualNoise P_E (fun p ↦ P_E p.1 * P_E p.2) :=
  isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl

/-- Product probability mass function $(u, (e, e_{\mathrm{cf}})) \mapsto P_U(u) P_E(e)
P_E(e_{\mathrm{cf}})$ on `U × (E × E)` when counterfactual and factual noises are independent
draws from `P_E`. -/
def discoProdPMF {U E : Type*} (P_U : U → ℝ) (P_E : E → ℝ) (ω : U × (E × E)) : ℝ :=
  P_U ω.1 * (P_E ω.2.1 * P_E ω.2.2)

/-- Definitional unfolding of `discoProdPMF`. -/
theorem discoProdPMF_def {U E : Type*} (P_U : U → ℝ) (P_E : E → ℝ) :
    discoProdPMF P_U P_E = fun ω ↦ P_U ω.1 * (P_E ω.2.1 * P_E ω.2.2) := by rfl

/-- Pointwise evaluation of `discoProdPMF`. -/
@[simp, grind =]
theorem discoProdPMF_apply {U E : Type*} (P_U : U → ℝ) (P_E : E → ℝ) (ω : U × (E × E)) :
    discoProdPMF P_U P_E ω = P_U ω.1 * (P_E ω.2.1 * P_E ω.2.2) := by rfl

/-- `discoProdPMF P_U P_E` equals `discoJointPMF` under the product noise kernel
`fun p ↦ P_E p.1 * P_E p.2`. -/
theorem discoProdPMF_eq_discoJointPMF {U E : Type*} (P_U : U → ℝ) (P_E : E → ℝ) :
    discoProdPMF P_U P_E = discoJointPMF P_U (fun p ↦ P_E p.1 * P_E p.2) := by rfl

/-- Discrete conditional independence of pre-treatment feature $X$ and treatment-outcome pair
$(T, Y)$ given the unit variable $U$:
$P(X = x, T = t, Y = y \mid U = u) = P(X = x \mid U = u) P(T = t, Y = y \mid U = u)$. -/
def IsFeatureCondIndepGivenUnit {Ω U χ τ α : Type*} [Fintype Ω] (P : Ω → ℝ)
    (U_var : Ω → U) (X_var : Ω → χ) (T_var : Ω → τ) (Y_var : Ω → α) : Prop :=
  ∀ u x t y,
    discreteCondProb P (fun ω ↦ X_var ω = x ∧ T_var ω = t ∧ Y_var ω = y)
        (fun ω ↦ U_var ω = u) =
      discreteCondProb P (fun ω ↦ X_var ω = x) (fun ω ↦ U_var ω = u) *
        discreteCondProb P (fun ω ↦ T_var ω = t ∧ Y_var ω = y) (fun ω ↦ U_var ω = u)

/-- Definitional unfolding of `IsFeatureCondIndepGivenUnit`. -/
theorem isFeatureCondIndepGivenUnit_def {Ω U χ τ α : Type*} [Fintype Ω] (P : Ω → ℝ)
    (U_var : Ω → U) (X_var : Ω → χ) (T_var : Ω → τ) (Y_var : Ω → α) :
    IsFeatureCondIndepGivenUnit P U_var X_var T_var Y_var =
      (∀ u x t y,
        discreteCondProb P (fun ω ↦ X_var ω = x ∧ T_var ω = t ∧ Y_var ω = y)
            (fun ω ↦ U_var ω = u) =
          discreteCondProb P (fun ω ↦ X_var ω = x) (fun ω ↦ U_var ω = u) *
            discreteCondProb P (fun ω ↦ T_var ω = t ∧ Y_var ω = y)
              (fun ω ↦ U_var ω = u)) := by rfl

/-- Pointwise factorization characterization of `IsFeatureCondIndepGivenUnit`. -/
@[simp, grind =]
theorem isFeatureCondIndepGivenUnit_iff {Ω U χ τ α : Type*} [Fintype Ω] {P : Ω → ℝ}
    {U_var : Ω → U} {X_var : Ω → χ} {T_var : Ω → τ} {Y_var : Ω → α} :
    IsFeatureCondIndepGivenUnit P U_var X_var T_var Y_var ↔
      ∀ u x t y,
        discreteCondProb P (fun ω ↦ X_var ω = x ∧ T_var ω = t ∧ Y_var ω = y)
            (fun ω ↦ U_var ω = u) =
          discreteCondProb P (fun ω ↦ X_var ω = x) (fun ω ↦ U_var ω = u) *
            discreteCondProb P (fun ω ↦ T_var ω = t ∧ Y_var ω = y)
              (fun ω ↦ U_var ω = u) := by rfl

end

end Papers.arxiv_2401_15911
