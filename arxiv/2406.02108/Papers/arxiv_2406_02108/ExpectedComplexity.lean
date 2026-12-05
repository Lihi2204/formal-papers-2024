module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reijo Jaakkola, Antti Kuusisto, Miikka
   Vilander, "Description Complexity of Unary Structures in First-Order Logic with Links to
   Entropy", arXiv:2406.02108v1, https://arxiv.org/abs/2406.02108v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02108.UpperBoundsMain
public import Papers.arxiv_2406_02108.FormulaSizeGame
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.Probability.Distributions.Binomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Expected Description Complexity of Random Unary Structures

Formalizes Section 5 (`sec:expected-description-complexity`) of Jaakkola, Kuusisto, and Vilander,
*Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*
(`arXiv:2406.02108`), proving that the expected first-order description complexity of a uniform
random `τ`-structure of size `n` satisfies `𝔼_n[C] ~ 3n / 2^|τ|`.

## Main declarations

- `expectedDescriptionComplexity`, `expectedDescriptionComplexity_eq_add_split`: average
  description complexity `𝔼_n[C]` over all `2^(|τ|n)` unary `τ`-models of size `n` and its
  balanced/unbalanced decomposition.
- `uniformModelProb`, `unaryTypeProb`, `card_unaryModel_typeCount_eq`,
  `uniformModelProb_typeCount_eq_binomial`: uniform probability on `UnaryModel τ n` and exact
  identification of the marginal law of `typeCount M π` with `Bin(n, 2^(-|τ|))`.
- `integral_sum_bernoulli_eq`, `multiplicative_chernoff_two_sided_of_iIndepFun`,
  `binomial_two_sided_chernoff`, `binomial_two_sided_chernoff_of_nonneg`,
  `uniformModelProb_typeCount_dev_le`, `card_filter_typeCount_dev_le`: two-sided multiplicative
  Chernoff bounds for independent Bernoulli sums, binomial laws, and unary-type counts.
- `chernoffRadius`, `balancedRadius`, `isLittleO_chernoffRadius`, `isLittleO_balancedRadius`,
  `IsBalancedAt`, `prob_balanced_ge`, `prob_balanced_chernoffRadius_ge`, `tendsto_prob_balanced`:
  explicit `o(n)` balancedness radii and high-probability concentration (`≥ 1 - 2^(|τ|+1)/n`) of
  random unary structures.
- `balanced_descriptionComplexity_le`, `balanced_descriptionComplexity_ge`,
  `unbalanced_expectedComplexity_le`, `expectedDescriptionComplexity_isEquivalent`: pointwise
  bounds on balanced and unbalanced models and the main asymptotic equivalence
  `𝔼_n[C] ~ 3n / 2^|τ|`.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 5 (`sec:expected-description-complexity`):
  - Expected description complexity `𝔼_n[C]`: `expectedDescriptionComplexity`.
  - Proposition `prop:chernoff-bound`: `integral_sum_bernoulli_eq`,
    `multiplicative_chernoff_two_sided_of_iIndepFun`, `binomial_two_sided_chernoff`.
  - Lemma `lemma:random-model-is-balanced`: `balancedRadius`, `isLittleO_balancedRadius`,
    `IsBalancedAt`, `prob_balanced_ge`, `chernoffRadius`, `prob_balanced_chernoffRadius_ge`.
  - Main theorem (`𝔼_n[C] ~ 3n / 2^|τ|`): `expectedDescriptionComplexity_isEquivalent`.

## Formalization notes

- In the proof of Lemma `lemma:random-model-is-balanced` (`uusi_arxiv.tex`), setting
  `δ(n) := √(3 ln(n) / (2^|τ| n))` gives `δ(n)^2 μ / 3 = ln(n) / 2^(2|τ|)` rather than `ln(n)`
  for `μ = n / 2^|τ|`; the intended scaling is `δ(n) = √(3 · 2^|τ| · ln(n) / n)`, which gives
  `δ(n) μ = √(3 n ln(n) / 2^|τ|) = o(n)` (`chernoffRadius`) and satisfies `δ(n) < 1` whenever
  `3 · 2^|τ| · ln(n) < n` (`prob_balanced_chernoffRadius_ge`). Adding `(2 / 3) * ln(n)` yields an
  explicit `o(n)` radius (`balancedRadius`) for which the exact bound `1 - 2^(|τ|+1)/n` holds
  uniformly for all `n ≥ 1` via the unrestricted upper-tail Chernoff bound (`prob_balanced_ge`);
  `literalScaling_counterexample_random_model_is_balanced` gives a concrete counterexample on
  `UnaryModel Bool 4` to the unscaled `δ(n)` bound.
- The main asymptotic equivalence `𝔼_n[C] ~ 3n / 2^|τ|` requires `[Nonempty τ]` (matching the
  paper's convention `|τ| ≥ 1`): for `τ = Empty`, there is a unique `τ`-model of size `n` and
  `𝔼_n[C] = 2`, whereas `3n / 2^0 = 3n`.
-/

public section

namespace Papers.arxiv_2406_02108

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory unitInterval Topology

noncomputable section

section ExpectedComplexityDefs

/-- Expected description complexity `𝔼_n[C] = (1 / 2^(|τ| n)) ∑_M C(M)` of a uniformly random
unary `τ`-model of size `n`. -/
def expectedDescriptionComplexity (τ : Type*) [Fintype τ] (n : ℕ) : ℝ :=
  (∑ M : UnaryModel τ n, (descriptionComplexity M : ℝ)) / (2 : ℝ) ^ (Fintype.card τ * n)

/-- Definitional unfolding of `expectedDescriptionComplexity`. -/
lemma expectedDescriptionComplexity_def (τ : Type*) [Fintype τ] (n : ℕ) :
    expectedDescriptionComplexity τ n =
      (∑ M : UnaryModel τ n, (descriptionComplexity M : ℝ)) /
        (2 : ℝ) ^ (Fintype.card τ * n) := by
  rw [expectedDescriptionComplexity]

/-- Decomposition of `𝔼_n[C]` into the contributions of models satisfying `P` and `¬ P`. -/
theorem expectedDescriptionComplexity_eq_add_split {τ : Type*} [Fintype τ] {n : ℕ}
    (P : UnaryModel τ n → Prop) [DecidablePred P] :
    expectedDescriptionComplexity τ n =
      (∑ M ∈ Finset.univ.filter P, (descriptionComplexity M : ℝ)) /
          (2 : ℝ) ^ (Fintype.card τ * n) +
        (∑ M ∈ Finset.univ.filter (fun M ↦ ¬ P M), (descriptionComplexity M : ℝ)) /
          (2 : ℝ) ^ (Fintype.card τ * n) := by
  rw [expectedDescriptionComplexity_def, ← add_div,
    Finset.sum_filter_add_sum_filter_not Finset.univ P]

/-- Uniform probability of a property `P` on `UnaryModel τ n` (total `2^(|τ| n)` models). -/
def uniformModelProb {τ : Type*} [Fintype τ] {n : ℕ} (P : UnaryModel τ n → Prop) : ℝ :=
  (Nat.card {M : UnaryModel τ n // P M} : ℝ) / (2 : ℝ) ^ (Fintype.card τ * n)

/-- Definitional unfolding of `uniformModelProb`. -/
lemma uniformModelProb_def {τ : Type*} [Fintype τ] {n : ℕ} (P : UnaryModel τ n → Prop) :
    uniformModelProb P =
      (Nat.card {M : UnaryModel τ n // P M} : ℝ) / (2 : ℝ) ^ (Fintype.card τ * n) := by
  rw [uniformModelProb]

/-- Filter-cardinality formula for `uniformModelProb` under any `DecidablePred` instance. -/
theorem uniformModelProb_eq_card_filter {τ : Type*} [Fintype τ] {n : ℕ}
    (P : UnaryModel τ n → Prop) [DecidablePred P] :
    uniformModelProb P =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ (Fintype.card τ * n) := by
  rw [uniformModelProb_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `uniformModelProb P` is always nonnegative. -/
theorem uniformModelProb_nonneg {τ : Type*} [Fintype τ] {n : ℕ}
    (P : UnaryModel τ n → Prop) : 0 ≤ uniformModelProb P := by
  rw [uniformModelProb_def]
  positivity

/-- `uniformModelProb P` is at most `1`. -/
theorem uniformModelProb_le_one {τ : Type*} [Fintype τ] {n : ℕ}
    (P : UnaryModel τ n → Prop) : uniformModelProb P ≤ 1 := by
  classical
  rw [uniformModelProb_eq_card_filter]
  have hcard : (Finset.univ.filter P).card ≤ 2 ^ (Fintype.card τ * n) := by
    calc (Finset.univ.filter P).card
        ≤ (Finset.univ : Finset (UnaryModel τ n)).card := Finset.card_filter_le _ _
      _ = 2 ^ (Fintype.card τ * n) := by rw [Finset.card_univ, card_unaryModel]
  have hcardR : ((Finset.univ.filter P).card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card τ * n) := by
    exact_mod_cast hcard
  exact div_le_one_of_le₀ hcardR (by positivity)

/-- Complement law `Pr[¬ P] = 1 - Pr[P]` for uniform random unary models. -/
theorem uniformModelProb_compl {τ : Type*} [Fintype τ] {n : ℕ}
    (P : UnaryModel τ n → Prop) :
    uniformModelProb (fun M ↦ ¬ P M) = 1 - uniformModelProb P := by
  classical
  rw [uniformModelProb_eq_card_filter, uniformModelProb_eq_card_filter]
  have hsum_nat : (Finset.univ.filter P).card + (Finset.univ.filter (fun M ↦ ¬ P M)).card =
      2 ^ (Fintype.card τ * n) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (UnaryModel τ n)) P (fun _ ↦ (1 : ℕ))
    simpa [card_unaryModel] using h
  have hsum : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter (fun M ↦ ¬ P M)).card : ℝ) = (2 : ℝ) ^ (Fintype.card τ * n) := by
    exact_mod_cast hsum_nat
  have hden : ((2 : ℝ) ^ (Fintype.card τ * n)) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- Monotonicity of `uniformModelProb`. -/
theorem uniformModelProb_mono {τ : Type*} [Fintype τ] {n : ℕ}
    {P Q : UnaryModel τ n → Prop} (h : ∀ M, P M → Q M) :
    uniformModelProb P ≤ uniformModelProb Q := by
  classical
  rw [uniformModelProb_eq_card_filter, uniformModelProb_eq_card_filter]
  gcongr with M
  exact h M

/-- Finite union bound for `uniformModelProb`. -/
theorem uniformModelProb_exists_le_sum {τ ι : Type*} [Fintype τ] [Fintype ι] {n : ℕ}
    (P : ι → UnaryModel τ n → Prop) :
    uniformModelProb (fun M ↦ ∃ i : ι, P i M) ≤ ∑ i : ι, uniformModelProb (P i) := by
  classical
  simp_rw [uniformModelProb_eq_card_filter]
  rw [← Finset.sum_div]
  gcongr
  have hsub : Finset.univ.filter (fun M : UnaryModel τ n ↦ ∃ i : ι, P i M) ⊆
      Finset.univ.biUnion (fun i : ι ↦ Finset.univ.filter (P i)) := fun M hM ↦ by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hM).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨Finset.mem_univ M, hi⟩⟩
  have hcard : (Finset.univ.filter (fun M : UnaryModel τ n ↦ ∃ i : ι, P i M)).card ≤
      ∑ i : ι, (Finset.univ.filter (P i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

end ExpectedComplexityDefs

section ChernoffBounds

/-- Expectation of a sum of `n` independent `Ber(p)` random variables equals `p * n`. -/
theorem integral_sum_bernoulli_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {X : Fin n → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_law : ∀ i, ProbabilityTheory.HasLaw (X i) Ber((1 : ℕ), 0, p) P) :
    ∫ ω, ((∑ i : Fin n, X i ω : ℕ) : ℝ) ∂P = (p : ℝ) * n := by
  have hbin : ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) Bin(n, p) P := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli h_indep h_law
  have hcast : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial (hcast.fun_comp hbin)

private lemma set_abs_ge_subset_union {Ω : Type*} (X : Ω → ℕ) (μ δ : ℝ) :
    {ω | δ * μ ≤ |(X ω : ℝ) - μ|} ⊆
      {ω | (1 + δ) * μ ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (1 - δ) * μ} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  rcases le_abs.1 hω with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Two-sided multiplicative Chernoff bound (`δ ∈ [0, 1]`) for any random variable with law
`Bin(n, p)`. -/
theorem measureReal_abs_sub_ge_le_exp_div_three_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : ProbabilityTheory.HasLaw X Bin(n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * ((p : ℝ) * n) ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-(δ ^ 2 * ((p : ℝ) * n)) / 3) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set μ : ℝ := (p : ℝ) * n
  have hμ0 : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hhi := ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    hX hδ0 hδ1
  have hlo := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ0
  have hexp_le : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (-μ * δ ^ 2 / 3) := by
    refine Real.exp_le_exp.2 ?_
    have hnn : 0 ≤ μ * δ ^ 2 := mul_nonneg hμ0 (sq_nonneg δ)
    linarith
  have hcomm : -μ * δ ^ 2 / 3 = -(δ ^ 2 * μ) / 3 := by ring
  calc P.real {ω | δ * μ ≤ |(X ω : ℝ) - μ|}
      ≤ P.real ({ω | (1 + δ) * μ ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (1 - δ) * μ}) :=
        measureReal_mono (set_abs_ge_subset_union X μ δ)
    _ ≤ P.real {ω | (1 + δ) * μ ≤ (X ω : ℝ)} + P.real {ω | (X ω : ℝ) ≤ (1 - δ) * μ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-μ * δ ^ 2 / 3) + Real.exp (-μ * δ ^ 2 / 2) := add_le_add hhi hlo
    _ ≤ Real.exp (-μ * δ ^ 2 / 3) + Real.exp (-μ * δ ^ 2 / 3) := add_le_add le_rfl hexp_le
    _ = 2 * Real.exp (-(δ ^ 2 * μ) / 3) := by rw [hcomm, two_mul]

/-- Multiplicative Chernoff bound (`prop:chernoff-bound`): for `n` independent `0`-`1` Bernoulli
random variables with success probability `p`, mean `μ = p * n`, and `0 ≤ δ < 1`,
`Pr[|∑ X_i - μ| ≥ δ μ] ≤ 2 exp (-δ^2 μ / 3)`. -/
theorem multiplicative_chernoff_two_sided_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {p : unitInterval} {X : Fin n → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_law : ∀ i, ProbabilityTheory.HasLaw (X i) Ber((1 : ℕ), 0, p) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | δ * ((p : ℝ) * n) ≤ |((∑ i : Fin n, X i ω : ℕ) : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-(δ ^ 2 * ((p : ℝ) * n)) / 3) := by
  have hbin : ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) Bin(n, p) P := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli h_indep h_law
  exact measureReal_abs_sub_ge_le_exp_div_three_of_hasLaw_binomial hbin hδ0 hδ1.le

/-- Two-sided multiplicative Chernoff bound (`δ ∈ [0, 1]`) directly on `Bin(n, p)`. -/
theorem binomial_two_sided_chernoff (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bin(n, p).real {k : ℕ | δ * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-(δ ^ 2 * ((p : ℝ) * n)) / 3) :=
  measureReal_abs_sub_ge_le_exp_div_three_of_hasLaw_binomial HasLaw.id hδ0 hδ1

/-- Unrestricted two-sided multiplicative Chernoff bound (`0 ≤ δ`) directly on `Bin(n, p)`,
combining the Bennett/Bernstein rational upper tail with the quadratic lower tail. -/
theorem binomial_two_sided_chernoff_of_nonneg (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | δ * ((p : ℝ) * n) ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  set μ : ℝ := (p : ℝ) * n
  have hμ0 : 0 ≤ μ := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hhi := ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp n p hδ0
  have hlo := ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp n p hδ0
  have hexp_le : Real.exp (-μ * δ ^ 2 / 2) ≤ Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) := by
    refine Real.exp_le_exp.2 ?_
    have hdiv : μ * δ ^ 2 / (2 + 2 * δ / 3) ≤ μ * δ ^ 2 / 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hμ0 (sq_nonneg δ)) zero_lt_two (by linarith)
    have h1 : -(μ * δ ^ 2 / 2) = -μ * δ ^ 2 / 2 := by ring
    have h2 : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
    linarith
  calc Bin(n, p).real {k : ℕ | δ * μ ≤ |(k : ℝ) - μ|}
      ≤ Bin(n, p).real ({k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ}) :=
        measureReal_mono (set_abs_ge_subset_union id μ δ)
    _ ≤ Bin(n, p).real {k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} +
          Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) + Real.exp (-μ * δ ^ 2 / 2) :=
        add_le_add hhi hlo
    _ ≤ Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) + Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) :=
        add_le_add le_rfl hexp_le
    _ = 2 * Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) := (two_mul _).symm

end ChernoffBounds

section TypeCountDistribution

/-- Uniform probability `2^(-|τ|)` that a random element realizes a fixed unary `τ`-type. -/
def unaryTypeProb (τ : Type*) [Fintype τ] : unitInterval :=
  ⟨((2 : ℝ) ^ Fintype.card τ)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

@[simp]
lemma coe_unaryTypeProb (τ : Type*) [Fintype τ] :
    (unaryTypeProb τ : ℝ) = ((2 : ℝ) ^ Fintype.card τ)⁻¹ := by
  rw [unaryTypeProb]

private lemma unaryTypeProb_mul_eq_div (τ : Type*) [Fintype τ] (n : ℕ) :
    (unaryTypeProb τ : ℝ) * (n : ℝ) = (n : ℝ) / (2 : ℝ) ^ Fintype.card τ := by
  rw [coe_unaryTypeProb, inv_mul_eq_div]

private lemma modelOfTypeAssignment_typeOf {τ : Type*} [Fintype τ] {n : ℕ}
    (M : UnaryModel τ n) : modelOfTypeAssignment (typeOf M) = M := by
  ext P a
  simp [holds_modelOfTypeAssignment, mem_typeOf_iff]

/-- Exact count of `UnaryModel τ n` having exactly `k` elements of type `π`. -/
theorem card_unaryModel_typeCount_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (π : UnaryType τ) (k : ℕ) :
    Fintype.card {M : UnaryModel τ n // typeCount M π = k} =
      n.choose k * (2 ^ Fintype.card τ - 1) ^ (n - k) := by
  classical
  let eModel : {M : UnaryModel τ n // typeCount M π = k} ≃
      {f : Fin n → UnaryType τ // (Finset.univ.filter fun a : Fin n ↦ f a = π).card = k} :=
    { toFun := fun ⟨M, hM⟩ ↦ ⟨typeOf M, by rw [← typeCount_def]; exact hM⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨modelOfTypeAssignment f, by
        rw [typeCount_modelOfTypeAssignment]; exact hf⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (modelOfTypeAssignment_typeOf M)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun a ↦ typeOf_modelOfTypeAssignment f a) }
  rw [Fintype.card_congr eModel, Fintype.card_subtype]
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun f : Fin n → UnaryType τ ↦ Finset.univ.filter fun a ↦ f a = π)
    (s := Finset.univ.filter fun f : Fin n → UnaryType τ ↦
      (Finset.univ.filter fun a ↦ f a = π).card = k)
    (t := S)
    (fun f hf ↦ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hf).2⟩)
  rw [hfib]
  have hcard_ne : Fintype.card {π' : UnaryType τ // π' ≠ π} = 2 ^ Fintype.card τ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_subtype_eq]
  have hterm : ∀ A ∈ S,
      (Finset.filter (fun f : Fin n → UnaryType τ ↦
        (Finset.univ.filter fun a ↦ f a = π) = A)
        (Finset.univ.filter fun f : Fin n → UnaryType τ ↦
          (Finset.univ.filter fun a ↦ f a = π).card = k)).card =
        (2 ^ Fintype.card τ - 1) ^ (n - k) := fun A hA ↦ by
    have hA_card : A.card = k := (Finset.mem_powersetCard.1 hA).2
    have hfilt_eq : Finset.filter (fun f : Fin n → UnaryType τ ↦
          (Finset.univ.filter fun a ↦ f a = π) = A)
        (Finset.univ.filter fun f : Fin n → UnaryType τ ↦
          (Finset.univ.filter fun a ↦ f a = π).card = k) =
        Finset.univ.filter (fun f : Fin n → UnaryType τ ↦
          (Finset.univ.filter fun a ↦ f a = π) = A) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hA_card, h⟩⟩
    rw [hfilt_eq, ← Fintype.card_subtype]
    let eA : {f : Fin n → UnaryType τ // (Finset.univ.filter fun a ↦ f a = π) = A} ≃
        ({a : Fin n // a ∉ A} → {π' : UnaryType τ // π' ≠ π}) :=
      { toFun := fun ⟨f, hf⟩ ⟨a, ha⟩ ↦
          ⟨f a, fun hEq ↦ ha (hf ▸ Finset.mem_filter.2 ⟨Finset.mem_univ a, hEq⟩)⟩
        invFun := fun g ↦
          ⟨fun a ↦ if ha : a ∈ A then π else (g ⟨a, ha⟩).1, by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ha : a ∈ A <;> simp [ha, (g ⟨a, _⟩).2]⟩
        left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun a ↦ by
          by_cases ha : a ∈ A
          · have hmem : a ∈ Finset.univ.filter (fun b : Fin n ↦ f b = π) := hf.symm ▸ ha
            simp [ha, (Finset.mem_filter.1 hmem).2]
          · simp [ha]
        right_inv := fun g ↦ funext fun ⟨a, ha⟩ ↦ by ext; simp [ha] }
    have hcard_compl : Fintype.card {a : Fin n // a ∉ A} = n - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hA_card]
    rw [Fintype.card_congr eA, Fintype.card_fun, hcard_ne, hcard_compl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact point-mass agreement between `typeCount M π` under uniform `UnaryModel τ n` and
`Bin(n, 2^(-|τ|))`. -/
theorem uniformModelProb_typeCount_eq_binomial_singleton {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (π : UnaryType τ) (k : ℕ) :
    uniformModelProb (fun M : UnaryModel τ n ↦ typeCount M π = k) =
      Bin(n, unaryTypeProb τ).real {k} := by
  rw [uniformModelProb_def, Nat.card_eq_fintype_card, card_unaryModel_typeCount_eq,
    ProbabilityTheory.binomial_real_singleton, coe_unaryTypeProb]
  by_cases hk : k ≤ n
  · have ht_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card τ := by positivity
    have hpow_ge : 1 ≤ 2 ^ Fintype.card τ := Nat.one_le_pow _ _ (by omega)
    have hsub_cast : ((2 ^ Fintype.card τ - 1 : ℕ) : ℝ) = (2 : ℝ) ^ Fintype.card τ - 1 := by
      rw [Nat.cast_sub hpow_ge]; simp
    have h1sub : 1 - ((2 : ℝ) ^ Fintype.card τ)⁻¹ =
        ((2 : ℝ) ^ Fintype.card τ - 1) / (2 : ℝ) ^ Fintype.card τ := by
      field_simp [ht_pos.ne']
    have hden : (2 : ℝ) ^ (Fintype.card τ * n) =
        ((2 : ℝ) ^ Fintype.card τ) ^ k * ((2 : ℝ) ^ Fintype.card τ) ^ (n - k) := by
      rw [pow_mul, ← pow_add, Nat.add_sub_of_le hk]
    rw [Nat.cast_mul, Nat.cast_pow, hsub_cast, h1sub, hden, inv_pow, div_pow]
    field_simp [ht_pos.ne']
  · have hchoose : n.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    simp [hchoose]

/-- For every event `Q : ℕ → Prop`, the uniform probability that `Q (typeCount M π)` holds equals
the binomial probability `Bin(n, 2^(-|τ|)).real {k | Q k}`. -/
theorem uniformModelProb_typeCount_eq_binomial {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (π : UnaryType τ) (Q : ℕ → Prop) :
    uniformModelProb (fun M : UnaryModel τ n ↦ Q (typeCount M π)) =
      Bin(n, unaryTypeProb τ).real {k : ℕ | Q k} := by
  classical
  let s : Finset ℕ := (Finset.range (n + 1)).filter Q
  have hLHS : uniformModelProb (fun M : UnaryModel τ n ↦ Q (typeCount M π)) =
      ∑ k ∈ s, uniformModelProb (fun M : UnaryModel τ n ↦ typeCount M π = k) := by
    simp_rw [uniformModelProb_eq_card_filter]
    rw [← Finset.sum_div]
    congr 1
    have hpart : (Finset.univ.filter fun M : UnaryModel τ n ↦ Q (typeCount M π)).card =
        ∑ k ∈ s, (Finset.univ.filter fun M : UnaryModel τ n ↦ typeCount M π = k).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun M : UnaryModel τ n ↦ typeCount M π)
        (s := Finset.univ.filter fun M : UnaryModel τ n ↦ Q (typeCount M π))
        (t := s) (fun M hM ↦ Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (typeCount_le M π)),
            (Finset.mem_filter.1 hM).2⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkQ : Q k := (Finset.mem_filter.1 hk).2
      congr 1
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hkQ, h⟩⟩
    exact_mod_cast hpart
  have hRHS : Bin(n, unaryTypeProb τ).real {k : ℕ | Q k} =
      ∑ k ∈ s, Bin(n, unaryTypeProb τ).real {k} := by
    have hdisj : (↑s : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne
    have hsum_union : Bin(n, unaryTypeProb τ).real (⋃ k ∈ s, ({k} : Set ℕ)) =
        ∑ k ∈ s, Bin(n, unaryTypeProb τ).real {k} :=
      measureReal_biUnion_finset hdisj fun k _ ↦ measurableSet_singleton k
    rw [← hsum_union]
    have hae : ∀ᵐ k ∂Bin(n, unaryTypeProb τ), k ≤ n :=
      ProbabilityTheory.ae_le_of_hasLaw_binomial HasLaw.id
    refine measureReal_congr ?_
    filter_upwards [hae] with k hk
    simp [s, hk]
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun k _ ↦ uniformModelProb_typeCount_eq_binomial_singleton π k

/-- Two-sided multiplicative Chernoff bound (`δ ∈ [0, 1]`) for `typeCount M π` under the uniform
distribution on `UnaryModel τ n`. -/
theorem uniformModelProb_typeCount_dev_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (π : UnaryType τ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    uniformModelProb
        (fun M : UnaryModel τ n ↦
          δ * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) ≤
            |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ|) ≤
      2 * Real.exp (-(δ ^ 2 * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ)) / 3) := by
  rw [uniformModelProb_typeCount_eq_binomial π
    (fun k : ℕ ↦ δ * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) ≤
      |(k : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ|)]
  have h := binomial_two_sided_chernoff n (unaryTypeProb τ) hδ0 hδ1
  rwa [unaryTypeProb_mul_eq_div] at h

/-- Filtered-cardinality form of the two-sided multiplicative Chernoff bound (`δ ∈ [0, 1]`) for
`typeCount M π` on `UnaryModel τ n`. -/
theorem card_filter_typeCount_dev_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (π : UnaryType τ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    [DecidablePred fun M : UnaryModel τ n ↦
      δ * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) ≤
        |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ|] :
    ((Finset.univ.filter fun M : UnaryModel τ n ↦
        δ * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) ≤
          |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ|).card : ℝ) ≤
      2 * Real.exp (-(δ ^ 2 * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ)) / 3) *
        (2 : ℝ) ^ (Fintype.card τ * n) := by
  have h := uniformModelProb_typeCount_dev_le (n := n) π hδ0 hδ1
  rw [uniformModelProb_eq_card_filter] at h
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card τ * n))).1 h

/-- Unrestricted two-sided multiplicative Chernoff bound (`0 ≤ δ`) for `typeCount M π` under the
uniform distribution on `UnaryModel τ n`. -/
theorem uniformModelProb_typeCount_dev_le_of_nonneg {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (π : UnaryType τ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    uniformModelProb
        (fun M : UnaryModel τ n ↦
          δ * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) ≤
            |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ|) ≤
      2 * Real.exp (-((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  rw [uniformModelProb_typeCount_eq_binomial π
    (fun k : ℕ ↦ δ * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ) ≤
      |(k : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ|)]
  have h := binomial_two_sided_chernoff_of_nonneg n (unaryTypeProb τ) hδ0
  rwa [unaryTypeProb_mul_eq_div] at h

end TypeCountDistribution

section BalancedModels

/-- Pure Chernoff deviation radius `√(3 n log n / 2^|τ|)` corresponding to
`δ(n) = √(3 · 2^|τ| · log n / n)`. -/
def chernoffRadius (τ : Type*) [Fintype τ] (n : ℕ) : ℝ :=
  Real.sqrt (3 * (n : ℝ) * Real.log n / (2 : ℝ) ^ Fintype.card τ)

/-- Definitional unfolding of `chernoffRadius`. -/
lemma chernoffRadius_def (τ : Type*) [Fintype τ] (n : ℕ) :
    chernoffRadius τ n = Real.sqrt (3 * (n : ℝ) * Real.log n / (2 : ℝ) ^ Fintype.card τ) := by
  rw [chernoffRadius]

/-- Explicit `o(n)` deviation radius `√(3 n log n / 2^|τ|) + (2 / 3) log n` for which the
Chernoff concentration bound `1 - 2^(|τ|+1)/n` holds uniformly for all `n ≥ 1`. -/
def balancedRadius (τ : Type*) [Fintype τ] (n : ℕ) : ℝ :=
  Real.sqrt (3 * (n : ℝ) * Real.log n / (2 : ℝ) ^ Fintype.card τ) + (2 / 3 : ℝ) * Real.log n

/-- Definitional unfolding of `balancedRadius`. -/
lemma balancedRadius_def (τ : Type*) [Fintype τ] (n : ℕ) :
    balancedRadius τ n =
      Real.sqrt (3 * (n : ℝ) * Real.log n / (2 : ℝ) ^ Fintype.card τ) +
        (2 / 3 : ℝ) * Real.log n := by
  rw [balancedRadius]

/-- `balancedRadius τ n` is nonnegative for every `n ≥ 1`. -/
theorem balancedRadius_nonneg (τ : Type*) [Fintype τ] {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ balancedRadius τ n := by
  rw [balancedRadius_def]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  positivity

private lemma isLittleO_log_nat :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine h.congr (fun _ ↦ rfl) fun n ↦ ?_
  simp [Real.rpow_one]

/-- `chernoffRadius τ n = o(n)` as `n → ∞`. -/
theorem isLittleO_chernoffRadius (τ : Type*) [Fintype τ] :
    chernoffRadius τ =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  set t : ℝ := (2 : ℝ) ^ Fintype.card τ
  have ht_pos : 0 < t := by positivity
  have hdiv_zero : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) :=
    isLittleO_log_nat.tendsto_div_nhds_zero
  have hscaled : Filter.Tendsto (fun n : ℕ ↦ (3 / t) * (Real.log (n : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using hdiv_zero.const_mul (3 / t)
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt ((3 / t) * (Real.log (n : ℝ) / (n : ℝ))))
      Filter.atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hscaled
    simpa [Function.comp_def, Real.sqrt_zero] using hcomp
  have heq : (fun n : ℕ ↦ Real.sqrt ((3 / t) * (Real.log (n : ℝ) / (n : ℝ)))) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ chernoffRadius τ n / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    rw [chernoffRadius_def]
    have hnum_nn : 0 ≤ (3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) / t := by positivity
    calc Real.sqrt ((3 / t) * (Real.log (n : ℝ) / (n : ℝ)))
        = Real.sqrt (((3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) / t) / ((n : ℝ) ^ 2)) := by
          congr 1; field_simp [ht_pos.ne', hn_pos.ne']
      _ = Real.sqrt ((3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) / t) / Real.sqrt ((n : ℝ) ^ 2) :=
          Real.sqrt_div hnum_nn _
      _ = Real.sqrt ((3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) / (2 : ℝ) ^ Fintype.card τ) / (n : ℝ) :=
          by rw [Real.sqrt_sq hn_pos.le]
  exact Asymptotics.isLittleO_iff_tendsto'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0; exact absurd h0 (by positivity))
    |>.2 (hsqrt.congr' heq)

/-- `balancedRadius τ n = o(n)` as `n → ∞`. -/
theorem isLittleO_balancedRadius (τ : Type*) [Fintype τ] :
    balancedRadius τ =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hsum : (fun n : ℕ ↦ chernoffRadius τ n + (2 / 3 : ℝ) * Real.log (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
    (isLittleO_chernoffRadius τ).add (isLittleO_log_nat.const_mul_left (2 / 3 : ℝ))
  exact hsum.congr (fun n ↦ (balancedRadius_def τ n).symm) (fun _ ↦ rfl)

/-- A unary `τ`-model `M` of size `n` is balanced at radius `r` if every type count lies within
strict distance `r` of its mean `n / 2^|τ|`. -/
def IsBalancedAt {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (r : ℝ) (M : UnaryModel τ n) : Prop :=
  ∀ π : UnaryType τ, |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ| < r

/-- Definitional unfolding of `IsBalancedAt`. -/
lemma isBalancedAt_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (r : ℝ) (M : UnaryModel τ n) :
    IsBalancedAt r M ↔
      ∀ π : UnaryType τ, |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ| < r :=
  Iff.rfl

private lemma not_isBalancedAt_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (r : ℝ) (M : UnaryModel τ n) :
    ¬ IsBalancedAt r M ↔
      ∃ π : UnaryType τ, r ≤ |(typeCount M π : ℝ) - (n : ℝ) / (2 : ℝ) ^ Fintype.card τ| := by
  rw [isBalancedAt_def]
  push Not
  rfl

/-- Lemma `lemma:random-model-is-balanced`: for every `n ≥ 1`, a uniform random `τ`-model of size
`n` is balanced at radius `balancedRadius τ n = o(n)` with probability at least
`1 - 2^(|τ| + 1) / n`. -/
theorem prob_balanced_ge {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (hn : 1 ≤ n) :
    1 - (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) ≤
      uniformModelProb (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M) := by
  set t : ℝ := (2 : ℝ) ^ Fintype.card τ
  have ht_pos : 0 < t := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set μ : ℝ := (n : ℝ) / t
  have hμ_pos : 0 < μ := div_pos hn_pos ht_pos
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set a : ℝ := t * Real.log (n : ℝ) / (n : ℝ)
  have ha0 : 0 ≤ a := by positivity
  set δ : ℝ := Real.sqrt (3 * a) + (2 / 3 : ℝ) * a
  have hδ0 : 0 ≤ δ := by positivity
  have hδμ : δ * μ = balancedRadius τ n := by
    rw [balancedRadius_def]
    have hmul1 : Real.sqrt (3 * a) * μ = Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ) / t) := by
      rw [← Real.sqrt_sq hμ_pos.le, ← Real.sqrt_mul (by positivity : 0 ≤ 3 * a)]
      congr 1
      dsimp only [a, μ]
      field_simp [ht_pos.ne', hn_pos.ne']
    have hmul2 : (2 / 3 : ℝ) * a * μ = (2 / 3 : ℝ) * Real.log (n : ℝ) := by
      dsimp only [a, μ]
      field_simp [ht_pos.ne', hn_pos.ne']
    calc δ * μ = Real.sqrt (3 * a) * μ + (2 / 3 : ℝ) * a * μ := by dsimp only [δ]; ring
      _ = Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ) / t) + (2 / 3 : ℝ) * Real.log (n : ℝ) := by
        rw [hmul1, hmul2]
  have hrate : Real.log (n : ℝ) ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) := by
    have hden_pos : 0 < 2 + 2 * δ / 3 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hsq : Real.sqrt (3 * a) ^ 2 = 3 * a := Real.sq_sqrt (by positivity)
    have hsqrt_nn : 0 ≤ Real.sqrt (3 * a) := Real.sqrt_nonneg _
    have hquad : 2 * a + (2 / 3 : ℝ) * a * δ ≤ δ ^ 2 := by
      have hdiff : δ ^ 2 - (2 / 3 : ℝ) * a * δ =
          Real.sqrt (3 * a) ^ 2 + (2 / 3 : ℝ) * a * Real.sqrt (3 * a) := by
        dsimp only [δ]; ring
      nlinarith
    have haμ : a * μ = Real.log (n : ℝ) := by
      dsimp only [a, μ]
      field_simp [ht_pos.ne', hn_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hquad hμ_pos.le
    calc Real.log (n : ℝ) * (2 + 2 * δ / 3)
        = (a * μ) * (2 + 2 * δ / 3) := by rw [haμ]
      _ = μ * (2 * a + (2 / 3 : ℝ) * a * δ) := by ring
      _ ≤ μ * δ ^ 2 := hmul
  have hper_type : ∀ π : UnaryType τ,
      uniformModelProb (fun M : UnaryModel τ n ↦
        balancedRadius τ n ≤ |(typeCount M π : ℝ) - μ|) ≤ 2 / (n : ℝ) := fun π ↦ by
    rw [← hδμ]
    calc uniformModelProb (fun M : UnaryModel τ n ↦ δ * μ ≤ |(typeCount M π : ℝ) - μ|)
        ≤ 2 * Real.exp (-μ * δ ^ 2 / (2 + 2 * δ / 3)) :=
          uniformModelProb_typeCount_dev_le_of_nonneg π hδ0
      _ ≤ 2 * Real.exp (-Real.log (n : ℝ)) := by
          gcongr
          have hneg : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
          linarith
      _ = 2 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]
  have hunbal : uniformModelProb (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M) ≤
      (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
    calc uniformModelProb (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M)
        = uniformModelProb (fun M : UnaryModel τ n ↦
            ∃ π : UnaryType τ, balancedRadius τ n ≤ |(typeCount M π : ℝ) - μ|) := by
          simp_rw [not_isBalancedAt_iff, μ, t]
      _ ≤ ∑ π : UnaryType τ, uniformModelProb (fun M : UnaryModel τ n ↦
            balancedRadius τ n ≤ |(typeCount M π : ℝ) - μ|) :=
          uniformModelProb_exists_le_sum _
      _ ≤ ∑ _π : UnaryType τ, (2 / (n : ℝ)) := Finset.sum_le_sum fun π _ ↦ hper_type π
      _ = (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          ring
  have hcompl := uniformModelProb_compl
    (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M)
  linarith

/-- Sharper Chernoff-radius form of Lemma `lemma:random-model-is-balanced`: whenever `n ≥ 1` and
`3 · 2^|τ| · log n < n` (so `δ(n) = √(3 · 2^|τ| · log n / n) < 1`), applying
Proposition `prop:chernoff-bound` directly gives
`Pr[IsBalancedAt (chernoffRadius τ n)] ≥ 1 - 2^(|τ| + 1) / n`. -/
theorem prob_balanced_chernoffRadius_ge {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (hn : 1 ≤ n) (hlarge : 3 * (2 : ℝ) ^ Fintype.card τ * Real.log n < (n : ℝ)) :
    1 - (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) ≤
      uniformModelProb (fun M : UnaryModel τ n ↦ IsBalancedAt (chernoffRadius τ n) M) := by
  set t : ℝ := (2 : ℝ) ^ Fintype.card τ
  have ht_pos : 0 < t := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set μ : ℝ := (n : ℝ) / t
  have hμ_pos : 0 < μ := div_pos hn_pos ht_pos
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set δ : ℝ := Real.sqrt (3 * t * Real.log (n : ℝ) / (n : ℝ))
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_lt : δ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact (div_lt_one hn_pos).2 hlarge
  have hδμ : δ * μ = chernoffRadius τ n := by
    rw [chernoffRadius_def, ← Real.sqrt_sq hμ_pos.le,
      ← Real.sqrt_mul (by positivity : 0 ≤ 3 * t * Real.log (n : ℝ) / (n : ℝ))]
    congr 1
    dsimp only [μ, t]
    field_simp [ht_pos.ne', hn_pos.ne']
  have hδsq : δ ^ 2 * μ / 3 = Real.log (n : ℝ) := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * t * Real.log (n : ℝ) / (n : ℝ))]
    dsimp only [μ]
    field_simp [ht_pos.ne', hn_pos.ne']
  have hper_type : ∀ π : UnaryType τ,
      uniformModelProb (fun M : UnaryModel τ n ↦
        chernoffRadius τ n ≤ |(typeCount M π : ℝ) - μ|) ≤ 2 / (n : ℝ) := fun π ↦ by
    rw [← hδμ]
    calc uniformModelProb (fun M : UnaryModel τ n ↦ δ * μ ≤ |(typeCount M π : ℝ) - μ|)
        ≤ 2 * Real.exp (-(δ ^ 2 * μ) / 3) :=
          uniformModelProb_typeCount_dev_le π hδ0 hδ_lt.le
      _ = 2 / (n : ℝ) := by
          rw [neg_div, hδsq, Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]
  have hunbal : uniformModelProb (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (chernoffRadius τ n) M) ≤
      (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
    calc uniformModelProb (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (chernoffRadius τ n) M)
        = uniformModelProb (fun M : UnaryModel τ n ↦
            ∃ π : UnaryType τ, chernoffRadius τ n ≤ |(typeCount M π : ℝ) - μ|) := by
          simp_rw [not_isBalancedAt_iff, μ, t]
      _ ≤ ∑ π : UnaryType τ, uniformModelProb (fun M : UnaryModel τ n ↦
            chernoffRadius τ n ≤ |(typeCount M π : ℝ) - μ|) :=
          uniformModelProb_exists_le_sum _
      _ ≤ ∑ _π : UnaryType τ, (2 / (n : ℝ)) := Finset.sum_le_sum fun π _ ↦ hper_type π
      _ = (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          ring
  have hcompl := uniformModelProb_compl
    (fun M : UnaryModel τ n ↦ IsBalancedAt (chernoffRadius τ n) M)
  linarith

/-- The probability that a uniform random `τ`-model of size `n` is balanced tends to `1` as
`n → ∞`. -/
theorem tendsto_prob_balanced (τ : Type*) [Fintype τ] [DecidableEq τ] :
    Filter.Tendsto
      (fun n : ℕ ↦
        uniformModelProb (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M))
      Filter.atTop (𝓝 1) := by
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact prob_balanced_ge hn
  · exact Filter.Eventually.of_forall fun n ↦ uniformModelProb_le_one _

/-- Counterexample to the literal `δ(n)` scaling `√(3 ln(n) / (2^|τ| n))` in the proof of
Lemma `lemma:random-model-is-balanced` (`uusi_arxiv.tex:1009–1016`): for `τ = Bool` (`2^|τ| = 4`),
`n = 4`, `μ = n / 2^|τ| = 1`, and `δ = √(3 · (2^|τ|)⁻¹ · ln n / n) = √(3 ln 4 / 16)`, we have
`0 ≤ δ < 1` and `2 exp(-δ^2 μ / 3) > 2 / n`, while the deviation event
`|typeCount M ∅ - 1| ≥ (√3 / (4 √4)) √(n ln n)` occurs with probability `37 / 64 > 2 / 4`. -/
theorem literalScaling_counterexample_random_model_is_balanced :
    let δ : ℝ := Real.sqrt (3 / (2 : ℝ) ^ Fintype.card Bool * Real.log (4 : ℕ) / (4 : ℕ))
    let μ : ℝ := (4 : ℕ) / (2 : ℝ) ^ Fintype.card Bool
    let rPaper : ℝ := Real.sqrt 3 / ((2 : ℝ) ^ Fintype.card Bool *
      Real.sqrt ((2 : ℝ) ^ Fintype.card Bool)) * Real.sqrt (Real.log (4 : ℕ) * (4 : ℕ))
    0 ≤ δ ∧ δ < 1 ∧ δ * μ = rPaper ∧
      (2 : ℝ) / (4 : ℕ) < 2 * Real.exp (-(δ ^ 2 * μ) / 3) ∧
      (2 : ℝ) / (4 : ℕ) <
        uniformModelProb (fun M : UnaryModel Bool 4 ↦
          rPaper ≤ |(typeCount M (∅ : UnaryType Bool) : ℝ) - μ|) := by
  intro δ μ rPaper
  have hcard : Fintype.card Bool = 2 := Fintype.card_bool
  have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 h4
  have hμ : μ = 1 := by dsimp only [μ]; rw [hcard]; norm_num
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ1 : δ < 1 := by
    dsimp only [δ]; rw [hcard, Real.sqrt_lt' zero_lt_one]
    norm_num; linarith
  have hδsq : δ ^ 2 = (3 / 16 : ℝ) * Real.log 4 := by
    dsimp only [δ]; rw [hcard, Real.sq_sqrt (by positivity)]
    norm_num; ring
  have hr_eq : δ * μ = rPaper := by
    have hs4 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by
      rw [show (2 : ℝ) ^ 2 = (2 : ℝ) ^ 2 by rfl, Real.sqrt_sq (by norm_num)]
    have hr_sq : rPaper ^ 2 = δ ^ 2 := by
      dsimp only [rPaper]
      rw [hcard, hs4, hδsq, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      norm_num; ring
    have hr_nn : 0 ≤ rPaper := by dsimp only [rPaper]; positivity
    rw [hμ, mul_one]
    nlinarith [sq_nonneg (δ - rPaper), hr_sq]
  have hchernoff : (2 : ℝ) / (4 : ℕ) < 2 * Real.exp (-(δ ^ 2 * μ) / 3) := by
    rw [hμ, mul_one, hδsq]
    have hexp_ge : 1 / 2 < Real.exp (-((3 / 16 : ℝ) * Real.log 4) / 3) := by
      have harg : -Real.log 2 < -((3 / 16 : ℝ) * Real.log 4) / 3 := by
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [h4eq]
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ < Real.exp (-((3 / 16 : ℝ) * Real.log 4) / 3) := Real.exp_lt_exp.2 harg
    linarith
  have hprob : (2 : ℝ) / (4 : ℕ) <
      uniformModelProb (fun M : UnaryModel Bool 4 ↦
        rPaper ≤ |(typeCount M (∅ : UnaryType Bool) : ℝ) - μ|) := by
    have hr_lt1 : rPaper < 1 := by rwa [← hr_eq, hμ, mul_one]
    have hr_nn : 0 ≤ rPaper := by dsimp only [rPaper]; positivity
    have hev_sub : ∀ M : UnaryModel Bool 4,
        typeCount M (∅ : UnaryType Bool) ≠ 1 →
        rPaper ≤ |(typeCount M (∅ : UnaryType Bool) : ℝ) - μ| := fun M hne ↦ by
      rw [hμ]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : typeCount M (∅ : UnaryType Bool) = 0 := by omega
        rw [h0]; simp only [Nat.cast_zero, zero_sub, abs_neg, abs_one]; exact hr_lt1.le
      · have h2 : (2 : ℝ) ≤ (typeCount M (∅ : UnaryType Bool) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hge_ne1 : uniformModelProb (fun M : UnaryModel Bool 4 ↦
        typeCount M (∅ : UnaryType Bool) ≠ 1) ≤
        uniformModelProb (fun M : UnaryModel Bool 4 ↦
          rPaper ≤ |(typeCount M (∅ : UnaryType Bool) : ℝ) - μ|) :=
      uniformModelProb_mono hev_sub
    have hne1_eq : uniformModelProb (fun M : UnaryModel Bool 4 ↦
        typeCount M (∅ : UnaryType Bool) ≠ 1) = 37 / 64 := by
      have hcompl := uniformModelProb_compl
        (fun M : UnaryModel Bool 4 ↦ typeCount M (∅ : UnaryType Bool) = 1)
      have h1_eq : uniformModelProb (fun M : UnaryModel Bool 4 ↦
          typeCount M (∅ : UnaryType Bool) = 1) = 27 / 64 := by
        rw [uniformModelProb_typeCount_eq_binomial_singleton,
          ProbabilityTheory.binomial_real_singleton, coe_unaryTypeProb, hcard]
        norm_num
      change uniformModelProb (fun M : UnaryModel Bool 4 ↦
        ¬ typeCount M (∅ : UnaryType Bool) = 1) = 37 / 64
      rw [hcompl, h1_eq]; norm_num
    linarith
  exact ⟨hδ0, hδ1, hr_eq, hchernoff, hprob⟩

end BalancedModels

section MainAsymptoticTheorem

/-- Upper bound on description complexity for a model balanced at radius `r`:
`C(M) ≤ 3 (n / 2^|τ| + r) + c_τ`. -/
theorem balanced_descriptionComplexity_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {r : ℝ} {M : UnaryModel τ n} (hbal : IsBalancedAt r M) :
    (descriptionComplexity M : ℝ) ≤
      3 * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ + r) + (cTau τ : ℝ) := by
  obtain ⟨π₂, hπ₂_max, _⟩ := exists_max_secondMax_types M
  have hdev := (isBalancedAt_def r M).1 hbal π₂
  have hπ₂_le : (typeCount M π₂ : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ Fintype.card τ + r := by
    have := (abs_lt.1 hdev).2
    linarith
  have hup_nat : descriptionComplexity M ≤ 3 * maxTypeCount M + cTau τ :=
    (descriptionComplexity_le_min M).trans (min_le_left _ _)
  have hup : (descriptionComplexity M : ℝ) ≤ 3 * (maxTypeCount M : ℝ) + (cTau τ : ℝ) := by
    exact_mod_cast hup_nat
  rw [← hπ₂_max] at hup
  linarith

/-- Lower bound on description complexity for a model balanced at radius `r`:
`3 (n / 2^|τ| - r) - 3 ≤ C(M)`. -/
theorem balanced_descriptionComplexity_ge {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {r : ℝ} {M : UnaryModel τ n} (hbal : IsBalancedAt r M) :
    3 * ((n : ℝ) / (2 : ℝ) ^ Fintype.card τ - r) - 3 ≤ (descriptionComplexity M : ℝ) := by
  have hcard : 2 ≤ Fintype.card (UnaryType τ) := by
    rw [Fintype.card_finset]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Fintype.card τ := Nat.pow_le_pow_right (by omega) Fintype.card_pos
  obtain ⟨π₁, _, _, hsec, _, _⟩ := exists_pair_secondLargestCount hcard (typeCount M)
  have hdev := (isBalancedAt_def r M).1 hbal π₁
  have hπ₁_ge : (n : ℝ) / (2 : ℝ) ^ Fintype.card τ - r ≤ (typeCount M π₁ : ℝ) := by
    have := (abs_lt.1 hdev).1
    linarith
  have hlow_int := three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity M
  have hlow : 3 * (secondLargestCount (typeCount M) : ℝ) - 3 ≤ (descriptionComplexity M : ℝ) := by
    exact_mod_cast hlow_int
  rw [← hsec] at hlow
  linarith

/-- Uniform `O(1)` upper bound on the contribution of unbalanced models to `𝔼_n[C]`. -/
theorem unbalanced_expectedComplexity_le {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} (hn : 1 ≤ n)
    [DecidablePred fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M] :
    (∑ M ∈ Finset.univ.filter (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M),
        (descriptionComplexity M : ℝ)) / (2 : ℝ) ^ (Fintype.card τ * n) ≤
      (2 : ℝ) ^ (Fintype.card τ + 2) +
        (cTau τ : ℝ) * (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card τ * n) := by positivity
  have hbound : ∀ M : UnaryModel τ n,
      (descriptionComplexity M : ℝ) ≤ 2 * (n : ℝ) + (cTau τ : ℝ) := fun M ↦ by
    exact_mod_cast descriptionComplexity_le_two_mul_add_cTau M
  have hsum_le :
      (∑ M ∈ Finset.univ.filter (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M),
        (descriptionComplexity M : ℝ)) ≤
      ((Finset.univ.filter
        (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M)).card : ℝ) *
        (2 * (n : ℝ) + (cTau τ : ℝ)) := by
    calc (∑ M ∈ Finset.univ.filter
            (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M),
          (descriptionComplexity M : ℝ))
        ≤ ∑ _M ∈ Finset.univ.filter
            (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M),
          (2 * (n : ℝ) + (cTau τ : ℝ)) := Finset.sum_le_sum fun M _ ↦ hbound M
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hp_unbal :
      uniformModelProb (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M) ≤
        (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
    rw [uniformModelProb_compl]
    linarith [prob_balanced_ge (τ := τ) hn]
  have hmul_eq :
      (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) * (2 * (n : ℝ) + (cTau τ : ℝ)) =
        (2 : ℝ) ^ (Fintype.card τ + 2) +
          (cTau τ : ℝ) * (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := by
    have hpow2 : (2 : ℝ) ^ (Fintype.card τ + 2) = (2 : ℝ) ^ (Fintype.card τ + 1) * 2 := by
      rw [show Fintype.card τ + 2 = (Fintype.card τ + 1) + 1 by omega, pow_succ]
    rw [hpow2]
    field_simp [hn_pos.ne']
  calc (∑ M ∈ Finset.univ.filter
          (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M),
        (descriptionComplexity M : ℝ)) / (2 : ℝ) ^ (Fintype.card τ * n)
      ≤ ((Finset.univ.filter
            (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M)).card : ℝ) *
          (2 * (n : ℝ) + (cTau τ : ℝ)) / (2 : ℝ) ^ (Fintype.card τ * n) :=
        div_le_div_of_nonneg_right hsum_le hden_pos.le
    _ = uniformModelProb (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M) *
          (2 * (n : ℝ) + (cTau τ : ℝ)) := by
        rw [uniformModelProb_eq_card_filter, mul_div_right_comm]
    _ ≤ (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) * (2 * (n : ℝ) + (cTau τ : ℝ)) :=
        mul_le_mul_of_nonneg_right hp_unbal (by positivity)
    _ = (2 : ℝ) ^ (Fintype.card τ + 2) +
          (cTau τ : ℝ) * (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ) := hmul_eq

/-- Main theorem of Section 5 (`uusi_arxiv.tex:1032-1034`): for every finite nonempty vocabulary
`τ`, the expected description complexity of a uniform random unary `τ`-structure of size `n`
satisfies `𝔼_n[C] ~ 3n / 2^|τ|`. -/
theorem expectedDescriptionComplexity_isEquivalent (τ : Type*) [Fintype τ] [Nonempty τ] :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ expectedDescriptionComplexity τ n)
      (fun n : ℕ ↦ 3 * (n : ℝ) / (2 : ℝ) ^ Fintype.card τ) := by
  classical
  set t : ℝ := (2 : ℝ) ^ Fintype.card τ
  have ht_pos : 0 < t := by positivity
  let pB : ℕ → ℝ := fun n ↦
    uniformModelProb (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M)
  let balSum : ℕ → ℝ := fun n ↦
    (∑ M ∈ Finset.univ.filter (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M),
      (descriptionComplexity M : ℝ)) / (2 : ℝ) ^ (Fintype.card τ * n)
  let unbalSum : ℕ → ℝ := fun n ↦
    (∑ M ∈ Finset.univ.filter (fun M : UnaryModel τ n ↦ ¬ IsBalancedAt (balancedRadius τ n) M),
      (descriptionComplexity M : ℝ)) / (2 : ℝ) ^ (Fintype.card τ * n)
  have hsplit : ∀ n : ℕ, expectedDescriptionComplexity τ n = balSum n + unbalSum n := fun n ↦
    expectedDescriptionComplexity_eq_add_split
      (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M)
  have hr_zero : Filter.Tendsto (fun n : ℕ ↦ balancedRadius τ n / (n : ℝ)) Filter.atTop (𝓝 0) :=
    (isLittleO_balancedRadius τ).tendsto_div_nhds_zero
  have hdiv_n : ∀ c : ℝ, Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbal_equiv : Asymptotics.IsEquivalent Filter.atTop balSum (fun n : ℕ ↦ 3 * (n : ℝ) / t) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    let lo : ℕ → ℝ := fun n ↦ pB n * (1 - t * (balancedRadius τ n / (n : ℝ)) - t / (n : ℝ))
    let hi : ℕ → ℝ := fun n ↦
      pB n * (1 + t * (balancedRadius τ n / (n : ℝ)) + t * (cTau τ : ℝ) / (3 * (n : ℝ)))
    have hlo_lim : Filter.Tendsto lo Filter.atTop (𝓝 1) := by
      have hfac : Filter.Tendsto
          (fun n : ℕ ↦ 1 - t * (balancedRadius τ n / (n : ℝ)) - t / (n : ℝ))
          Filter.atTop (𝓝 1) := by
        simpa [mul_zero, sub_zero] using
          ((tendsto_const_nhds.sub (hr_zero.const_mul t)).sub (hdiv_n t))
      simpa [mul_one] using (tendsto_prob_balanced τ).mul hfac
    have hhi_lim : Filter.Tendsto hi Filter.atTop (𝓝 1) := by
      have hconst_term : Filter.Tendsto
          (fun n : ℕ ↦ t * (cTau τ : ℝ) / (3 * (n : ℝ))) Filter.atTop (𝓝 0) := by
        have h := hdiv_n (t * (cTau τ : ℝ) / 3)
        refine h.congr fun n ↦ ?_
        ring
      have hfac : Filter.Tendsto
          (fun n : ℕ ↦ 1 + t * (balancedRadius τ n / (n : ℝ)) +
            t * (cTau τ : ℝ) / (3 * (n : ℝ))) Filter.atTop (𝓝 1) := by
        simpa [mul_zero, add_zero] using
          ((tendsto_const_nhds.add (hr_zero.const_mul t)).add hconst_term)
      simpa [mul_one] using (tendsto_prob_balanced τ).mul hfac
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card τ * n) := by positivity
      have hg_pos : (0 : ℝ) < 3 * (n : ℝ) / t := by positivity
      have hsum_ge :
          ((Finset.univ.filter
              (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M)).card : ℝ) *
            (3 * ((n : ℝ) / t - balancedRadius τ n) - 3) ≤
          ∑ M ∈ Finset.univ.filter
              (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M),
            (descriptionComplexity M : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun M hM ↦
          balanced_descriptionComplexity_ge (Finset.mem_filter.1 hM).2
      have hbal_ge : pB n * (3 * ((n : ℝ) / t - balancedRadius τ n) - 3) ≤ balSum n := by
        dsimp only [pB, balSum]
        rw [uniformModelProb_eq_card_filter, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hsum_ge hden_pos.le
      have hdiv_eq :
          pB n * (3 * ((n : ℝ) / t - balancedRadius τ n) - 3) / (3 * (n : ℝ) / t) = lo n := by
        dsimp only [lo]
        field_simp [ht_pos.ne', hn_pos.ne']
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right hbal_ge hg_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card τ * n) := by positivity
      have hg_pos : (0 : ℝ) < 3 * (n : ℝ) / t := by positivity
      have hsum_le :
          ∑ M ∈ Finset.univ.filter
              (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M),
            (descriptionComplexity M : ℝ) ≤
          ((Finset.univ.filter
              (fun M : UnaryModel τ n ↦ IsBalancedAt (balancedRadius τ n) M)).card : ℝ) *
            (3 * ((n : ℝ) / t + balancedRadius τ n) + (cTau τ : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun M hM ↦
          balanced_descriptionComplexity_le (Finset.mem_filter.1 hM).2
      have hbal_le : balSum n ≤ pB n * (3 * ((n : ℝ) / t + balancedRadius τ n) + (cTau τ : ℝ)) := by
        dsimp only [pB, balSum]
        rw [uniformModelProb_eq_card_filter, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hsum_le hden_pos.le
      have hdiv_eq :
          pB n * (3 * ((n : ℝ) / t + balancedRadius τ n) + (cTau τ : ℝ)) /
            (3 * (n : ℝ) / t) = hi n := by
        dsimp only [hi]
        field_simp [ht_pos.ne', hn_pos.ne']
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right hbal_le hg_pos.le
  have hunbal_o : unbalSum =o[Filter.atTop] (fun n : ℕ ↦ 3 * (n : ℝ) / t) := by
    refine Asymptotics.isLittleO_iff_tendsto'
      (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
        exact absurd h0 (by positivity))
      |>.2 ?_
    let ub : ℕ → ℝ := fun n ↦
      ((2 : ℝ) ^ (Fintype.card τ + 2) + (cTau τ : ℝ) * (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ)) /
        (3 * (n : ℝ) / t)
    have hub_lim : Filter.Tendsto ub Filter.atTop (𝓝 0) := by
      have htop : Filter.Tendsto
          (fun n : ℕ ↦ (2 : ℝ) ^ (Fintype.card τ + 2) +
            (cTau τ : ℝ) * (2 : ℝ) ^ (Fintype.card τ + 1) / (n : ℝ))
          Filter.atTop (𝓝 ((2 : ℝ) ^ (Fintype.card τ + 2))) := by
        simpa [add_zero] using tendsto_const_nhds.add (hdiv_n _)
      have hbot : Filter.Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) / t) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
          tendsto_natCast_atTop_atTop).atTop_div_const ht_pos
      exact htop.div_atTop hbot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hg_pos : (0 : ℝ) < 3 * (n : ℝ) / t := by positivity
      have hunbal_nn : 0 ≤ unbalSum n := by
        dsimp only [unbalSum]
        exact div_nonneg (Finset.sum_nonneg fun M _ ↦ Nat.cast_nonneg _) (by positivity)
      exact div_nonneg hunbal_nn hg_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hg_pos : (0 : ℝ) < 3 * (n : ℝ) / t := by positivity
      exact div_le_div_of_nonneg_right (unbalanced_expectedComplexity_le hn) hg_pos.le
  have hcombined := hbal_equiv.add_isLittleO hunbal_o
  have heq_fn : (fun n : ℕ ↦ expectedDescriptionComplexity τ n) = balSum + unbalSum :=
    funext fun n ↦ hsplit n
  rw [heq_fn]
  exact hcombined

end MainAsymptoticTheorem

end

end Papers.arxiv_2406_02108
