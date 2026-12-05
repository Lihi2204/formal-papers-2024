module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic

/-!
# Multiplicative Chernoff Bounds, Random Subsets, and Binary Quadratic Representations

This module develops two self-contained probabilistic and arithmetic engines under standard Lean
axioms for Suk and White's construction of large subsets of $[n]^d$ with no $d + 2$ points on a
sphere or hyperplane (`arXiv:2412.02866v1`):

1. **Multiplicative Chernoff bounds and finite Bernoulli random subsets**:
   - Upper- and lower-tail multiplicative Chernoff inequalities with exponent $-\delta^2 q n / 3$
     for sums of $n$ mutually independent $\{0, 1\}$-valued random variables with success
     probability $q$ and deviation $\delta \in (0, 1)$, deduced without auxiliary $0 \le q \le 1$
     hypotheses, together with the absolute upper-threshold domination bound
     $\mathbb{P}(\sum_i X_i \ge 2M) \le e^{-M/3}$ whenever $q n \le M$ and $0 < M$.
   - A concrete finite product Bernoulli probability space `(U → Bool)` equipped with
     `bernoulliSubsetMeasure` and random subset `sampledFinset`, providing ready-to-use subset
     inclusion, intersection expectations, multiplicative and domination Chernoff tail bounds,
     uniform $k$-tuple incidence expectations, and Markov's inequality.
2. **Universal divisor bound for $v^2 + D u^2 = M$**:
   - Finite solution set `quadNormSolutions D M` of integer pairs $(u, v) \in \mathbb{Z}^2$
     satisfying $v^2 + D u^2 = M$, proved under standard Lean axioms to satisfy
     `#(quadNormSolutions D M) ≤ 16 * M.divisors.card ^ 2` for all $D \ge 1$ and $M \ge 1$ via
     squarefree reduction on $D$, greatest-common-divisor decomposition, Brahmagupta fiber bounds of
     size at most $4$, and Chinese remainder root counting modulo prime powers.
   - Uniform base-$2$ iterated-logarithm exponent bound `exists_quadNormSolutions_rpow_bound`
     combining the $16 \tau(M)^2$ bound with the Wigert–Ramanujan maximal divisor-order bound.

## Main declarations

- `Papers.arxiv_2412_02866.chernoff_upper_tail`,
  `Papers.arxiv_2412_02866.chernoff_lower_tail`,
  `Papers.arxiv_2412_02866.chernoff_bounds`,
  `Papers.arxiv_2412_02866.chernoff_upper_tail_of_le`: multiplicative and upper-domination
  Chernoff bounds for independent $\{0, 1\}$ sums.
- `Papers.arxiv_2412_02866.bernoulliSubsetMeasure`,
  `Papers.arxiv_2412_02866.sampledFinset`,
  `Papers.arxiv_2412_02866.sampledFinset_subset`,
  `Papers.arxiv_2412_02866.bernoulliSubsetMeasure_card_inter_ge_le`,
  `Papers.arxiv_2412_02866.bernoulliSubsetMeasure_card_inter_le_le`,
  `Papers.arxiv_2412_02866.bernoulliSubsetMeasure_card_inter_ge_two_mul_le`,
  `Papers.arxiv_2412_02866.bernoulliSubsetMeasure_subset`,
  `Papers.arxiv_2412_02866.integral_card_inter_sampledFinset`,
  `Papers.arxiv_2412_02866.integral_card_filter_subset_sampledFinset`,
  `Papers.arxiv_2412_02866.bernoulliSubsetMeasure_ge_le_div`: finite random-subset sampling
  probability space and moment/tail API.
- `Papers.arxiv_2412_02866.quadNormSolutions`,
  `Papers.arxiv_2412_02866.mem_quadNormSolutions_iff`,
  `Papers.arxiv_2412_02866.card_quadNormSolutions_le_sixteen_mul_sq_divisors`,
  `Papers.arxiv_2412_02866.exists_quadNormSolutions_rpow_bound`,
  `Papers.arxiv_2412_02866.card_quadNormSolutions_one_five`: binary quadratic norm
  representation finset, universal $16 \tau(M)^2$ bound, uniform $n^{c / \log_2 \log_2 n}$
  estimate, and canonical benchmark evaluation.

## Source correspondence

- `main.tex`, `\label{chernoff}` (Section 3, lines 153–162) and
  random-subset applications in `\label{proofhigherD}` (lines 229–249, 319–329):
  `chernoff_upper_tail`, `chernoff_lower_tail`, `chernoff_bounds`, `chernoff_upper_tail_of_le`,
  `bernoulliSubsetMeasure`, `sampledFinset`, `bernoulliSubsetMeasure_card_inter_ge_le`,
  `bernoulliSubsetMeasure_card_inter_le_le`, `bernoulliSubsetMeasure_card_inter_ge_two_mul_le`,
  `integral_card_filter_subset_sampledFinset`, `bernoulliSubsetMeasure_ge_le_div`.
- Arithmetic representation input to `\label{simplepoorCircles}` (`main.tex`, lines 201–204):
  `quadNormSolutions`, `card_quadNormSolutions_le_sixteen_mul_sq_divisors`,
  `exists_quadNormSolutions_rpow_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Finset unitInterval ENNReal

namespace Papers.arxiv_2412_02866

/-! ### Part 1: Multiplicative Chernoff Bounds and Finite Random Subsets -/

section ChernoffInequality

private lemma ae_eq_one_or_zero_of_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {q : ℝ}
    (h1 : P.real {ω | Y ω = 1} = q) (h0 : P.real {ω | Y ω = 0} = 1 - q) :
    ∀ᵐ ω ∂P, Y ω = 1 ∨ Y ω = 0 := by
  set S₁ : Set Ω := {ω | Y ω = 1}
  set S₀ : Set Ω := {ω | Y ω = 0}
  have hS₁ : MeasurableSet S₁ := hY (measurableSet_singleton 1)
  have hS₀ : MeasurableSet S₀ := hY (measurableSet_singleton 0)
  have hdisj : Disjoint S₁ S₀ := Set.disjoint_left.mpr fun _ hω1 hω0 ↦ by
    change Y _ = 1 at hω1; change Y _ = 0 at hω0; linarith
  have hunion_real : P.real (S₁ ∪ S₀) = 1 := by
    rw [measureReal_union hdisj hS₀, h1, h0]; ring
  have hunion_prob : P (S₁ ∪ S₀) = 1 := by
    rw [measureReal_def] at hunion_real
    exact (ENNReal.toReal_eq_one_iff (P (S₁ ∪ S₀))).mp hunion_real
  have hcompl : P (S₁ ∪ S₀)ᶜ = 0 := (prob_compl_eq_zero_iff (hS₁.union hS₀)).mpr hunion_prob
  have hset : {ω | ¬ (Y ω = 1 ∨ Y ω = 0)} = (S₁ ∪ S₀)ᶜ := by ext ω; simp [S₁, S₀]
  exact ae_iff.mpr (hset ▸ hcompl)

private lemma ae_mem_Icc_of_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {q : ℝ}
    (h1 : P.real {ω | Y ω = 1} = q) (h0 : P.real {ω | Y ω = 0} = 1 - q) :
    ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_eq_one_or_zero_of_measureReal_eq P hY h1 h0] with ω hω
  rcases hω with hω | hω <;> simp [hω]

private lemma integral_eq_of_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {q : ℝ}
    (h1 : P.real {ω | Y ω = 1} = q) (h0 : P.real {ω | Y ω = 0} = 1 - q) :
    ∫ ω, Y ω ∂P = q := by
  set S₁ : Set Ω := {ω | Y ω = 1}
  have hS₁ : MeasurableSet S₁ := hY (measurableSet_singleton 1)
  have hae : Y =ᵐ[P] S₁.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_eq_one_or_zero_of_measureReal_eq P hY h1 h0] with ω hω
    rcases hω with hω | hω
    · have hm : ω ∈ S₁ := hω; simp [S₁, hm, hω]
    · have hm : ω ∉ S₁ := by change Y ω ≠ 1; linarith
      simp [S₁, hm, hω]
  rw [integral_congr_ae hae, integral_indicator_const _ hS₁]
  simp [S₁, h1]

private lemma bernoulli_sum_setup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {q : ℝ}
    (hmeas : ∀ i : Fin n, Measurable (X i))
    (hprob : ∀ i : Fin n, P.real {ω | X i ω = 1} = q ∧ P.real {ω | X i ω = 0} = 1 - q) :
    (∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P) = q * (n : ℝ) ∧
      0 ≤ q * (n : ℝ) := by
  have hX_ae : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P :=
    fun i _ ↦ (hmeas i).aemeasurable
  have h01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_mem_Icc_of_measureReal_eq P (hmeas i) (hprob i).1 (hprob i).2
  have hnn : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P :=
    Finset.sum_nonneg fun i _ ↦
      integral_nonneg_of_ae ((h01 i (Finset.mem_univ i)).mono fun _ h ↦ h.1)
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂P) = q * (n : ℝ) := by
    have hcoord : ∀ i : Fin n, ∫ ω, X i ω ∂P = q :=
      fun i ↦ integral_eq_of_measureReal_eq P (hmeas i) (hprob i).1 (hprob i).2
    simp [hcoord, mul_comm]
  exact ⟨hX_ae, h01, hsum, hsum ▸ hnn⟩

/-- **Upper-tail multiplicative Chernoff inequality**: for mutually independent random variables
$X_1, \dots, X_n$ satisfying $\mathbb{P}(X_i = 1) = q$ and $\mathbb{P}(X_i = 0) = 1 - q$, and any
$\delta \in (0, 1)$,
$\mathbb{P}\!\left(\sum_{i=1}^n X_i \ge (1 + \delta) q n\right) \le e^{-\delta^2 q n / 3}$. -/
theorem chernoff_upper_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {q δ : ℝ}
    (hmeas : ∀ i : Fin n, Measurable (X i)) (hindep : iIndepFun X P)
    (hprob : ∀ i : Fin n, P.real {ω | X i ω = 1} = q ∧ P.real {ω | X i ω = 0} = 1 - q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | (1 + δ) * q * (n : ℝ) ≤ ∑ i : Fin n, X i ω} ≤
      Real.exp (-(δ ^ 2 * q * (n : ℝ) / 3)) := by
  obtain ⟨hX_ae, h01, hsum_mean, _⟩ := bernoulli_sum_setup P hmeas hprob
  have hbound := hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX_ae h01 hδ0.le hδ1.le
  rw [hsum_mean, show (1 + δ) * (q * (n : ℝ)) = (1 + δ) * q * (n : ℝ) by ring,
    show -(q * (n : ℝ)) * δ ^ 2 / 3 = -(δ ^ 2 * q * (n : ℝ) / 3) by ring] at hbound
  exact hbound

/-- **Lower-tail multiplicative Chernoff inequality**: for mutually independent random variables
$X_1, \dots, X_n$ satisfying $\mathbb{P}(X_i = 1) = q$ and $\mathbb{P}(X_i = 0) = 1 - q$, and any
$\delta \in (0, 1)$,
$\mathbb{P}\!\left(\sum_{i=1}^n X_i \le (1 - \delta) q n\right) \le e^{-\delta^2 q n / 3}$. -/
theorem chernoff_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {q δ : ℝ}
    (hmeas : ∀ i : Fin n, Measurable (X i)) (hindep : iIndepFun X P)
    (hprob : ∀ i : Fin n, P.real {ω | X i ω = 1} = q ∧ P.real {ω | X i ω = 0} = 1 - q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ i : Fin n, X i ω ≤ (1 - δ) * q * (n : ℝ)} ≤
      Real.exp (-(δ ^ 2 * q * (n : ℝ) / 3)) := by
  obtain ⟨hX_ae, h01, hsum_mean, hmean_nonneg⟩ := bernoulli_sum_setup P hmeas hprob
  have hbound := hindep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX_ae h01 hδ0.le hδ1
  rw [hsum_mean, show (1 - δ) * (q * (n : ℝ)) = (1 - δ) * q * (n : ℝ) by ring] at hbound
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ0.le hδ1) hmean_nonneg
  have hsq_nonneg : 0 ≤ δ ^ 2 * (q * (n : ℝ)) := mul_nonneg (sq_nonneg δ) hmean_nonneg
  linarith

/-- **Two-sided multiplicative Chernoff bounds**: simultaneous upper- and lower-tail bounds with
exponent $-\delta^2 q n / 3$ for mutually independent $\{0, 1\}$ random variables and
$\delta \in (0, 1)$. -/
theorem chernoff_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {q δ : ℝ}
    (hmeas : ∀ i : Fin n, Measurable (X i)) (hindep : iIndepFun X P)
    (hprob : ∀ i : Fin n, P.real {ω | X i ω = 1} = q ∧ P.real {ω | X i ω = 0} = 1 - q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | (1 + δ) * q * (n : ℝ) ≤ ∑ i : Fin n, X i ω} ≤
        Real.exp (-(δ ^ 2 * q * (n : ℝ) / 3)) ∧
      P.real {ω | ∑ i : Fin n, X i ω ≤ (1 - δ) * q * (n : ℝ)} ≤
        Real.exp (-(δ ^ 2 * q * (n : ℝ) / 3)) :=
  ⟨chernoff_upper_tail P hmeas hindep hprob hδ0 hδ1,
    chernoff_lower_tail P hmeas hindep hprob hδ0 hδ1⟩

/-- **Upper-domination Chernoff inequality**: if $X_1, \dots, X_n$ are mutually independent random
variables with $\mathbb{P}(X_i = 1) = q$ and $\mathbb{P}(X_i = 0) = 1 - q$, and $q n \le M$ with
$0 < M$, then $\mathbb{P}\!\left(\sum_{i=1}^n X_i \ge 2 M\right) \le e^{-M / 3}$. -/
theorem chernoff_upper_tail_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {q M : ℝ}
    (hmeas : ∀ i : Fin n, Measurable (X i)) (hindep : iIndepFun X P)
    (hprob : ∀ i : Fin n, P.real {ω | X i ω = 1} = q ∧ P.real {ω | X i ω = 0} = 1 - q)
    (hM_pos : 0 < M) (hM_ge : q * (n : ℝ) ≤ M) :
    P.real {ω | 2 * M ≤ ∑ i : Fin n, X i ω} ≤ Real.exp (-(M / 3)) := by
  obtain ⟨hX_ae, h01, hsum_mean, _⟩ := bernoulli_sum_setup P hmeas hprob
  set t : ℝ := Real.log 2
  have ht : 0 ≤ t := Real.log_nonneg one_le_two
  have hint := hindep.integrable_exp_mul_sum_of_ae_mem_Icc hX_ae h01 t
  have hmgf := hindep.mgf_sum_le_exp_mul_exp_sub_one hX_ae h01 t
  rw [hsum_mean, Real.exp_log zero_lt_two, show (2 : ℝ) - 1 = 1 by ring, mul_one] at hmgf
  calc
    P.real {ω | 2 * M ≤ ∑ i : Fin n, X i ω}
        ≤ Real.exp (-t * (2 * M)) * mgf (fun ω ↦ ∑ i ∈ Finset.univ, X i ω) P t :=
      measure_ge_le_exp_mul_mgf (2 * M) ht hint
    _ ≤ Real.exp (-t * (2 * M)) * Real.exp M := by
      gcongr; exact hmgf.trans (Real.exp_le_exp.mpr hM_ge)
    _ = Real.exp (M * (1 - 2 * Real.log 2)) := by
      rw [← Real.exp_add]; congr 1; dsimp [t]; ring
    _ ≤ Real.exp (-(M / 3)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      nlinarith

end ChernoffInequality

section BernoulliRandomSubset

/-- Product Bernoulli probability measure on `(U → Bool)` selecting each element of the finite
ground set `U : Finset α` independently with probability `q ∈ [0, 1]`. -/
noncomputable def bernoulliSubsetMeasure {α : Type*} (U : Finset α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Measure (U → Bool) :=
  Measure.pi fun _ : U ↦ bernoulliMeasure true false ⟨q, hq0, hq1⟩

/-- Definitional unfolding of `bernoulliSubsetMeasure`. -/
theorem bernoulliSubsetMeasure_def {α : Type*} (U : Finset α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliSubsetMeasure U q hq0 hq1 =
      Measure.pi fun _ : U ↦ bernoulliMeasure true false ⟨q, hq0, hq1⟩ := by rfl

/-- `bernoulliSubsetMeasure U q hq0 hq1` is a probability measure on `(U → Bool)`. -/
instance instIsProbabilityMeasureBernoulliSubsetMeasure {α : Type*} (U : Finset α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliSubsetMeasure U q hq0 hq1) := by
  rw [bernoulliSubsetMeasure_def]; infer_instance

/-- The random subset of `U` determined by a Boolean indicator configuration `ω : U → Bool`. -/
def sampledFinset {α : Type*} (U : Finset α) (ω : U → Bool) : Finset α :=
  (U.attach.filter fun x ↦ ω x).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `sampledFinset`. -/
theorem sampledFinset_def {α : Type*} (U : Finset α) (ω : U → Bool) :
    sampledFinset U ω =
      (U.attach.filter fun x ↦ ω x).map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

/-- Membership in `sampledFinset U ω` holds iff the element lies in `U` and `ω` selects it. -/
@[simp, grind =]
theorem mem_sampledFinset_iff {α : Type*} {U : Finset α} {ω : U → Bool} {x : α} :
    x ∈ sampledFinset U ω ↔ ∃ hx : x ∈ U, ω ⟨x, hx⟩ = true := by
  simp [sampledFinset]

/-- For `x ∈ U`, membership in `sampledFinset U ω` reduces directly to `ω ⟨x, hx⟩ = true`. -/
theorem mem_sampledFinset_of_mem {α : Type*} {U : Finset α} (ω : U → Bool) {x : α} (hx : x ∈ U) :
    x ∈ sampledFinset U ω ↔ ω ⟨x, hx⟩ = true := by
  simp [hx]

/-- Every realization of `sampledFinset U ω` is a subset of `U`. -/
theorem sampledFinset_subset {α : Type*} (U : Finset α) (ω : U → Bool) :
    sampledFinset U ω ⊆ U :=
  fun _ hx ↦ (mem_sampledFinset_iff.mp hx).1

private def boolIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

private lemma measurable_boolIndicator : Measurable boolIndicator :=
  Measurable.of_discrete

private lemma iIndepFun_coord_bernoulliSubsetMeasure {α : Type*} (U : Finset α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    iIndepFun (fun (u : U) (ω : U → Bool) ↦ boolIndicator (ω u))
      (bernoulliSubsetMeasure U q hq0 hq1) := by
  rw [bernoulliSubsetMeasure_def]
  exact (iIndepFun_pi fun _ : U ↦ (aemeasurable_id : AEMeasurable id _)).comp
    (fun _ ↦ boolIndicator) (fun _ ↦ measurable_boolIndicator)

private lemma measureReal_coord_eq_bernoulliSubsetMeasure {α : Type*} (U : Finset α) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (u : U) :
    (bernoulliSubsetMeasure U q hq0 hq1).real {ω | boolIndicator (ω u) = 1} = q ∧
      (bernoulliSubsetMeasure U q hq0 hq1).real {ω | boolIndicator (ω u) = 0} = 1 - q := by
  rw [bernoulliSubsetMeasure_def]
  set p : unitInterval := ⟨q, hq0, hq1⟩
  have hlaw : HasLaw (fun ω : U → Bool ↦ ω u) (bernoulliMeasure true false p)
      (Measure.pi fun _ : U ↦ bernoulliMeasure true false p) :=
    (measurePreserving_eval (fun _ : U ↦ bernoulliMeasure true false p) u).hasLaw
  have hset1 : {ω : U → Bool | boolIndicator (ω u) = 1} = {ω | ω u = true} := by
    ext ω; cases h : ω u <;> simp [boolIndicator, h]
  have hset0 : {ω : U → Bool | boolIndicator (ω u) = 0} = {ω | ω u = false} := by
    ext ω; cases h : ω u <;> simp [boolIndicator, h]
  rw [hset1, hset0,
    hlaw.measureReal_eq (p := fun b : Bool ↦ b = true) (measurableSet_singleton true),
    hlaw.measureReal_eq (p := fun b : Bool ↦ b = false) (measurableSet_singleton false)]
  exact ⟨bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
      (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl⟩

private lemma card_inter_sampledFinset_eq_sum {α : Type*} [DecidableEq α] {U S : Finset α}
    (hSU : S ⊆ U) (ω : U → Bool) :
    (#(S ∩ sampledFinset U ω) : ℝ) = ∑ x : S, boolIndicator (ω ⟨x.1, hSU x.2⟩) := by
  have hinter : S ∩ sampledFinset U ω = S.filter (fun x ↦ x ∈ sampledFinset U ω) := by
    ext x; simp [Finset.mem_inter]
  rw [hinter, Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mem_sampledFinset_of_mem ω (hSU x.2)]
  cases ω ⟨x.1, hSU x.2⟩ <;> simp [boolIndicator]

private lemma exists_fin_rv_for_subset {α : Type*} [DecidableEq α] {U S : Finset α}
    (hSU : S ⊆ U) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ X : Fin #S → (U → Bool) → ℝ,
      (∀ i : Fin #S, Measurable (X i)) ∧
      iIndepFun X (bernoulliSubsetMeasure U q hq0 hq1) ∧
      (∀ i : Fin #S,
        (bernoulliSubsetMeasure U q hq0 hq1).real {ω | X i ω = 1} = q ∧
          (bernoulliSubsetMeasure U q hq0 hq1).real {ω | X i ω = 0} = 1 - q) ∧
      (∀ ω : U → Bool, (#(S ∩ sampledFinset U ω) : ℝ) = ∑ i : Fin #S, X i ω) := by
  let e : Fin #S ≃ S :=
    (Fintype.equivOfCardEq ((Fintype.card_coe S).trans (Fintype.card_fin #S).symm)).symm
  let g : Fin #S → U := fun i ↦ ⟨(e i).1, hSU (e i).2⟩
  have hg_inj : Function.Injective g := fun i j hij ↦
    e.injective (Subtype.ext (Subtype.mk.inj hij))
  refine ⟨fun i ω ↦ boolIndicator (ω (g i)),
    fun i ↦ measurable_boolIndicator.comp (measurable_pi_apply (g i)),
    (iIndepFun_coord_bernoulliSubsetMeasure U q hq0 hq1).precomp hg_inj,
    fun i ↦ measureReal_coord_eq_bernoulliSubsetMeasure U q hq0 hq1 (g i), fun ω ↦ ?_⟩
  rw [card_inter_sampledFinset_eq_sum hSU ω, ← Equiv.sum_comp e]

/-- **Upper-tail Chernoff bound for random subset intersections**: for any `S ⊆ U` and
`δ ∈ (0, 1)`, the probability under `bernoulliSubsetMeasure U q hq0 hq1` that
`#(S ∩ sampledFinset U ω) ≥ (1 + δ) * q * #S` is at most `exp (-(δ ^ 2 * q * #S / 3))`. -/
theorem bernoulliSubsetMeasure_card_inter_ge_le {α : Type*} [DecidableEq α] {U S : Finset α}
    (hSU : S ⊆ U) {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (bernoulliSubsetMeasure U q hq0 hq1).real
        {ω | (1 + δ) * q * (#S : ℝ) ≤ (#(S ∩ sampledFinset U ω) : ℝ)} ≤
      Real.exp (-(δ ^ 2 * q * (#S : ℝ) / 3)) := by
  obtain ⟨X, hmeas, hindep, hprob, hsum⟩ := exists_fin_rv_for_subset hSU q hq0 hq1
  simp_rw [hsum]
  exact chernoff_upper_tail (bernoulliSubsetMeasure U q hq0 hq1) hmeas hindep hprob hδ0 hδ1

/-- **Lower-tail Chernoff bound for random subset intersections**: for any `S ⊆ U` and
`δ ∈ (0, 1)`, the probability under `bernoulliSubsetMeasure U q hq0 hq1` that
`#(S ∩ sampledFinset U ω) ≤ (1 - δ) * q * #S` is at most `exp (-(δ ^ 2 * q * #S / 3))`. -/
theorem bernoulliSubsetMeasure_card_inter_le_le {α : Type*} [DecidableEq α] {U S : Finset α}
    (hSU : S ⊆ U) {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (bernoulliSubsetMeasure U q hq0 hq1).real
        {ω | (#(S ∩ sampledFinset U ω) : ℝ) ≤ (1 - δ) * q * (#S : ℝ)} ≤
      Real.exp (-(δ ^ 2 * q * (#S : ℝ) / 3)) := by
  obtain ⟨X, hmeas, hindep, hprob, hsum⟩ := exists_fin_rv_for_subset hSU q hq0 hq1
  simp_rw [hsum]
  exact chernoff_lower_tail (bernoulliSubsetMeasure U q hq0 hq1) hmeas hindep hprob hδ0 hδ1

/-- **Upper-domination Chernoff bound for random subset intersections**: for any `S ⊆ U` and
`0 < M` with `q * #S ≤ M`, the probability under `bernoulliSubsetMeasure U q hq0 hq1` that
`2 * M ≤ #(S ∩ sampledFinset U ω)` is at most `exp (-(M / 3))`. -/
theorem bernoulliSubsetMeasure_card_inter_ge_two_mul_le {α : Type*} [DecidableEq α]
    {U S : Finset α} (hSU : S ⊆ U) {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hM_pos : 0 < M) (hM_ge : q * (#S : ℝ) ≤ M) :
    (bernoulliSubsetMeasure U q hq0 hq1).real
        {ω | 2 * M ≤ (#(S ∩ sampledFinset U ω) : ℝ)} ≤
      Real.exp (-(M / 3)) := by
  obtain ⟨X, hmeas, hindep, hprob, hsum⟩ := exists_fin_rv_for_subset hSU q hq0 hq1
  simp_rw [hsum]
  exact chernoff_upper_tail_of_le (bernoulliSubsetMeasure U q hq0 hq1) hmeas hindep hprob
    hM_pos hM_ge

/-- Expected intersection size of any subset `S ⊆ U` with `sampledFinset U ω` equals `q * #S`. -/
theorem integral_card_inter_sampledFinset {α : Type*} [DecidableEq α] {U S : Finset α}
    (hSU : S ⊆ U) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, (#(S ∩ sampledFinset U ω) : ℝ) ∂(bernoulliSubsetMeasure U q hq0 hq1) =
      q * (#S : ℝ) := by
  simp_rw [card_inter_sampledFinset_eq_sum hSU]
  rw [integral_finsetSum Finset.univ fun x _ ↦ Integrable.of_finite]
  have hcoord : ∀ x : S,
      ∫ ω, boolIndicator (ω ⟨x.1, hSU x.2⟩) ∂(bernoulliSubsetMeasure U q hq0 hq1) = q := fun x ↦ by
    have hp := measureReal_coord_eq_bernoulliSubsetMeasure U q hq0 hq1 ⟨x.1, hSU x.2⟩
    exact integral_eq_of_measureReal_eq (bernoulliSubsetMeasure U q hq0 hq1)
      (measurable_boolIndicator.comp (measurable_pi_apply _)) hp.1 hp.2
  simp [hcoord, mul_comm]

/-- Exact probability that a fixed subset `T ⊆ U` is contained in `sampledFinset U ω`:
`(bernoulliSubsetMeasure U q hq0 hq1).real {ω | T ⊆ sampledFinset U ω} = q ^ #T`. -/
theorem bernoulliSubsetMeasure_subset {α : Type*} {U T : Finset α} (hTU : T ⊆ U)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliSubsetMeasure U q hq0 hq1).real {ω | T ⊆ sampledFinset U ω} = q ^ #T := by
  classical
  let μ := bernoulliSubsetMeasure U q hq0 hq1
  let g : T → U := fun x ↦ ⟨x.1, hTU x.2⟩
  have hg_inj : Function.Injective g := fun x y hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
  let Y : T → (U → Bool) → ℝ := fun x ω ↦ boolIndicator (ω (g x))
  have hindep : iIndepFun Y μ :=
    (iIndepFun_coord_bernoulliSubsetMeasure U q hq0 hq1).precomp hg_inj
  have hprod_eq : ∀ ω : U → Bool,
      ({ω' : U → Bool | T ⊆ sampledFinset U ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ∏ x : T, Y x ω := by
    intro ω
    by_cases hsub : T ⊆ sampledFinset U ω
    · have hall : ∀ x : T, Y x ω = 1 := fun x ↦ by
        have hx : ω (g x) = true := (mem_sampledFinset_of_mem ω (hTU x.2)).mp (hsub x.2)
        simp [Y, boolIndicator, hx]
      have hmem : ω ∈ {ω' : U → Bool | T ⊆ sampledFinset U ω'} := hsub
      rw [Set.indicator_of_mem hmem]
      simp [hall]
    · obtain ⟨x, hxT, hxnot⟩ := Finset.not_subset.mp hsub
      have hxfalse : ω ⟨x, hTU hxT⟩ = false := by
        have hne : ω ⟨x, hTU hxT⟩ ≠ true := mt (mem_sampledFinset_of_mem ω (hTU hxT)).mpr hxnot
        cases h : ω ⟨x, hTU hxT⟩ <;> simp_all
      have hzero : ∏ y : T, Y y ω = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨x, hxT⟩ : T))
          (by simp [Y, g, boolIndicator, hxfalse])
      have hnmem : ω ∉ {ω' : U → Bool | T ⊆ sampledFinset U ω'} := hsub
      rw [Set.indicator_of_notMem hnmem, hzero]
  have hmeas_set : MeasurableSet {ω : U → Bool | T ⊆ sampledFinset U ω} :=
    Set.Finite.measurableSet (Set.toFinite _)
  have hint_lhs : ∫ ω, {ω' : U → Bool | T ⊆ sampledFinset U ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      μ.real {ω | T ⊆ sampledFinset U ω} := by
    rw [integral_indicator_const _ hmeas_set]; simp
  rw [← hint_lhs]
  simp_rw [hprod_eq]
  rw [hindep.integral_fun_prod_eq_prod_integral
    (fun x ↦ (measurable_boolIndicator.comp (measurable_pi_apply (g x))).aestronglyMeasurable)]
  have hcoord : ∀ x : T, ∫ ω, Y x ω ∂μ = q := fun x ↦ by
    have hp := measureReal_coord_eq_bernoulliSubsetMeasure U q hq0 hq1 (g x)
    exact integral_eq_of_measureReal_eq μ
      (measurable_boolIndicator.comp (measurable_pi_apply (g x))) hp.1 hp.2
  simp [hcoord]

/-- **Tuple incidence expectation in a random subset**: for any family `ℱ : Finset (Finset α)` of
`k`-element subsets of `U`, the expected number of members `T ∈ ℱ` contained in
`sampledFinset U ω` equals `q ^ k * #ℱ`. -/
theorem integral_card_filter_subset_sampledFinset {α : Type*} [DecidableEq α] {U : Finset α}
    {ℱ : Finset (Finset α)} {k : ℕ} (hℱ : ∀ T ∈ ℱ, T ⊆ U ∧ #T = k)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, (#(ℱ.filter fun T ↦ T ⊆ sampledFinset U ω) : ℝ)
        ∂(bernoulliSubsetMeasure U q hq0 hq1) =
      q ^ k * (#ℱ : ℝ) := by
  let μ := bernoulliSubsetMeasure U q hq0 hq1
  have hcount : ∀ ω : U → Bool,
      (#(ℱ.filter fun T ↦ T ⊆ sampledFinset U ω) : ℝ) =
        ∑ T ∈ ℱ, {ω' : U → Bool | T ⊆ sampledFinset U ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hsub : T ⊆ sampledFinset U ω <;> simp [hsub]
  simp_rw [hcount]
  rw [integral_finsetSum ℱ fun T _ ↦ Integrable.of_finite]
  have hterm : ∀ T ∈ ℱ,
      ∫ ω, {ω' : U → Bool | T ⊆ sampledFinset U ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = q ^ k := by
    intro T hT
    have hmeas_set : MeasurableSet {ω : U → Bool | T ⊆ sampledFinset U ω} :=
      Set.Finite.measurableSet (Set.toFinite _)
    rw [integral_indicator_const _ hmeas_set]
    simp only [smul_eq_mul, mul_one]
    rw [bernoulliSubsetMeasure_subset (hℱ T hT).1 q hq0 hq1, (hℱ T hT).2]
  rw [Finset.sum_congr rfl hterm]
  simp [mul_comm]

/-- **Markov's inequality on `bernoulliSubsetMeasure`**: for any nonnegative real observable
`f : (U → Bool) → ℝ` and threshold `0 < a`, the upper-tail probability `{ω | a ≤ f ω}` is at most
`(∫ ω, f ω ∂μ) / a`. -/
theorem bernoulliSubsetMeasure_ge_le_div {α : Type*} {U : Finset α} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : (U → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {a : ℝ} (ha : 0 < a) :
    (bernoulliSubsetMeasure U q hq0 hq1).real {ω | a ≤ f ω} ≤
      (∫ ω, f ω ∂(bernoulliSubsetMeasure U q hq0 hq1)) / a := by
  let μ := bernoulliSubsetMeasure U q hq0 hq1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall hf) Integrable.of_finite a
  rwa [le_div_iff₀' ha]

end BernoulliRandomSubset

/-! ### Part 2: Universal Divisor Bound for Binary Quadratic Norm Solutions -/

section QuadraticNormSolutions

/-- The finite set of integer pairs `(u, v) : ℤ × ℤ` satisfying `v ^ 2 + D * u ^ 2 = M`. -/
def quadNormSolutions (D M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
    fun p ↦ p.2 ^ 2 + (D : ℤ) * p.1 ^ 2 = (M : ℤ)

/-- Definitional unfolding of `quadNormSolutions`. -/
theorem quadNormSolutions_def (D M : ℕ) :
    quadNormSolutions D M =
      (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
        fun p ↦ p.2 ^ 2 + (D : ℤ) * p.1 ^ 2 = (M : ℤ) := by rfl

/-- For `1 ≤ D`, an integer pair `p = (u, v)` belongs to `quadNormSolutions D M` if and only if
`v ^ 2 + D * u ^ 2 = M`; the box bounds `|u| ≤ M` and `|v| ≤ M` hold automatically. -/
@[simp, grind =]
theorem mem_quadNormSolutions_iff {D M : ℕ} (hD : 1 ≤ D) {p : ℤ × ℤ} :
    p ∈ quadNormSolutions D M ↔ p.2 ^ 2 + (D : ℤ) * p.1 ^ 2 = (M : ℤ) := by
  rw [quadNormSolutions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun heq ↦ ⟨?_, heq⟩⟩
  have hD_int : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hM_nonneg : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
  have hM_le_sq : (M : ℤ) ≤ (M : ℤ) ^ 2 := by
    rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0
      nlinarith
  have hu_sq : p.1 ^ 2 ≤ (M : ℤ) ^ 2 := by
    have h1 : p.1 ^ 2 ≤ (D : ℤ) * p.1 ^ 2 := le_mul_of_one_le_left (sq_nonneg p.1) hD_int
    linarith [sq_nonneg p.2]
  have hv_sq : p.2 ^ 2 ≤ (M : ℤ) ^ 2 := by
    have h1 : (0 : ℤ) ≤ (D : ℤ) * p.1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg p.1)
    linarith
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma card_quadNormSolutions_one_le_four {D : ℕ} (hD : 1 ≤ D) :
    #(quadNormSolutions D 1) ≤ 4 := by
  have hsub : quadNormSolutions D 1 ⊆ {(0, 1), (0, -1), (1, 0), (-1, 0)} := by
    intro ⟨u, v⟩ hp
    have heq : v ^ 2 + (D : ℤ) * u ^ 2 = 1 := (mem_quadNormSolutions_iff hD).mp hp
    have hD_int : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
    by_cases hu0 : u = 0
    · subst hu0
      rcases sq_eq_one_iff.mp (by linarith : v ^ 2 = 1) with rfl | rfl <;> simp
    · have hu_pos : 1 ≤ u ^ 2 := by
        have hne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        have hnn : 0 ≤ u ^ 2 := sq_nonneg u
        omega
      have hv0 : v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v] : v ^ 2 = 0)
      subst hv0
      rcases sq_eq_one_iff.mp (by nlinarith : u ^ 2 = 1) with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans (by decide)

private def primQuadSolutions (D m : ℕ) : Finset (ℤ × ℤ) :=
  (quadNormSolutions D m).filter fun p ↦ Int.gcd p.1 p.2 = 1

private def quadRoots (D m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun r : ZMod m ↦ r ^ 2 + (D : ZMod m) = 0

private lemma coprime_fst_of_mem_primQuadSolutions {D m : ℕ} (hD : 1 ≤ D)
    {p : ℤ × ℤ} (hp : p ∈ primQuadSolutions D m) :
    Nat.Coprime p.1.natAbs m := by
  rw [primQuadSolutions, Finset.mem_filter, mem_quadNormSolutions_iff hD] at hp
  obtain ⟨heq, hgcd⟩ := hp
  refine Nat.coprime_of_dvd' fun q hq hqu hqm ↦ ?_
  have hq_z_v2 : (q : ℤ) ∣ p.2 ^ 2 := by
    rw [show p.2 ^ 2 = (m : ℤ) - (D : ℤ) * p.1 ^ 2 by linarith]
    exact dvd_sub (Int.ofNat_dvd.mpr hqm)
      (dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd_left.mpr hqu) (by decide)) _)
  have hqv : q ∣ p.2.natAbs :=
    hq.dvd_of_dvd_pow (Int.natAbs_pow p.2 2 ▸ Int.ofNat_dvd_left.mp hq_z_v2)
  have hq_gcd : q ∣ Nat.gcd p.1.natAbs p.2.natAbs := Nat.dvd_gcd hqu hqv
  change Nat.gcd p.1.natAbs p.2.natAbs = 1 at hgcd
  rwa [hgcd] at hq_gcd

private lemma isUnit_fst_zmod_of_mem_primQuadSolutions {D m : ℕ} (hD : 1 ≤ D)
    {p : ℤ × ℤ} (hp : p ∈ primQuadSolutions D m) :
    IsUnit (p.1 : ZMod m) := by
  have hu_nat : IsUnit ((p.1.natAbs : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime p.1.natAbs m).mpr (coprime_fst_of_mem_primQuadSolutions hD hp)
  rcases Int.natAbs_eq p.1 with h | h <;> rw [h]
  · simpa using hu_nat
  · simpa using hu_nat.neg

private def rootOfPrim (m : ℕ) (p : ℤ × ℤ) : ZMod m :=
  (p.2 : ZMod m) * (p.1 : ZMod m)⁻¹

private lemma snd_eq_rootOfPrim_mul_fst {D m : ℕ} (hD : 1 ≤ D)
    {p : ℤ × ℤ} (hp : p ∈ primQuadSolutions D m) :
    (p.2 : ZMod m) = rootOfPrim m p * (p.1 : ZMod m) := by
  dsimp [rootOfPrim]
  rw [mul_assoc, ZMod.inv_mul_of_unit (p.1 : ZMod m)
    (isUnit_fst_zmod_of_mem_primQuadSolutions hD hp), mul_one]

private lemma rootOfPrim_mem_quadRoots {D m : ℕ} [NeZero m] (hD : 1 ≤ D)
    {p : ℤ × ℤ} (hp : p ∈ primQuadSolutions D m) :
    rootOfPrim m p ∈ quadRoots D m := by
  rw [quadRoots, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hu := isUnit_fst_zmod_of_mem_primQuadSolutions hD hp
  have heq_int : p.2 ^ 2 + (D : ℤ) * p.1 ^ 2 = (m : ℤ) := by
    rw [primQuadSolutions, Finset.mem_filter, mem_quadNormSolutions_iff hD] at hp; exact hp.1
  have heq_mod : (p.2 : ZMod m) ^ 2 + (D : ZMod m) * (p.1 : ZMod m) ^ 2 = 0 := by
    simpa using congr_arg (Int.cast : ℤ → ZMod m) heq_int
  have hmul_u2 : (rootOfPrim m p ^ 2 + (D : ZMod m)) * (p.1 : ZMod m) ^ 2 = 0 := by
    calc
      (rootOfPrim m p ^ 2 + (D : ZMod m)) * (p.1 : ZMod m) ^ 2
          = (rootOfPrim m p * (p.1 : ZMod m)) ^ 2 + (D : ZMod m) * (p.1 : ZMod m) ^ 2 := by ring
      _ = (p.2 : ZMod m) ^ 2 + (D : ZMod m) * (p.1 : ZMod m) ^ 2 := by
          rw [← snd_eq_rootOfPrim_mul_fst hD hp]
      _ = 0 := heq_mod
  exact (hu.pow 2).mul_left_eq_zero.mp hmul_u2

private lemma card_fiber_rootOfPrim_le_four {D m : ℕ} [NeZero m] (hD : 1 ≤ D) (r : ZMod m) :
    #((primQuadSolutions D m).filter fun p ↦ rootOfPrim m p = r) ≤ 4 := by
  set F := (primQuadSolutions D m).filter fun p ↦ rootOfPrim m p = r
  rcases F.eq_empty_or_nonempty with hF | ⟨p₁, hp₁⟩
  · simp [hF]
  · obtain ⟨hp₁_prim, hr₁⟩ := Finset.mem_filter.mp hp₁
    have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hm2_ne : (m : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
    have heq₁ : p₁.2 ^ 2 + (D : ℤ) * p₁.1 ^ 2 = (m : ℤ) :=
      ((mem_quadNormSolutions_iff hD).mp (Finset.mem_filter.mp hp₁_prim).1)
    have hv₁_mod : (p₁.2 : ZMod m) = r * (p₁.1 : ZMod m) :=
      hr₁ ▸ snd_eq_rootOfPrim_mul_fst hD hp₁_prim
    have hr_root : r ^ 2 + (D : ZMod m) = 0 := by
      have hmem := rootOfPrim_mem_quadRoots hD hp₁_prim
      rw [hr₁, quadRoots, Finset.mem_filter] at hmem; exact hmem.2
    let ψ : ℤ × ℤ → ℤ × ℤ := fun p₂ ↦
      ((p₁.2 * p₂.1 - p₂.2 * p₁.1) / (m : ℤ),
        (p₁.2 * p₂.2 + (D : ℤ) * p₁.1 * p₂.1) / (m : ℤ))
    have hψ_props : ∀ p₂ ∈ F,
        ψ p₂ ∈ quadNormSolutions D 1 ∧
          p₂.1 = (ψ p₂).2 * p₁.1 + (ψ p₂).1 * p₁.2 ∧
          p₂.2 = (ψ p₂).2 * p₁.2 - (D : ℤ) * (ψ p₂).1 * p₁.1 := by
      intro p₂ hp₂
      obtain ⟨hp₂_prim, hr₂⟩ := Finset.mem_filter.mp hp₂
      have heq₂ : p₂.2 ^ 2 + (D : ℤ) * p₂.1 ^ 2 = (m : ℤ) :=
        ((mem_quadNormSolutions_iff hD).mp (Finset.mem_filter.mp hp₂_prim).1)
      have hv₂_mod : (p₂.2 : ZMod m) = r * (p₂.1 : ZMod m) :=
        hr₂ ▸ snd_eq_rootOfPrim_mul_fst hD hp₂_prim
      have hdvd_A : (m : ℤ) ∣ p₁.2 * p₂.2 + (D : ℤ) * p₁.1 * p₂.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hv₁_mod, hv₂_mod]
        linear_combination (p₁.1 : ZMod m) * (p₂.1 : ZMod m) * hr_root
      have hdvd_B : (m : ℤ) ∣ p₁.2 * p₂.1 - p₂.2 * p₁.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hv₁_mod, hv₂_mod]; ring
      have hB_mul : (m : ℤ) * (ψ p₂).1 = p₁.2 * p₂.1 - p₂.2 * p₁.1 :=
        Int.mul_ediv_cancel' hdvd_B
      have hA_mul : (m : ℤ) * (ψ p₂).2 = p₁.2 * p₂.2 + (D : ℤ) * p₁.1 * p₂.1 :=
        Int.mul_ediv_cancel' hdvd_A
      have hnorm : (ψ p₂).2 ^ 2 + (D : ℤ) * (ψ p₂).1 ^ 2 = (1 : ℕ) := by
        refine mul_left_cancel₀ hm2_ne ?_
        calc
          (m : ℤ) ^ 2 * ((ψ p₂).2 ^ 2 + (D : ℤ) * (ψ p₂).1 ^ 2)
              = ((m : ℤ) * (ψ p₂).2) ^ 2 + (D : ℤ) * ((m : ℤ) * (ψ p₂).1) ^ 2 := by ring
          _ = (p₁.2 * p₂.2 + (D : ℤ) * p₁.1 * p₂.1) ^ 2 +
                (D : ℤ) * (p₁.2 * p₂.1 - p₂.2 * p₁.1) ^ 2 := by rw [hA_mul, hB_mul]
          _ = (p₁.2 ^ 2 + (D : ℤ) * p₁.1 ^ 2) * (p₂.2 ^ 2 + (D : ℤ) * p₂.1 ^ 2) := by ring
          _ = (m : ℤ) ^ 2 * (1 : ℕ) := by rw [heq₁, heq₂]; push_cast; ring
      have hu₂_eq : p₂.1 = (ψ p₂).2 * p₁.1 + (ψ p₂).1 * p₁.2 :=
        mul_left_cancel₀ hm_ne
          (by linear_combination -p₂.1 * heq₁ - p₁.1 * hA_mul - p₁.2 * hB_mul)
      have hv₂_eq : p₂.2 = (ψ p₂).2 * p₁.2 - (D : ℤ) * (ψ p₂).1 * p₁.1 :=
        mul_left_cancel₀ hm_ne
          (by linear_combination -p₂.2 * heq₁ - p₁.2 * hA_mul + (D : ℤ) * p₁.1 * hB_mul)
      exact ⟨(mem_quadNormSolutions_iff hD).mpr hnorm, hu₂_eq, hv₂_eq⟩
    refine (Finset.card_le_card_of_injOn ψ (fun p₂ hp₂ ↦ (hψ_props p₂ hp₂).1) ?_).trans
      (card_quadNormSolutions_one_le_four hD)
    intro p₂ hp₂ p₃ hp₃ heq
    obtain ⟨_, hu₂, hv₂⟩ := hψ_props p₂ hp₂
    obtain ⟨_, hu₃, hv₃⟩ := hψ_props p₃ hp₃
    exact Prod.ext (by rw [hu₂, hu₃, heq]) (by rw [hv₂, hv₃, heq])

private lemma card_primQuadSolutions_le_four_mul_quadRoots {D m : ℕ} [NeZero m] (hD : 1 ≤ D) :
    #(primQuadSolutions D m) ≤ 4 * #(quadRoots D m) := by
  rw [Finset.card_eq_sum_card_fiberwise fun _ hp ↦ rootOfPrim_mem_quadRoots hD hp]
  refine (Finset.sum_le_sum fun r _ ↦ card_fiber_rootOfPrim_le_four hD r).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_quadRoots_mul_le {D a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)]
    (hab : Nat.Coprime a b) :
    #(quadRoots D (a * b)) ≤ #(quadRoots D a) * #(quadRoots D b) := by
  let e := ZMod.chineseRemainder hab
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun r ↦ (e r : ZMod a × ZMod b)) (fun r hr ↦ ?_)
    (fun _ _ _ _ heq ↦ e.injective heq)
  rw [Finset.mem_coe] at hr ⊢
  have hzero : e (r ^ 2 + (D : ZMod (a * b))) = 0 := by
    rw [(Finset.mem_filter.mp hr).2, map_zero]
  rw [map_add, map_pow, map_natCast] at hzero
  rw [Finset.mem_product, quadRoots, quadRoots, Finset.mem_filter, Finset.mem_filter]
  exact ⟨⟨Finset.mem_univ _, congr_arg Prod.fst hzero⟩,
    ⟨Finset.mem_univ _, congr_arg Prod.snd hzero⟩⟩

private lemma dvd_val_sq_add_of_mem_quadRoots {D m : ℕ} [NeZero m] {r : ZMod m}
    (hr : r ∈ quadRoots D m) : m ∣ r.val ^ 2 + D := by
  refine (ZMod.natCast_eq_zero_iff (r.val ^ 2 + D) m).mp ?_
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact (Finset.mem_filter.mp hr).2

private lemma diff_sq_dvd_of_mem_quadRoots {D m : ℕ} [NeZero m] {r r₀ : ZMod m}
    (hr : r ∈ quadRoots D m) (hr₀ : r₀ ∈ quadRoots D m) :
    (m : ℤ) ∣ ((r.val : ℤ) - (r₀.val : ℤ)) * ((r.val : ℤ) + (r₀.val : ℤ)) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination (Finset.mem_filter.mp hr).2 - (Finset.mem_filter.mp hr₀).2

private lemma quadRoots_eq_empty_of_prime_dvd_of_two_le {D p k : ℕ} [NeZero (p ^ k)]
    (hD_sf : Squarefree D) (hp : p.Prime) (hpD : p ∣ D) (hk : 2 ≤ k) :
    quadRoots D (p ^ k) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
  have hdvd_p2 : p ^ 2 ∣ r.val ^ 2 + D :=
    (Nat.pow_dvd_pow p hk).trans (dvd_val_sq_add_of_mem_quadRoots hr)
  have hdvd_p : p ∣ r.val ^ 2 + D := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd_p2
  have hp_rv : p ∣ r.val := hp.dvd_of_dvd_pow ((Nat.dvd_add_left hpD).mp hdvd_p)
  have hp2_D : p * p ∣ D := sq p ▸ (Nat.dvd_add_right (pow_dvd_pow_of_dvd hp_rv 2)).mp hdvd_p2
  exact Nat.squarefree_iff_prime_squarefree.mp hD_sf p hp hp2_D

private lemma card_quadRoots_odd_prime_pow_le {D p k : ℕ} [NeZero (p ^ k)]
    (hD_sf : Squarefree D) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    #(quadRoots D (p ^ k)) ≤ 2 := by
  classical
  by_cases hpD : p ∣ D
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hsub : quadRoots D (p ^ 1) ⊆ {0} := fun r hr ↦ by
        have hdvd_p : p ∣ r.val ^ 2 + D := by
          simpa only [pow_one] using dvd_val_sq_add_of_mem_quadRoots hr
        have hp_rv : p ∣ r.val := hp.dvd_of_dvd_pow ((Nat.dvd_add_left hpD).mp hdvd_p)
        have hval0 : r.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hp_rv (by simpa only [pow_one] using r.val_lt)
        exact Finset.mem_singleton.mpr (by rw [← ZMod.natCast_zmod_val r, hval0, Nat.cast_zero])
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [quadRoots_eq_empty_of_prime_dvd_of_two_le hD_sf hp hpD hk2]; simp
  · rcases (quadRoots D (p ^ k)).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
    · simp [hemp]
    · refine (Finset.card_le_card (t := {r₀, -r₀}) fun r hr ↦ ?_).trans Finset.card_le_two
      set x : ℤ := (r.val : ℤ)
      set y : ℤ := (r₀.val : ℤ)
      have hdvd_nat : p ^ k ∣ (x - y).natAbs * (x + y).natAbs :=
        Int.natAbs_mul (x - y) (x + y) ▸ Int.ofNat_dvd_left.mp (diff_sq_dvd_of_mem_quadRoots hr hr₀)
      have hnot_both : ¬ (p ∣ (x - y).natAbs ∧ p ∣ (x + y).natAbs) := by
        rintro ⟨h1, h2⟩
        have hz_sum : (p : ℤ) ∣ 2 * x := by
          have hadd := dvd_add (Int.ofNat_dvd_left.mpr h1) (Int.ofNat_dvd_left.mpr h2)
          rwa [show (x - y) + (x + y) = 2 * x by ring] at hadd
        have hnat_2x : p ∣ 2 * r.val := by
          have h := Int.ofNat_dvd_left.mp hz_sum
          rwa [show (2 * x).natAbs = 2 * r.val by dsimp only [x]; omega] at h
        rcases hp.dvd_mul.mp hnat_2x with hp_two | hp_rv
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_two)
        · have hdvd_p : p ∣ r.val ^ 2 + D :=
            (dvd_pow_self p (by omega : k ≠ 0)).trans (dvd_val_sq_add_of_mem_quadRoots hr)
          exact hpD ((Nat.dvd_add_right (dvd_pow hp_rv (by decide))).mp hdvd_p)
      by_cases hp_minus : p ∣ (x - y).natAbs
      · have hcop : (p ^ k).Coprime (x + y).natAbs :=
          (hp.coprime_iff_not_dvd.mpr fun h ↦ hnot_both ⟨hp_minus, h⟩).pow_left k
        have hz : ((p ^ k : ℕ) : ℤ) ∣ x - y :=
          Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_right hdvd_nat)
        have hrr : r - r₀ = 0 := by
          simpa [x, y, ZMod.natCast_zmod_val] using
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hz
        simp [sub_eq_zero.mp hrr]
      · have hcop : (p ^ k).Coprime (x - y).natAbs :=
          (hp.coprime_iff_not_dvd.mpr hp_minus).pow_left k
        have hz : ((p ^ k : ℕ) : ℤ) ∣ x + y :=
          Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hdvd_nat)
        have hrr : r + r₀ = 0 := by
          simpa [x, y, ZMod.natCast_zmod_val] using
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hz
        simp [add_eq_zero_iff_eq_neg.mp hrr]

private lemma zmod_two_pow_eq_zero_or_half {k : ℕ} (hk : 1 ≤ k) {z : ℤ}
    (hdvd : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ z) :
    (z : ZMod (2 ^ k)) = 0 ∨ (z : ZMod (2 ^ k)) = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ']; congr 1; omega
  obtain ⟨q, hq⟩ := hdvd
  rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = 2 * t :=
      ⟨q / 2, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hq0)).symm⟩
    exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd z (2 ^ k)).mpr
      ⟨t, by rw [hq, ← h2k]; push_cast; ring⟩)
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = 2 * t + 1 := ⟨q / 2, by omega⟩
    right
    have hsub0 : ((z - (2 ^ (k - 1) : ℕ) : ℤ) : ZMod (2 ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mpr ⟨t, by rw [hq, ← h2k]; push_cast; ring⟩
    rwa [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hsub0

private lemma card_quadRoots_two_pow_le {D k : ℕ} [NeZero (2 ^ k)] (hD_sf : Squarefree D) :
    #(quadRoots D (2 ^ k)) ≤ 4 := by
  classical
  by_cases hk3 : k < 3
  · have hle : #(quadRoots D (2 ^ k)) ≤ Fintype.card (ZMod (2 ^ k)) := Finset.card_le_univ _
    rw [ZMod.card] at hle; exact hle.trans (by interval_cases k <;> decide)
  · push Not at hk3
    by_cases h2D : 2 ∣ D
    · have hk2 : 2 ≤ k := by omega
      rw [quadRoots_eq_empty_of_prime_dvd_of_two_le hD_sf Nat.prime_two h2D hk2]; simp
    · rcases (quadRoots D (2 ^ k)).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
      · simp [hemp]
      · let δ : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
        have hodd_root : ∀ r ∈ quadRoots D (2 ^ k), ¬ 2 ∣ r.val := fun r hr h2r ↦
          h2D ((Nat.dvd_add_right (dvd_pow h2r (by decide))).mp
            ((dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_val_sq_add_of_mem_quadRoots hr)))
        have hsub : quadRoots D (2 ^ k) ⊆ {r₀, -r₀, r₀ + δ, -r₀ + δ} := by
          intro r hr
          have hr_odd : ¬ 2 ∣ r.val := hodd_root r hr
          have hr₀_odd : ¬ 2 ∣ r₀.val := hodd_root r₀ hr₀
          set x : ℤ := (r.val : ℤ)
          set y : ℤ := (r₀.val : ℤ)
          set a : ℤ := (x - y) / 2
          set b : ℤ := (x + y) / 2
          have ha_mul : 2 * a = x - y := Int.mul_ediv_cancel' (by omega)
          have hb_mul : 2 * b = x + y := Int.mul_ediv_cancel' (by omega)
          have hnot_both_even : ¬ (2 ∣ a.natAbs ∧ 2 ∣ b.natAbs) := by
            rintro ⟨ha2, hb2⟩
            have hzx : (2 : ℤ) ∣ x := (show a + b = x by linarith) ▸
              dvd_add (Int.ofNat_dvd_left.mpr ha2) (Int.ofNat_dvd_left.mpr hb2)
            exact hr_odd (Int.ofNat_dvd.mp hzx)
          have hdvd_ab_nat : 2 ^ (k - 2) ∣ a.natAbs * b.natAbs := by
            have h1 : ((2 ^ k : ℕ) : ℤ) ∣ 4 * (a * b) := by
              have h := diff_sq_dvd_of_mem_quadRoots hr hr₀
              rwa [← ha_mul, ← hb_mul, show (2 * a) * (2 * b) = 4 * (a * b) by ring] at h
            have h2k_split : ((2 ^ k : ℕ) : ℤ) = 4 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
              exact_mod_cast (show 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) by rw [← pow_add]; congr 1; omega)
            rw [h2k_split] at h1; rw [← Int.natAbs_mul]
            exact Int.ofNat_dvd_left.mp ((mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp h1)
          have h2k2_mul2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          by_cases ha_even : 2 ∣ a.natAbs
          · have hcop : (2 ^ (k - 2)).Coprime b.natAbs :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr fun hb2 ↦
                hnot_both_even ⟨ha_even, hb2⟩).pow_left (k - 2)
            have hdvd_2a : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ x - y := by
              rw [← ha_mul, ← h2k2_mul2, Nat.cast_mul, Nat.cast_ofNat]
              exact mul_dvd_mul_left 2
                (Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_right hdvd_ab_nat))
            rcases zmod_two_pow_eq_zero_or_half (by omega) hdvd_2a with h0 | hhalf
            · have hrr : r - r₀ = 0 := by simpa [x, y, ZMod.natCast_zmod_val] using h0
              simp [sub_eq_zero.mp hrr]
            · have hrr : r - r₀ = δ := by simpa [x, y, δ, ZMod.natCast_zmod_val] using hhalf
              simp [show r = r₀ + δ by linear_combination hrr]
          · have hcop : (2 ^ (k - 2)).Coprime a.natAbs :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr ha_even).pow_left (k - 2)
            have hdvd_2b : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ x + y := by
              rw [← hb_mul, ← h2k2_mul2, Nat.cast_mul, Nat.cast_ofNat]
              exact mul_dvd_mul_left 2
                (Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hdvd_ab_nat))
            rcases zmod_two_pow_eq_zero_or_half (by omega) hdvd_2b with h0 | hhalf
            · have hrr : r + r₀ = 0 := by simpa [x, y, ZMod.natCast_zmod_val] using h0
              simp [add_eq_zero_iff_eq_neg.mp hrr]
            · have hrr : r + r₀ = δ := by simpa [x, y, δ, ZMod.natCast_zmod_val] using hhalf
              simp [show r = -r₀ + δ by linear_combination hrr]
        have hcard4 : #({r₀, -r₀, r₀ + δ, -r₀ + δ} : Finset (ZMod (2 ^ k))) ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
        exact (Finset.card_le_card hsub).trans hcard4

private lemma card_quadRoots_odd_le_divisors {D : ℕ} (hD_sf : Squarefree D) :
    ∀ {n : ℕ} [NeZero n], Odd n → #(quadRoots D n) ≤ n.divisors.card := by
  intro n
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun n ↦ ∀ [NeZero n], Odd n → #(quadRoots D n) ≤ n.divisors.card) ?_ ?_ ?_ ?_ n
  · intro p k hp hk _ hp_odd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2_dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      obtain ⟨t, ht⟩ := hp_odd; omega
    have hroots := card_quadRoots_odd_prime_pow_le hD_sf hp hp2 hk
    have hdiv : (p ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    omega
  · intro _ h0; simp at h0
  · intro _ _; simpa [ZMod.card] using (Finset.card_le_univ (quadRoots D 1))
  · intro a b ha hb hab iha ihb _ hab_odd
    obtain ⟨ha_odd, hb_odd⟩ := Nat.odd_mul.mp hab_odd
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rw [hab.card_divisors_mul]
    exact (card_quadRoots_mul_le hab).trans (Nat.mul_le_mul (iha ha_odd) (ihb hb_odd))

private lemma card_quadRoots_le_four_mul_divisors {D m : ℕ} [NeZero m] (hD_sf : Squarefree D) :
    #(quadRoots D m) ≤ 4 * m.divisors.card := by
  have hm0 : m ≠ 0 := NeZero.ne m
  obtain ⟨k, m_odd, hm_odd, hm_eq⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero m_odd := ⟨by rintro rfl; simp at hm_odd⟩
  have : NeZero (2 ^ k * m_odd) := ⟨hm_eq ▸ hm0⟩
  have hcop : (2 ^ k).Coprime m_odd := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).pow_left k
    rintro h2; obtain ⟨t, ht⟩ := hm_odd; omega
  have h_eq_card : #(quadRoots D m) = #(quadRoots D (2 ^ k * m_odd)) := by subst hm_eq; rfl
  have hdiv_le : m_odd.divisors.card ≤ m.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 ⟨2 ^ k, hm_eq.trans (mul_comm _ _)⟩)
  calc
    #(quadRoots D m) = #(quadRoots D (2 ^ k * m_odd)) := h_eq_card
    _ ≤ #(quadRoots D (2 ^ k)) * #(quadRoots D m_odd) := card_quadRoots_mul_le hcop
    _ ≤ 4 * m_odd.divisors.card :=
      Nat.mul_le_mul (card_quadRoots_two_pow_le hD_sf) (card_quadRoots_odd_le_divisors hD_sf hm_odd)
    _ ≤ 4 * m.divisors.card := Nat.mul_le_mul_left 4 hdiv_le

private lemma card_quadNormSolutions_le_of_squarefree {D M : ℕ} (hD : 1 ≤ D)
    (hD_sf : Squarefree D) (hM : 1 ≤ M) :
    #(quadNormSolutions D M) ≤ 16 * M.divisors.card ^ 2 := by
  classical
  set G := M.divisors.filter fun g ↦ g ^ 2 ∣ M
  have hcover : quadNormSolutions D M ⊆
      G.biUnion fun g ↦
        (primQuadSolutions D (M / g ^ 2)).image fun q ↦ ((g : ℤ) * q.1, (g : ℤ) * q.2) := by
    intro ⟨u, v⟩ hp
    have heq : v ^ 2 + (D : ℤ) * u ^ 2 = (M : ℤ) := (mem_quadNormSolutions_iff hD).mp hp
    set g : ℕ := Int.gcd u v
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
      obtain ⟨hu0, hv0⟩ := Int.gcd_eq_zero_iff.mp hg0; subst hu0 hv0; omega
    set u' : ℤ := u / (g : ℤ)
    set v' : ℤ := v / (g : ℤ)
    have hu_eq : (g : ℤ) * u' = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left u v)
    have hv_eq : (g : ℤ) * v' = v := Int.mul_ediv_cancel' (Int.gcd_dvd_right u v)
    have hgcd_one : Int.gcd u' v' = 1 := by
      refine Nat.eq_of_mul_eq_mul_left hg_pos ?_
      calc
        g * Nat.gcd u'.natAbs v'.natAbs
            = Nat.gcd (g * u'.natAbs) (g * v'.natAbs) := (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd ((g : ℤ) * u').natAbs ((g : ℤ) * v').natAbs := by simp [Int.natAbs_mul]
        _ = g * 1 := by rw [hu_eq, hv_eq]; change g = g * 1; ring
    have hM_mul : (M : ℤ) = ((g ^ 2 : ℕ) : ℤ) * (v' ^ 2 + (D : ℤ) * u' ^ 2) := by
      rw [← heq, ← hu_eq, ← hv_eq]; push_cast; ring
    have hg2_dvd : g ^ 2 ∣ M := Int.ofNat_dvd.mp ⟨v' ^ 2 + (D : ℤ) * u' ^ 2, hM_mul⟩
    have hg_mem : g ∈ G := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self g (by decide : 2 ≠ 0)).trans hg2_dvd, by omega⟩, hg2_dvd⟩
    have hm_eq : v' ^ 2 + (D : ℤ) * u' ^ 2 = ((M / g ^ 2 : ℕ) : ℤ) :=
      mul_left_cancel₀ (by positivity : ((g ^ 2 : ℕ) : ℤ) ≠ 0)
        (by rw [← hM_mul]; exact_mod_cast (Nat.mul_div_cancel' hg2_dvd).symm)
    exact Finset.mem_biUnion.mpr ⟨g, hg_mem, Finset.mem_image.mpr
      ⟨(u', v'), Finset.mem_filter.mpr ⟨(mem_quadNormSolutions_iff hD).mpr hm_eq, hgcd_one⟩,
        Prod.ext hu_eq hv_eq⟩⟩
  have hterm_le : ∀ g ∈ G, #(primQuadSolutions D (M / g ^ 2)) ≤ 16 * M.divisors.card := by
    intro g hg
    obtain ⟨_, hg2_dvd⟩ := Finset.mem_filter.mp hg
    set m := M / g ^ 2
    have hm_mul : g ^ 2 * m = M := Nat.mul_div_cancel' hg2_dvd
    have : NeZero m := ⟨fun hm0 ↦ by simp [hm0] at hm_mul; omega⟩
    have hm_div : m.divisors.card ≤ M.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega)
        ⟨g ^ 2, hm_mul.symm.trans (mul_comm _ _)⟩)
    calc
      #(primQuadSolutions D m) ≤ 4 * #(quadRoots D m) :=
        card_primQuadSolutions_le_four_mul_quadRoots hD
      _ ≤ 4 * (4 * m.divisors.card) :=
        Nat.mul_le_mul_left 4 (card_quadRoots_le_four_mul_divisors hD_sf)
      _ ≤ 16 * M.divisors.card := by omega
  calc
    #(quadNormSolutions D M)
        ≤ ∑ g ∈ G, #((primQuadSolutions D (M / g ^ 2)).image
            fun q ↦ ((g : ℤ) * q.1, (g : ℤ) * q.2)) :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ g ∈ G, #(primQuadSolutions D (M / g ^ 2)) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _g ∈ G, 16 * M.divisors.card := Finset.sum_le_sum hterm_le
    _ = #G * (16 * M.divisors.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M.divisors.card * (16 * M.divisors.card) :=
      Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = 16 * M.divisors.card ^ 2 := by ring

/-- **Universal binary quadratic representation bound**: for every positive coefficient `D ≥ 1`
and positive target `M ≥ 1`, the number of integer solutions `(u, v) ∈ ℤ × ℤ` to
`v ^ 2 + D * u ^ 2 = M` is at most `16 * M.divisors.card ^ 2`. -/
theorem card_quadNormSolutions_le_sixteen_mul_sq_divisors {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    #(quadNormSolutions D M) ≤ 16 * M.divisors.card ^ 2 := by
  obtain ⟨a, b, ha_pos, hb_pos, hba, ha_sf⟩ := Nat.sq_mul_squarefree_of_pos hD
  refine (Finset.card_le_card_of_injOn (fun p : ℤ × ℤ ↦ ((b : ℤ) * p.1, p.2)) ?_ ?_).trans
    (card_quadNormSolutions_le_of_squarefree ha_pos ha_sf hM)
  · intro p hp
    have heq := (mem_quadNormSolutions_iff hD).mp hp
    have hD_cast : (D : ℤ) = (b : ℤ) ^ 2 * (a : ℤ) := by exact_mod_cast hba.symm
    exact (mem_quadNormSolutions_iff ha_pos).mpr (by linear_combination heq - p.1 ^ 2 * hD_cast)
  · intro p₁ _ p₂ _ heq
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
    exact Prod.ext (mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) hfst) hsnd

end QuadraticNormSolutions

section IteratedLogBound

private lemma div_log_mono_of_exp_one_le {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlog_u_ge : 1 ≤ Real.log u :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hu)
  have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge
  have hlog_v_pos : 0 < Real.log v := hlog_u_pos.trans_le (Real.log_le_log hu_pos huv)
  have hsub : Real.log v - Real.log u ≤ v / u - 1 := by
    simpa [Real.log_div hv_pos.ne' hu_pos.ne'] using
      Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  have hu_mul : u * (Real.log v - Real.log u) ≤ v - u := by
    calc
      u * (Real.log v - Real.log u) ≤ u * (v / u - 1) :=
        mul_le_mul_of_nonneg_left hsub hu_pos.le
      _ = v - u := by field_simp [hu_pos.ne']
  have hbound : u * Real.log v - u * Real.log u ≤ (v - u) * Real.log u := by
    calc
      u * Real.log v - u * Real.log u = u * (Real.log v - Real.log u) := by ring
      _ ≤ v - u := hu_mul
      _ ≤ (v - u) * Real.log u := le_mul_of_one_le_right (sub_nonneg.mpr huv) hlog_u_ge
  exact (div_le_div_iff₀ hlog_u_pos hlog_v_pos).mpr (by linarith)

private lemma log_div_log_log_mono_of_sixteen_le {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
  have hexp_le : Real.exp (Real.exp 1) ≤ 16 := by
    calc
      Real.exp (Real.exp 1) ≤ Real.exp (Real.log 16) :=
        (Real.exp_strictMono (by linarith : Real.exp 1 < Real.log 16)).le
      _ = 16 := Real.exp_log (by norm_num)
  have hlog_x_ge : Real.exp 1 ≤ Real.log x :=
    (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (hexp_le.trans hx))
  exact div_log_mono_of_exp_one_le hlog_x_ge (Real.log_le_log (by linarith) hxy)

private lemma one_le_logb_div_logb_logb {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
      1 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set u : ℝ := Real.logb 2 (n : ℝ)
  have hu_gt_one : 1 < u := by
    rw [show u = Real.logb 2 (n : ℝ) from rfl, Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log zero_lt_two (by linarith)
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt_one
  have hlogbu_pos : 0 < Real.logb 2 u := by rw [Real.logb]; exact div_pos hlogu_pos hlog2_pos
  refine ⟨hlogbu_pos, (one_le_div hlogbu_pos).mpr ?_⟩
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_le : Real.log u ≤ u / 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
    rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith [div_le_div_of_nonneg_left hu_pos.le zero_lt_two hexp_ge_two]
  rw [Real.logb]
  calc
    Real.log u / Real.log 2 ≤ Real.log u / (1 / 2) :=
      div_le_div_of_nonneg_left hlogu_pos.le (by norm_num) hlog2_gt_half.le
    _ = 2 * Real.log u := by ring
    _ ≤ u := by linarith

/-- **Uniform iterated-logarithm bound for binary quadratic norm solutions**: for any polynomial
scale `B * n ^ expK` (`1 ≤ B`, `1 ≤ expK`), there exists `c > 0` such that for every `n ≥ 3`,
`D ≥ 1`, and `1 ≤ M ≤ B * n ^ expK`,
`#(quadNormSolutions D M) ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ)))`. -/
theorem exists_quadNormSolutions_rpow_bound (B expK : ℕ) (hB : 1 ≤ B) (hexp : 1 ≤ expK) :
    ∃ c > (0 : ℝ), ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ ⦃D M : ℕ⦄, 1 ≤ D → 1 ≤ M → M ≤ B * n ^ expK →
      (#(quadNormSolutions D M) : ℝ) ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  have hev := (Nat.eventually_card_divisors_le_two_rpow_log_div_log_log zero_lt_one).and
    (Filter.eventually_ge_atTop (16 : ℕ))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  let A : ℕ := 2 * (B + expK)
  let c : ℝ := max (4 + 4 * (A : ℝ)) (16 * (M₀ : ℝ) ^ 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c, hc_pos, fun n hn D M hD hM hM_upper ↦ ?_⟩
  obtain ⟨_, hratio_ge_one⟩ := one_le_logb_div_logb_logb hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow_rewrite : (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) =
      (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))) := by
    calc
      (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ)))
          = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
            rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
      _ = (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))) := by
            rw [← Real.rpow_mul zero_le_two]; congr 1; ring
  rw [hrpow_rewrite]
  have hcard_real : (#(quadNormSolutions D M) : ℝ) ≤ 16 * (M.divisors.card : ℝ) ^ 2 := by
    exact_mod_cast card_quadNormSolutions_le_sixteen_mul_sq_divisors hD hM
  by_cases hMM₀ : M < M₀
  · have hdiv_real : (M.divisors.card : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (Nat.card_divisors_le_self M).trans hMM₀.le
    have hbound1 : (#(quadNormSolutions D M) : ℝ) ≤ 16 * (M₀ : ℝ) ^ 2 :=
      hcard_real.trans (by gcongr)
    have hbound2 : (16 * (M₀ : ℝ) ^ 2 : ℝ) ≤ (2 : ℝ) ^ (16 * (M₀ : ℝ) ^ 2) := by
      set K : ℕ := 16 * M₀ ^ 2
      have hK_cast : (K : ℝ) = 16 * (M₀ : ℝ) ^ 2 := by push_cast [K]; ring
      rw [← hK_cast, Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self.le
    have hc_ge : 16 * (M₀ : ℝ) ^ 2 ≤ c := le_max_right _ _
    have hexp_ge : 16 * (M₀ : ℝ) ^ 2 ≤
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) :=
      (by linarith : 16 * (M₀ : ℝ) ^ 2 ≤ c * 1).trans
        (mul_le_mul_of_nonneg_left hratio_ge_one hc_pos.le)
    exact (hbound1.trans hbound2).trans (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge)
  · push Not at hMM₀
    obtain ⟨hWR, hM16⟩ := hM₀ M hMM₀
    have hWR_clean : (M.divisors.card : ℝ) ≤
        (2 : ℝ) ^ (2 * Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))) := by
      simpa [show (1 : ℝ) + 1 = 2 by ring] using hWR
    have hB_le_pow : B ≤ n ^ B :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n) B)
    have hA_nat_ge : 4 ≤ A := by omega
    have hM_le_powA : M ≤ n ^ A := by
      calc
        M ≤ B * n ^ expK := hM_upper
        _ ≤ n ^ B * n ^ expK := Nat.mul_le_mul_right _ hB_le_pow
        _ = n ^ (B + expK) := (pow_add n B expK).symm
        _ ≤ n ^ A := Nat.pow_le_pow_right (by omega : 0 < n) (by omega : B + expK ≤ A)
    have hmono := log_div_log_log_mono_of_sixteen_le
      (by exact_mod_cast hM16 : (16 : ℝ) ≤ (M : ℝ))
      (by exact_mod_cast hM_le_powA : (M : ℝ) ≤ (n : ℝ) ^ A)
    have hA_ge4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_nat_ge
    have hlog2_gt_quarter : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hAlogn_ge : Real.logb 2 (n : ℝ) ≤ (A : ℝ) * Real.log (n : ℝ) := by
      rw [Real.logb]
      have hinv : 1 / Real.log 2 ≤ (A : ℝ) :=
        ((div_le_iff₀ hlog2_pos).mpr (by linarith) : 1 / Real.log 2 ≤ 4).trans hA_ge4
      calc
        Real.log (n : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (n : ℝ) := by ring
        _ ≤ (A : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hinv hlogn_pos.le
    have hlogb_gt1 : 1 < Real.logb 2 (n : ℝ) := by
      rw [Real.logb, one_lt_div hlog2_pos]
      exact Real.log_lt_log zero_lt_two (by exact_mod_cast (by omega : 2 < n))
    have hlog_logb_pos : 0 < Real.log (Real.logb 2 (n : ℝ)) := Real.log_pos hlogb_gt1
    have hdenom_ge : Real.log (Real.logb 2 (n : ℝ)) ≤ Real.log (Real.log ((n : ℝ) ^ A)) := by
      rw [Real.log_pow]; exact Real.log_le_log (by linarith) hAlogn_ge
    have hratio_M_le : Real.log (M : ℝ) / Real.log (Real.log (M : ℝ)) ≤
        (A : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      calc
        Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))
            ≤ Real.log ((n : ℝ) ^ A) / Real.log (Real.log ((n : ℝ) ^ A)) := hmono
        _ ≤ Real.log ((n : ℝ) ^ A) / Real.log (Real.logb 2 (n : ℝ)) := by
            refine div_le_div_of_nonneg_left ?_ hlog_logb_pos hdenom_ge
            rw [Real.log_pow]; positivity
        _ = (A : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
            rw [Real.log_pow, Real.logb, Real.logb]
            field_simp [hlog2_pos.ne', hlog_logb_pos.ne']
    have hcard_pow : (#(quadNormSolutions D M) : ℝ) ≤
        (2 : ℝ) ^ (4 + 4 * (Real.log (M : ℝ) / Real.log (Real.log (M : ℝ)))) := by
      calc
        (#(quadNormSolutions D M) : ℝ) ≤ 16 * (M.divisors.card : ℝ) ^ 2 := hcard_real
        _ ≤ (2 : ℝ) ^ (4 : ℝ) *
              ((2 : ℝ) ^ (2 * Real.log (M : ℝ) / Real.log (Real.log (M : ℝ)))) ^ 2 := by
            rw [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]; gcongr
        _ = (2 : ℝ) ^ (4 + 4 * (Real.log (M : ℝ) / Real.log (Real.log (M : ℝ)))) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
            congr 1; ring
    refine hcard_pow.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hc_ge : 4 + 4 * (A : ℝ) ≤ c := le_max_left _ _
    set R := Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))
    calc
      4 + 4 * (Real.log (M : ℝ) / Real.log (Real.log (M : ℝ)))
          ≤ 4 * R + 4 * ((A : ℝ) * R) := by nlinarith
      _ = (4 + 4 * (A : ℝ)) * R := by ring
      _ ≤ c * R := mul_le_mul_of_nonneg_right hc_ge (by linarith)

/-- Canonical benchmark witness: for `D = 1` and `M = 5`, `quadNormSolutions 1 5` has cardinality
`8` (the eight Gaussian lattice points `(±1, ±2)` and `(±2, ±1)`), strictly below
`16 * (5 : ℕ).divisors.card ^ 2 = 64`. -/
theorem card_quadNormSolutions_one_five : #(quadNormSolutions 1 5) = 8 := by decide

end IteratedLogBound

end Papers.arxiv_2412_02866
