module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Clare, "A universal robust bound
   for the intrinsic Bayes factor", arXiv:2402.06112, https://arxiv.org/abs/2402.06112. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Bayes Factors, Minimal Training Samples, and Universal IBF Bounds

Foundational definitions and finite-sample inequalities for objective Bayes factors, minimal
training samples, Intrinsic Bayes Factors (IBFs), Expected Posterior (EP) priors, the universal
theoretical and empirical IBF bounds, and the Sellke--Bayarri--Berger $-e p \log p$ lower bound.

## Main declarations

- `marginal`, `posteriorDensity`, `bayesFactor`, `posteriorModelProb`, `priorOdds`,
  `renormalizedMarginal`: Bayes factors and posterior model probability identities (Chapter 2).
- `IsProperTrainingSample`, `IsMinimalTrainingSample`, `trainingSubsets`, `card_trainingSubsets`,
  `tendsto_card_trainingSubsets_atTop`, `sum_strictMono_eq_sum_trainingSubsets`: minimal training
  samples and the subset-sum representation of $D_{n,k}$ (Section 2.5).
- `trainedBayesFactor`, `trainedBayesFactor_eq_mul`: Berger--Pericchi factorization of the trained
  Bayes factor (Section 2.6, Lemma 2.1).
- `epPrior`, `integral_epPrior_eq_one`, `epBayesFactor`: Expected Posterior priors and Bayes
  factors (Section 2.7).
- `aibf10`, `aibf01`, `empIbfUpperBound`, `empIbfLowerBound`, `ibfUpperBound`, `ibfLowerBound`,
  `aibf10_le_empIbfUpperBound`, `empIbfUpperBound_le_ibfUpperBound`,
  `ibfLowerBound_le_empIbfLowerBound`, `empIbfLowerBound_le_aibf01`, `geomMean_le_sup'`,
  `harmMean_le_sup'`: universal ordering between AIBF, empirical IBF bounds, and theoretical IBF
  bounds (Chapter 3, Sections 3.1--3.3).
- `IsValidPValue`, `sellkeLowerBound`, `sellkeLowerBound_nonneg`, `sellkeLowerBound_le_one`,
  `sellkeLowerBound_strictMonoOn`: valid p-values and the Sellke--Bayarri--Berger lower bound
  (Section 3.3.1).

## Source correspondence

From `Paper_2024.tex` (`arXiv:2402.06112`):
- Chapter 2 (§2.1--§2.4, lines 108--159): `marginal`, `posteriorDensity`, `bayesFactor`,
  `posteriorModelProb`, `posteriorModelProb_eq_inv_sum_odds`,
  `posteriorModelProb_div_eq_priorOdds_mul_bayesFactor`, `renormalizedMarginal_div_eq_bayesFactor`.
- Chapter 2 (§2.5, lines 160--177): `IsProperTrainingSample`, `IsMinimalTrainingSample`,
  `trainingSubsets`, `card_trainingSubsets`, `tendsto_card_trainingSubsets_atTop`,
  `sum_strictMono_eq_sum_trainingSubsets`.
- Chapter 2 (§2.6, `\label{LemmaTrainedBF}`, lines 211--252): `trainedBayesFactor`,
  `trainedBayesFactor_eq_mul`.
- Chapter 2 (§2.7, lines 282--293): `epPrior`, `integral_epPrior_eq_one`, `epBayesFactor`.
- Chapter 3 (§3.1--§3.3, `\label{AIBF10}`, `\label{AIBF01}`, `\label{ESS}`, lines 294--335):
  `aibf10`, `aibf01`, `empIbfUpperBound`, `empIbfLowerBound`, `ibfUpperBound`, `ibfLowerBound`,
  and the ordering theorems.
- Chapter 3 (§3.3.1, Definition 3, lines 336--355): `IsValidPValue`, `sellkeLowerBound`,
  `sellkeLowerBound_nonneg`, `sellkeLowerBound_le_one`, `sellkeLowerBound_strictMonoOn`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Finset Topology

namespace Papers.arxiv_2402_06112

/-! ### Chapter 2: Marginals, Bayes Factors, and Posterior Model Probabilities -/

section BayesFactors

variable {Data Θ Θ₀ Θ₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]

/-- The marginal (predictive) density $m(y) = \int f(y \mid \theta) \pi(\theta)\, d\nu(\theta)$
associated with likelihood `f`, prior density `prior`, and reference measure `ν`. -/
def marginal (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ) (y : Data) : ℝ :=
  ∫ θ, f y θ * prior θ ∂ν

lemma marginal_def (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ) (y : Data) :
    marginal ν f prior y = ∫ θ, f y θ * prior θ ∂ν := rfl

/-- The posterior density $\pi(\theta \mid y) = f(y \mid \theta) \pi(\theta) / m(y)$ given data
`y`. -/
def posteriorDensity (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ) (y : Data) (θ : Θ) : ℝ :=
  f y θ * prior θ / marginal ν f prior y

lemma posteriorDensity_def (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ) (y : Data) (θ : Θ) :
    posteriorDensity ν f prior y θ = f y θ * prior θ / marginal ν f prior y := rfl

/-- Whenever the marginal likelihood `marginal ν f prior y` is nonzero, the posterior density
integrates to `1` against `ν`. -/
theorem integral_posteriorDensity_eq_one {ν : Measure Θ} {f : Data → Θ → ℝ} {prior : Θ → ℝ}
    {y : Data} (hm : marginal ν f prior y ≠ 0) :
    ∫ θ, posteriorDensity ν f prior y θ ∂ν = 1 := by
  simp_rw [posteriorDensity_def, div_eq_mul_inv]
  rw [integral_mul_const, ← marginal_def]
  exact mul_inv_cancel₀ hm

/-- The Bayes factor $B_{ij}(y) = m_i(y) / m_j(y)$ comparing model $M_i$ against model $M_j$. -/
def bayesFactor (m₀ m₁ : Data → ℝ) (y : Data) : ℝ :=
  m₀ y / m₁ y

lemma bayesFactor_def (m₀ m₁ : Data → ℝ) (y : Data) :
    bayesFactor m₀ m₁ y = m₀ y / m₁ y := rfl

/-- Reciprocal identity $B_{01}(y) \cdot B_{10}(y) = 1$ for nonzero marginals. -/
theorem bayesFactor_mul_symm {m₀ m₁ : Data → ℝ} {y : Data} (h₀ : m₀ y ≠ 0) (h₁ : m₁ y ≠ 0) :
    bayesFactor m₀ m₁ y * bayesFactor m₁ m₀ y = 1 := by
  rw [bayesFactor_def, bayesFactor_def]
  field_simp [h₀, h₁]

/-- Reciprocal identity $B_{01}(y) = B_{10}(y)^{-1}$. -/
theorem bayesFactor_eq_inv (m₀ m₁ : Data → ℝ) (y : Data) :
    bayesFactor m₀ m₁ y = (bayesFactor m₁ m₀ y)⁻¹ := by
  rw [bayesFactor_def, bayesFactor_def, inv_div]

/-- Positivity of the Bayes factor when both marginals are strictly positive. -/
theorem bayesFactor_pos {m₀ m₁ : Data → ℝ} {y : Data} (h₀ : 0 < m₀ y) (h₁ : 0 < m₁ y) :
    0 < bayesFactor m₀ m₁ y :=
  div_pos h₀ h₁

/-- Nonnegativity of the Bayes factor when both marginals are nonnegative. -/
theorem bayesFactor_nonneg {m₀ m₁ : Data → ℝ} {y : Data} (h₀ : 0 ≤ m₀ y) (h₁ : 0 ≤ m₁ y) :
    0 ≤ bayesFactor m₀ m₁ y :=
  div_nonneg h₀ h₁

/-- Scaling the prior densities by constants scales the Bayes factor by their ratio. -/
theorem bayesFactor_smul_prior {ν₀ : Measure Θ₀} {ν₁ : Measure Θ₁}
    {f₀ : Data → Θ₀ → ℝ} {f₁ : Data → Θ₁ → ℝ} {prior₀ : Θ₀ → ℝ} {prior₁ : Θ₁ → ℝ}
    (c₀ c₁ : ℝ) (y : Data) :
    bayesFactor (marginal ν₀ f₀ (fun θ ↦ c₀ * prior₀ θ))
        (marginal ν₁ f₁ (fun θ ↦ c₁ * prior₁ θ)) y =
      (c₀ / c₁) * bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) y := by
  have h0 : marginal ν₀ f₀ (fun θ ↦ c₀ * prior₀ θ) y = c₀ * marginal ν₀ f₀ prior₀ y := by
    rw [marginal_def, marginal_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun θ ↦ by ring)
  have h1 : marginal ν₁ f₁ (fun θ ↦ c₁ * prior₁ θ) y = c₁ * marginal ν₁ f₁ prior₁ y := by
    rw [marginal_def, marginal_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun θ ↦ by ring)
  rw [bayesFactor_def, bayesFactor_def, h0, h1]
  ring

end BayesFactors

section PriorOdds

variable {ι : Type*}

/-- Prior odds $O_{ij} = \pi(M_i) / \pi(M_j)$ of model $M_i$ over model $M_j$. -/
def priorOdds (πM : ι → ℝ) (i j : ι) : ℝ :=
  πM i / πM j

lemma priorOdds_def (πM : ι → ℝ) (i j : ι) : priorOdds πM i j = πM i / πM j := rfl

end PriorOdds

section PosteriorModelProbs

variable {ι : Type*} [Fintype ι]

/-- Posterior model probability $P(M_i \mid y) = \pi(M_i) m_i(y) / \sum_k \pi(M_k) m_k(y)$. -/
def posteriorModelProb (πM m : ι → ℝ) (i : ι) : ℝ :=
  πM i * m i / ∑ k : ι, πM k * m k

lemma posteriorModelProb_def (πM m : ι → ℝ) (i : ι) :
    posteriorModelProb πM m i = πM i * m i / ∑ k : ι, πM k * m k := rfl

/-- Re-normalized marginal $\overline{m}_i(y) = m_i(y) / \sum_k m_k(y)$ under uniform model
priors. -/
def renormalizedMarginal (m : ι → ℝ) (i : ι) : ℝ :=
  m i / ∑ k : ι, m k

lemma renormalizedMarginal_def (m : ι → ℝ) (i : ι) :
    renormalizedMarginal m i = m i / ∑ k : ι, m k := rfl

/-- Representation of the posterior model probability via prior odds and Bayes factors:
$P(M_i \mid y) = \left[\sum_k O_{ki} (m_k / m_i)\right]^{-1}$. -/
theorem posteriorModelProb_eq_inv_sum_odds {πM m : ι → ℝ} {i : ι}
    (hπ : πM i ≠ 0) (hm : m i ≠ 0) :
    posteriorModelProb πM m i = (∑ k : ι, priorOdds πM k i * (m k / m i))⁻¹ := by
  rw [posteriorModelProb_def]
  have hsum : ∑ k : ι, priorOdds πM k i * (m k / m i) =
      (∑ k : ι, πM k * m k) / (πM i * m i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [priorOdds_def]
    field_simp [hπ, hm]
  rw [hsum, inv_div]

/-- Posterior odds equal the product of prior odds and the Bayes factor:
$P(M_i \mid y) / P(M_j \mid y) = O_{ij} (m_i / m_j)$. -/
theorem posteriorModelProb_div_eq_priorOdds_mul_bayesFactor {πM m : ι → ℝ} {i j : ι}
    (hsum : ∑ k : ι, πM k * m k ≠ 0) :
    posteriorModelProb πM m i / posteriorModelProb πM m j = priorOdds πM i j * (m i / m j) := by
  rw [posteriorModelProb_def, posteriorModelProb_def, priorOdds_def]
  rw [div_div_div_cancel_right₀ hsum]
  ring

/-- Ratio of re-normalized marginals equals the Bayes factor:
$\overline{m}_i / \overline{m}_j = m_i / m_j$. -/
theorem renormalizedMarginal_div_eq_bayesFactor {m : ι → ℝ} {i j : ι}
    (hsum : ∑ k : ι, m k ≠ 0) :
    renormalizedMarginal m i / renormalizedMarginal m j = m i / m j := by
  rw [renormalizedMarginal_def, renormalizedMarginal_def, div_div_div_cancel_right₀ hsum]

end PosteriorModelProbs

/-! ### Section 2.5: Minimal Training Samples and $D_{n,k}$ -/

section MinimalTrainingSamples

variable {Data Θ : Type*} [MeasurableSpace Θ]

/-- A training sample `d` is proper for model `(ν, f, prior)` if the weighted likelihood
$\theta \mapsto f(d \mid \theta)\pi(\theta)$ is integrable against `ν` and has strictly positive
marginal $0 < m(d)$. -/
def IsProperTrainingSample (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ) (d : Data) : Prop :=
  Integrable (fun θ ↦ f d θ * prior θ) ν ∧ 0 < marginal ν f prior d

lemma isProperTrainingSample_iff (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ) (d : Data) :
    IsProperTrainingSample ν f prior d ↔
      Integrable (fun θ ↦ f d θ * prior θ) ν ∧ 0 < marginal ν f prior d := Iff.rfl

/-- An index subset `s : Finset (Fin n)` is a minimal training sample for a sample-indexed model
family `sub : Finset (Fin n) → Data` if `sub s` is proper and no strict subset of `s` is
proper. -/
def IsMinimalTrainingSample {n : ℕ} (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (sub : Finset (Fin n) → Data) (s : Finset (Fin n)) : Prop :=
  IsProperTrainingSample ν f prior (sub s) ∧
    ∀ t : Finset (Fin n), t ⊂ s → ¬ IsProperTrainingSample ν f prior (sub t)

lemma isMinimalTrainingSample_iff {n : ℕ} (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (sub : Finset (Fin n) → Data) (s : Finset (Fin n)) :
    IsMinimalTrainingSample ν f prior sub s ↔
      IsProperTrainingSample ν f prior (sub s) ∧
        ∀ t : Finset (Fin n), t ⊂ s → ¬ IsProperTrainingSample ν f prior (sub t) := Iff.rfl

/-- The set $D_{n,k}$ of all $k$-element training index subsets of `{0, ..., n - 1}`. -/
def trainingSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard k Finset.univ

lemma trainingSubsets_def (n k : ℕ) :
    trainingSubsets n k = Finset.powersetCard k Finset.univ := rfl

/-- The number of minimal training subsets of size $k$ from a sample of size $n$ is
$|D_{n,k}| = \binom{n}{k}$. -/
@[simp]
theorem card_trainingSubsets (n k : ℕ) : #(trainingSubsets n k) = Nat.choose n k := by
  simp [trainingSubsets_def]

/-- For $k \le n$, the set $D_{n,k}$ of size-$k$ training subsets is nonempty. -/
theorem trainingSubsets_nonempty {n k : ℕ} (hkn : k ≤ n) : (trainingSubsets n k).Nonempty := by
  rw [← Finset.card_pos, card_trainingSubsets]
  exact Nat.choose_pos hkn

private lemma sub_add_one_le_choose : ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → n - k + 1 ≤ Nat.choose n k := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro n _ hkn
    cases m with
    | zero =>
      have h1 : Nat.choose n (0 + 1) = n := Nat.choose_one_right n
      omega
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := Nat.succ_pos _
      have hnm : m' + 1 ≤ n - 1 := by omega
      have hstep : Nat.choose (n - 1) (m' + 1) ≤ Nat.choose n (m' + 1 + 1) := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_rhs => rw [hn1, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      have hih := ih hm1 hnm
      omega

/-- For every fixed training sample size $k \ge 1$, the cardinality $|D_{n,k}| = \binom{n}{k}$
diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_card_trainingSubsets_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (#(trainingSubsets n k) : ℝ)) atTop atTop := by
  simp_rw [card_trainingSubsets]
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max k (Nat.ceil M + k), fun n hn ↦ ?_⟩
  have h1 : k ≤ n := le_trans (le_max_left _ _) hn
  have h2 : Nat.ceil M + k ≤ n := le_trans (le_max_right _ _) hn
  have hchoose : n - k + 1 ≤ Nat.choose n k := sub_add_one_le_choose hk h1
  have hM : M ≤ (n - k + 1 : ℕ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hnat : Nat.ceil M ≤ n - k + 1 := by omega
    exact le_trans hceil (by exact_mod_cast hnat)
  exact le_trans hM (by exact_mod_cast hchoose)

/-- The finite sum of a function over all strictly increasing index $k$-tuples
$i_1 < i_2 < \dots < i_k$ in `Fin n` equals the sum over the $k$-element subsets
$d \in D_{n,k}$, matching the boxed subset-sum identity for AIBF. -/
theorem sum_strictMono_eq_sum_trainingSubsets {n k : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ e : Fin k ↪o Fin n, g (Finset.univ.map e.toEmbedding) =
      ∑ d ∈ trainingSubsets n k, g d := by
  refine Finset.sum_bij (fun (e : Fin k ↪o Fin n) _ ↦ Finset.univ.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro e _
    rw [trainingSubsets_def, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp⟩
  · intro e₁ _ e₂ _ heq
    have h1 : e₁ = (Finset.univ.map e₁.toEmbedding).orderEmbOfFin (by simp) :=
      DFunLike.ext e₁ _ fun i ↦ congrFun (Finset.orderEmbOfFin_unique
        (s := Finset.univ.map e₁.toEmbedding) (h := by simp) (f := e₁)
        (fun j ↦ Finset.mem_map_of_mem e₁.toEmbedding (Finset.mem_univ j)) e₁.strictMono) i
    have h2 : e₂ = (Finset.univ.map e₂.toEmbedding).orderEmbOfFin (by simp) :=
      DFunLike.ext e₂ _ fun i ↦ congrFun (Finset.orderEmbOfFin_unique
        (s := Finset.univ.map e₂.toEmbedding) (h := by simp) (f := e₂)
        (fun j ↦ Finset.mem_map_of_mem e₂.toEmbedding (Finset.mem_univ j)) e₂.strictMono) i
    rw [h1, h2]
    congr 1
  · intro d hd
    rw [trainingSubsets_def, Finset.mem_powersetCard] at hd
    refine ⟨d.orderEmbOfFin hd.2, Finset.mem_univ _, ?_⟩
    ext x
    simp
  · intro e _
    rfl

end MinimalTrainingSamples

/-! ### Sections 2.6--2.7: Trained Bayes Factor (Lemma 2.1) and EP Bayes Factor -/

section TrainedAndEP

variable {Data Θ Θ₀ Θ₁ ι : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]

/-- The trained (intrinsic) Bayes factor $B_{ij}(y(-\ell) \mid y(\ell))$ formed by integrating
the remaining-sample likelihood against the proper posterior obtained from the minimal training
sample `yTrain`. -/
def trainedBayesFactor (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yRest yTrain : Data) : ℝ :=
  (∫ θ₀, f₀ yRest θ₀ * posteriorDensity ν₀ f₀ prior₀ yTrain θ₀ ∂ν₀) /
    (∫ θ₁, f₁ yRest θ₁ * posteriorDensity ν₁ f₁ prior₁ yTrain θ₁ ∂ν₁)

lemma trainedBayesFactor_def (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yRest yTrain : Data) :
    trainedBayesFactor ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yTrain =
      (∫ θ₀, f₀ yRest θ₀ * posteriorDensity ν₀ f₀ prior₀ yTrain θ₀ ∂ν₀) /
        (∫ θ₁, f₁ yRest θ₁ * posteriorDensity ν₁ f₁ prior₁ yTrain θ₁ ∂ν₁) := rfl

/-- Berger--Pericchi factorization of the trained Bayes factor: when the full sample likelihood
factors as $f_k(y \mid \theta_k) = f_k(y(-\ell) \mid \theta_k) f_k(y(\ell) \mid \theta_k)$ and the
training sample marginals are nonzero,
$$B_{01}(y(-\ell) \mid y(\ell)) = B^N_{01}(y) \cdot B^N_{10}(y(\ell)).$$ -/
theorem trainedBayesFactor_eq_mul {ν₀ : Measure Θ₀} {ν₁ : Measure Θ₁}
    {f₀ : Data → Θ₀ → ℝ} {f₁ : Data → Θ₁ → ℝ} {prior₀ : Θ₀ → ℝ} {prior₁ : Θ₁ → ℝ}
    {yFull yRest yTrain : Data}
    (hf₀ : ∀ θ₀, f₀ yFull θ₀ = f₀ yRest θ₀ * f₀ yTrain θ₀)
    (hf₁ : ∀ θ₁, f₁ yFull θ₁ = f₁ yRest θ₁ * f₁ yTrain θ₁)
    (hm₀ : marginal ν₀ f₀ prior₀ yTrain ≠ 0) (hm₁ : marginal ν₁ f₁ prior₁ yTrain ≠ 0) :
    trainedBayesFactor ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yTrain =
      bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) yFull *
        bayesFactor (marginal ν₁ f₁ prior₁) (marginal ν₀ f₀ prior₀) yTrain := by
  have hnum : ∫ θ₀, f₀ yRest θ₀ * posteriorDensity ν₀ f₀ prior₀ yTrain θ₀ ∂ν₀ =
      marginal ν₀ f₀ prior₀ yFull / marginal ν₀ f₀ prior₀ yTrain := by
    have hcongr : ∀ θ₀, f₀ yRest θ₀ * posteriorDensity ν₀ f₀ prior₀ yTrain θ₀ =
        (f₀ yFull θ₀ * prior₀ θ₀) * (marginal ν₀ f₀ prior₀ yTrain)⁻¹ := fun θ₀ ↦ by
      rw [posteriorDensity_def, hf₀ θ₀]
      ring
    simp_rw [hcongr]
    rw [integral_mul_const, ← marginal_def, div_eq_mul_inv]
  have hden : ∫ θ₁, f₁ yRest θ₁ * posteriorDensity ν₁ f₁ prior₁ yTrain θ₁ ∂ν₁ =
      marginal ν₁ f₁ prior₁ yFull / marginal ν₁ f₁ prior₁ yTrain := by
    have hcongr : ∀ θ₁, f₁ yRest θ₁ * posteriorDensity ν₁ f₁ prior₁ yTrain θ₁ =
        (f₁ yFull θ₁ * prior₁ θ₁) * (marginal ν₁ f₁ prior₁ yTrain)⁻¹ := fun θ₁ ↦ by
      rw [posteriorDensity_def, hf₁ θ₁]
      ring
    simp_rw [hcongr]
    rw [integral_mul_const, ← marginal_def, div_eq_mul_inv]
  rw [trainedBayesFactor_def, hnum, hden, bayesFactor_def, bayesFactor_def]
  field_simp [hm₀, hm₁]

/-- The Expected Posterior (EP) prior $\pi^{EP}(\theta) = \frac{1}{|T|} \sum_{\ell \in T}
\pi^N(\theta \mid y(\ell))$ averaged over a finite collection `T` of minimal training samples. -/
def epPrior (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (T : Finset ι) (yTrain : ι → Data) (θ : Θ) : ℝ :=
  (#T : ℝ)⁻¹ * ∑ ℓ ∈ T, posteriorDensity ν f prior (yTrain ℓ) θ

lemma epPrior_def (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (T : Finset ι) (yTrain : ι → Data) (θ : Θ) :
    epPrior ν f prior T yTrain θ =
      (#T : ℝ)⁻¹ * ∑ ℓ ∈ T, posteriorDensity ν f prior (yTrain ℓ) θ := rfl

/-- The Expected Posterior prior integrates to `1` whenever `T` is nonempty and every training
sample in `T` is proper. -/
theorem integral_epPrior_eq_one {ν : Measure Θ} {f : Data → Θ → ℝ} {prior : Θ → ℝ}
    {T : Finset ι} {yTrain : ι → Data} (hT : T.Nonempty)
    (hproper : ∀ ℓ ∈ T, IsProperTrainingSample ν f prior (yTrain ℓ)) :
    ∫ θ, epPrior ν f prior T yTrain θ ∂ν = 1 := by
  classical
  simp_rw [epPrior_def]
  rw [integral_const_mul]
  have hint : ∀ S : Finset ι, (∀ ℓ ∈ S, IsProperTrainingSample ν f prior (yTrain ℓ)) →
      Integrable (fun θ ↦ ∑ ℓ ∈ S, posteriorDensity ν f prior (yTrain ℓ) θ) ν ∧
        ∫ θ, ∑ ℓ ∈ S, posteriorDensity ν f prior (yTrain ℓ) θ ∂ν = (#S : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, by simp⟩
      simp only [Finset.sum_empty]
      exact integrable_zero Θ ℝ ν
    | insert a s ha ih =>
      intro hs
      have ha_prop := hs a (Finset.mem_insert_self a s)
      have hs_prop : ∀ ℓ ∈ s, IsProperTrainingSample ν f prior (yTrain ℓ) := fun ℓ hℓ ↦
        hs ℓ (Finset.mem_insert_of_mem hℓ)
      have ha_int : Integrable (fun θ ↦ posteriorDensity ν f prior (yTrain a) θ) ν := by
        simpa only [posteriorDensity_def, div_eq_mul_inv] using
          ha_prop.1.mul_const (marginal ν f prior (yTrain a))⁻¹
      obtain ⟨hs_int, hs_eq⟩ := ih hs_prop
      simp_rw [Finset.sum_insert ha]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [integral_add ha_int hs_int, integral_posteriorDensity_eq_one ha_prop.2.ne',
        hs_eq, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
  rw [(hint T hproper).2, inv_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hT)

/-- The Expected Posterior Bayes factor $B^{EP}_{01}(y)$ computed using the EP priors for both
models. -/
def epBayesFactor (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (T : Finset ι) (yTrain : ι → Data) (y : Data) : ℝ :=
  bayesFactor (marginal ν₀ f₀ (epPrior ν₀ f₀ prior₀ T yTrain))
    (marginal ν₁ f₁ (epPrior ν₁ f₁ prior₁ T yTrain)) y

lemma epBayesFactor_def (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (T : Finset ι) (yTrain : ι → Data) (y : Data) :
    epBayesFactor ν₀ ν₁ f₀ f₁ prior₀ prior₁ T yTrain y =
      bayesFactor (marginal ν₀ f₀ (epPrior ν₀ f₀ prior₀ T yTrain))
        (marginal ν₁ f₁ (epPrior ν₁ f₁ prior₁ T yTrain)) y := rfl

end TrainedAndEP

/-! ### Chapter 3 (§3.1--§3.3): Universal Robust Bounds and AIBF Inequalities -/

section UniversalBounds

variable {Data ι : Type*}

/-- The Arithmetic Intrinsic Bayes Factor $B^{AI}_{10}(y) = B^N_{10}(y) \cdot \frac{1}{|T|}
\sum_{\ell \in T} B^N_{01}(y(\ell))$. -/
def aibf10 (m₀ m₁ : Data → ℝ) (T : Finset ι) (yTrain : ι → Data) (y : Data) : ℝ :=
  bayesFactor m₁ m₀ y * ((#T : ℝ)⁻¹ * ∑ ℓ ∈ T, bayesFactor m₀ m₁ (yTrain ℓ))

lemma aibf10_def (m₀ m₁ : Data → ℝ) (T : Finset ι) (yTrain : ι → Data) (y : Data) :
    aibf10 m₀ m₁ T yTrain y =
      bayesFactor m₁ m₀ y * ((#T : ℝ)⁻¹ * ∑ ℓ ∈ T, bayesFactor m₀ m₁ (yTrain ℓ)) := rfl

/-- The reciprocal Arithmetic Intrinsic Bayes Factor $B^{AI}_{01}(y) = (B^{AI}_{10}(y))^{-1}$. -/
def aibf01 (m₀ m₁ : Data → ℝ) (T : Finset ι) (yTrain : ι → Data) (y : Data) : ℝ :=
  (aibf10 m₀ m₁ T yTrain y)⁻¹

lemma aibf01_def (m₀ m₁ : Data → ℝ) (T : Finset ι) (yTrain : ι → Data) (y : Data) :
    aibf01 m₀ m₁ T yTrain y = (aibf10 m₀ m₁ T yTrain y)⁻¹ := rfl

/-- The empirical IBF upper bound $\overline{B}^{I^*}_{10}(y) = B^N_{10}(y) \cdot
\max_{\ell \in T} B^N_{01}(y(\ell))$. -/
def empIbfUpperBound (m₀ m₁ : Data → ℝ) (T : Finset ι) (hT : T.Nonempty)
    (yTrain : ι → Data) (y : Data) : ℝ :=
  bayesFactor m₁ m₀ y * T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ))

lemma empIbfUpperBound_def (m₀ m₁ : Data → ℝ) (T : Finset ι) (hT : T.Nonempty)
    (yTrain : ι → Data) (y : Data) :
    empIbfUpperBound m₀ m₁ T hT yTrain y =
      bayesFactor m₁ m₀ y * T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) := rfl

/-- The empirical IBF lower bound $\underline{B}^{I^*}_{01}(y) = B^N_{01}(y) \cdot
\min_{\ell \in T} B^N_{10}(y(\ell))$. -/
def empIbfLowerBound (m₀ m₁ : Data → ℝ) (T : Finset ι) (hT : T.Nonempty)
    (yTrain : ι → Data) (y : Data) : ℝ :=
  bayesFactor m₀ m₁ y * T.inf' hT (fun ℓ ↦ bayesFactor m₁ m₀ (yTrain ℓ))

lemma empIbfLowerBound_def (m₀ m₁ : Data → ℝ) (T : Finset ι) (hT : T.Nonempty)
    (yTrain : ι → Data) (y : Data) :
    empIbfLowerBound m₀ m₁ T hT yTrain y =
      bayesFactor m₀ m₁ y * T.inf' hT (fun ℓ ↦ bayesFactor m₁ m₀ (yTrain ℓ)) := rfl

/-- The theoretical IBF upper bound $\overline{B}^I_{10}(y) = B^N_{10}(y) \cdot
\sup_{d \in D} B^N_{01}(d)$ over the space `D` of all imaginary minimal training samples. -/
def ibfUpperBound (m₀ m₁ : Data → ℝ) (D : Set Data) (y : Data) : ℝ :=
  bayesFactor m₁ m₀ y * sSup (bayesFactor m₀ m₁ '' D)

lemma ibfUpperBound_def (m₀ m₁ : Data → ℝ) (D : Set Data) (y : Data) :
    ibfUpperBound m₀ m₁ D y = bayesFactor m₁ m₀ y * sSup (bayesFactor m₀ m₁ '' D) := rfl

/-- The theoretical IBF lower bound $\underline{B}^I_{01}(y) = B^N_{01}(y) \cdot
\inf_{d \in D} B^N_{10}(d)$ over the space `D` of all imaginary minimal training samples. -/
def ibfLowerBound (m₀ m₁ : Data → ℝ) (D : Set Data) (y : Data) : ℝ :=
  bayesFactor m₀ m₁ y * sInf (bayesFactor m₁ m₀ '' D)

lemma ibfLowerBound_def (m₀ m₁ : Data → ℝ) (D : Set Data) (y : Data) :
    ibfLowerBound m₀ m₁ D y = bayesFactor m₀ m₁ y * sInf (bayesFactor m₁ m₀ '' D) := rfl

/-- Reciprocal duality between finite maximum of $B^N_{01}$ and finite minimum of $B^N_{10}$:
$\min_{\ell \in T} B^N_{10}(y(\ell)) = (\max_{\ell \in T} B^N_{01}(y(\ell)))^{-1}$. -/
theorem inf'_bayesFactor_eq_inv_sup' {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data}
    (hpos : ∀ ℓ ∈ T, 0 < bayesFactor m₀ m₁ (yTrain ℓ)) :
    T.inf' hT (fun ℓ ↦ bayesFactor m₁ m₀ (yTrain ℓ)) =
      (T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)))⁻¹ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℓ₀, hℓ₀, hmax⟩ := Finset.exists_mem_eq_sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ))
    rw [hmax, ← bayesFactor_eq_inv]
    exact Finset.inf'_le (f := fun ℓ ↦ bayesFactor m₁ m₀ (yTrain ℓ)) hℓ₀
  · rw [Finset.le_inf'_iff]
    intro ℓ hℓ
    rw [bayesFactor_eq_inv]
    exact inv_anti₀ (hpos ℓ hℓ)
      (Finset.le_sup' (f := fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) hℓ)

/-- Reciprocal duality between the empirical IBF lower and upper bounds:
$\underline{B}^{I^*}_{01}(y) = (\overline{B}^{I^*}_{10}(y))^{-1}$. -/
theorem empIbfLowerBound_eq_inv_empIbfUpperBound {m₀ m₁ : Data → ℝ} {T : Finset ι}
    (hT : T.Nonempty) {yTrain : ι → Data} {y : Data}
    (hpos : ∀ ℓ ∈ T, 0 < bayesFactor m₀ m₁ (yTrain ℓ)) :
    empIbfLowerBound m₀ m₁ T hT yTrain y = (empIbfUpperBound m₀ m₁ T hT yTrain y)⁻¹ := by
  rw [empIbfLowerBound_def, empIbfUpperBound_def, inf'_bayesFactor_eq_inv_sup' hT hpos,
    bayesFactor_eq_inv m₀ m₁ y, mul_inv]

/-- Reciprocal duality over the theoretical training space `D`:
$\inf_{d \in D} B^N_{10}(d) = (\sup_{d \in D} B^N_{01}(d))^{-1}$. -/
theorem sInf_bayesFactor_eq_inv_sSup {m₀ m₁ : Data → ℝ} {D : Set Data}
    (hD : D.Nonempty) (hpos : ∀ d ∈ D, 0 < bayesFactor m₀ m₁ d)
    (hbdd : BddAbove (bayesFactor m₀ m₁ '' D)) :
    sInf (bayesFactor m₁ m₀ '' D) = (sSup (bayesFactor m₀ m₁ '' D))⁻¹ := by
  have hS_ne : (bayesFactor m₀ m₁ '' D).Nonempty := hD.image _
  have hS_pos : 0 < sSup (bayesFactor m₀ m₁ '' D) := by
    obtain ⟨d₀, hd₀⟩ := hD
    exact lt_of_lt_of_le (hpos d₀ hd₀) (le_csSup hbdd ⟨d₀, hd₀, rfl⟩)
  have hT_ne : (bayesFactor m₁ m₀ '' D).Nonempty := hD.image _
  have hT_bdd : BddBelow (bayesFactor m₁ m₀ '' D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    rw [bayesFactor_eq_inv]
    exact (inv_pos.mpr (hpos d hd)).le
  have hge : (sSup (bayesFactor m₀ m₁ '' D))⁻¹ ≤ sInf (bayesFactor m₁ m₀ '' D) := by
    refine le_csInf hT_ne ?_
    rintro _ ⟨d, hd, rfl⟩
    rw [bayesFactor_eq_inv]
    exact inv_anti₀ (hpos d hd) (le_csSup hbdd ⟨d, hd, rfl⟩)
  have hinf_pos : 0 < sInf (bayesFactor m₁ m₀ '' D) := lt_of_lt_of_le (inv_pos.mpr hS_pos) hge
  refine le_antisymm ?_ hge
  have hsup_le : sSup (bayesFactor m₀ m₁ '' D) ≤ (sInf (bayesFactor m₁ m₀ '' D))⁻¹ := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨d, hd, rfl⟩
    rw [bayesFactor_eq_inv m₀ m₁ d]
    exact inv_anti₀ hinf_pos (csInf_le hT_bdd ⟨d, hd, rfl⟩)
  simpa only [inv_inv] using inv_anti₀ hS_pos hsup_le

/-- Reciprocal representation of the theoretical IBF lower bound:
$\underline{B}^I_{01}(y) = B^N_{01}(y) / \sup_{d \in D} B^N_{01}(d) =
(\overline{B}^I_{10}(y))^{-1}$. -/
theorem ibfLowerBound_eq_div_sup {m₀ m₁ : Data → ℝ} {D : Set Data} {y : Data}
    (hD : D.Nonempty) (hpos : ∀ d ∈ D, 0 < bayesFactor m₀ m₁ d)
    (hbdd : BddAbove (bayesFactor m₀ m₁ '' D)) :
    ibfLowerBound m₀ m₁ D y = bayesFactor m₀ m₁ y / sSup (bayesFactor m₀ m₁ '' D) := by
  rw [ibfLowerBound_def, sInf_bayesFactor_eq_inv_sSup hD hpos hbdd, div_eq_mul_inv]

/-- Reciprocal relation $\underline{B}^I_{01}(y) = (\overline{B}^I_{10}(y))^{-1}$. -/
theorem ibfLowerBound_eq_inv_ibfUpperBound {m₀ m₁ : Data → ℝ} {D : Set Data} {y : Data}
    (hD : D.Nonempty) (hpos : ∀ d ∈ D, 0 < bayesFactor m₀ m₁ d)
    (hbdd : BddAbove (bayesFactor m₀ m₁ '' D)) :
    ibfLowerBound m₀ m₁ D y = (ibfUpperBound m₀ m₁ D y)⁻¹ := by
  rw [ibfLowerBound_eq_div_sup hD hpos hbdd, ibfUpperBound_def,
    bayesFactor_eq_inv m₀ m₁ y, mul_inv, div_eq_mul_inv]

/-- The Arithmetic IBF is bounded above by the empirical IBF upper bound:
$B^{AI}_{10}(y) \le \overline{B}^{I^*}_{10}(y)$. -/
theorem aibf10_le_empIbfUpperBound {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data} {y : Data} (hbf : 0 ≤ bayesFactor m₁ m₀ y) :
    aibf10 m₀ m₁ T yTrain y ≤ empIbfUpperBound m₀ m₁ T hT yTrain y := by
  rw [aibf10_def, empIbfUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hbf
  have hcard : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  have hsum : ∑ ℓ ∈ T, bayesFactor m₀ m₁ (yTrain ℓ) ≤
      (#T : ℝ) * T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) := by
    calc ∑ ℓ ∈ T, bayesFactor m₀ m₁ (yTrain ℓ)
        ≤ ∑ _ℓ ∈ T, T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            Finset.le_sup' (f := fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) hℓ
      _ = (#T : ℝ) * T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (#T : ℝ)⁻¹ * ∑ ℓ ∈ T, bayesFactor m₀ m₁ (yTrain ℓ)
      ≤ (#T : ℝ)⁻¹ * ((#T : ℝ) * T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    _ = T.sup' hT (fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) := inv_mul_cancel_left₀ hcard.ne' _

/-- The empirical IBF upper bound is tighter than the theoretical IBF upper bound:
$\overline{B}^{I^*}_{10}(y) \le \overline{B}^I_{10}(y)$. -/
theorem empIbfUpperBound_le_ibfUpperBound {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data} {D : Set Data} {y : Data}
    (hsub : ∀ ℓ ∈ T, yTrain ℓ ∈ D) (hbdd : BddAbove (bayesFactor m₀ m₁ '' D))
    (hbf : 0 ≤ bayesFactor m₁ m₀ y) :
    empIbfUpperBound m₀ m₁ T hT yTrain y ≤ ibfUpperBound m₀ m₁ D y := by
  rw [empIbfUpperBound_def, ibfUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hbf
  rw [Finset.sup'_le_iff]
  intro ℓ hℓ
  exact le_csSup hbdd ⟨yTrain ℓ, hsub ℓ hℓ, rfl⟩

/-- The Arithmetic IBF is bounded above by the theoretical IBF upper bound:
$B^{AI}_{10}(y) \le \overline{B}^I_{10}(y)$. -/
theorem aibf10_le_ibfUpperBound {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data} {D : Set Data} {y : Data}
    (hsub : ∀ ℓ ∈ T, yTrain ℓ ∈ D) (hbdd : BddAbove (bayesFactor m₀ m₁ '' D))
    (hbf : 0 ≤ bayesFactor m₁ m₀ y) :
    aibf10 m₀ m₁ T yTrain y ≤ ibfUpperBound m₀ m₁ D y :=
  le_trans (aibf10_le_empIbfUpperBound hT hbf)
    (empIbfUpperBound_le_ibfUpperBound hT hsub hbdd hbf)

/-- The empirical IBF lower bound is at most the reciprocal Arithmetic IBF:
$\underline{B}^{I^*}_{01}(y) \le B^{AI}_{01}(y)$. -/
theorem empIbfLowerBound_le_aibf01 {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data} {y : Data}
    (hbf : 0 < bayesFactor m₁ m₀ y) (hpos : ∀ ℓ ∈ T, 0 < bayesFactor m₀ m₁ (yTrain ℓ)) :
    empIbfLowerBound m₀ m₁ T hT yTrain y ≤ aibf01 m₀ m₁ T yTrain y := by
  rw [empIbfLowerBound_eq_inv_empIbfUpperBound hT hpos, aibf01_def]
  have haibf_pos : 0 < aibf10 m₀ m₁ T yTrain y := by
    rw [aibf10_def]
    have hcard : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
    exact mul_pos hbf (mul_pos (inv_pos.mpr hcard) (Finset.sum_pos hpos hT))
  exact inv_anti₀ haibf_pos (aibf10_le_empIbfUpperBound hT hbf.le)

/-- The theoretical IBF lower bound lies below the empirical IBF lower bound:
$\underline{B}^I_{01}(y) \le \underline{B}^{I^*}_{01}(y)$. -/
theorem ibfLowerBound_le_empIbfLowerBound {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data} {D : Set Data} {y : Data}
    (hsub : ∀ ℓ ∈ T, yTrain ℓ ∈ D) (hpos : ∀ d ∈ D, 0 < bayesFactor m₀ m₁ d)
    (hbdd : BddAbove (bayesFactor m₀ m₁ '' D)) (hbf : 0 < bayesFactor m₁ m₀ y) :
    ibfLowerBound m₀ m₁ D y ≤ empIbfLowerBound m₀ m₁ T hT yTrain y := by
  have hD : D.Nonempty := by
    obtain ⟨ℓ₀, hℓ₀⟩ := hT
    exact ⟨yTrain ℓ₀, hsub ℓ₀ hℓ₀⟩
  have hposT : ∀ ℓ ∈ T, 0 < bayesFactor m₀ m₁ (yTrain ℓ) := fun ℓ hℓ ↦ hpos _ (hsub ℓ hℓ)
  rw [ibfLowerBound_eq_inv_ibfUpperBound hD hpos hbdd,
    empIbfLowerBound_eq_inv_empIbfUpperBound hT hposT]
  have hemp_pos : 0 < empIbfUpperBound m₀ m₁ T hT yTrain y := by
    rw [empIbfUpperBound_def]
    obtain ⟨ℓ₀, hℓ₀⟩ := hT
    exact mul_pos hbf
      (lt_of_lt_of_le (hposT ℓ₀ hℓ₀)
        (Finset.le_sup' (f := fun ℓ ↦ bayesFactor m₀ m₁ (yTrain ℓ)) hℓ₀))
  exact inv_anti₀ hemp_pos (empIbfUpperBound_le_ibfUpperBound hT hsub hbdd hbf.le)

/-- The theoretical IBF lower bound is at most the reciprocal Arithmetic IBF:
$\underline{B}^I_{01}(y) \le B^{AI}_{01}(y)$. -/
theorem ibfLowerBound_le_aibf01 {m₀ m₁ : Data → ℝ} {T : Finset ι} (hT : T.Nonempty)
    {yTrain : ι → Data} {D : Set Data} {y : Data}
    (hsub : ∀ ℓ ∈ T, yTrain ℓ ∈ D) (hpos : ∀ d ∈ D, 0 < bayesFactor m₀ m₁ d)
    (hbdd : BddAbove (bayesFactor m₀ m₁ '' D)) (hbf : 0 < bayesFactor m₁ m₀ y) :
    ibfLowerBound m₀ m₁ D y ≤ aibf01 m₀ m₁ T yTrain y :=
  le_trans (ibfLowerBound_le_empIbfLowerBound hT hsub hpos hbdd hbf)
    (empIbfLowerBound_le_aibf01 hT hbf (fun ℓ hℓ ↦ hpos _ (hsub ℓ hℓ)))

/-- The geometric mean of nonnegative values over a nonempty finite set is bounded above by their
maximum, extending the universal IBF bound to geometric IBFs. -/
theorem geomMean_le_sup' {T : Finset ι} (hT : T.Nonempty) {x : ι → ℝ}
    (hx : ∀ ℓ ∈ T, 0 ≤ x ℓ) :
    (∏ ℓ ∈ T, x ℓ) ^ ((#T : ℝ)⁻¹) ≤ T.sup' hT x := by
  have hcard : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  have hM : 0 ≤ T.sup' hT x := by
    obtain ⟨ℓ₀, hℓ₀⟩ := hT
    exact le_trans (hx ℓ₀ hℓ₀) (Finset.le_sup' x hℓ₀)
  have hprod : ∏ ℓ ∈ T, x ℓ ≤ (T.sup' hT x) ^ #T := by
    classical
    have haux : ∀ S : Finset ι, (∀ ℓ ∈ S, 0 ≤ x ℓ) → (∀ ℓ ∈ S, x ℓ ≤ T.sup' hT x) →
        ∏ ℓ ∈ S, x ℓ ≤ (T.sup' hT x) ^ #S := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hs0 hsle
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hsle a (Finset.mem_insert_self a s))
          (ih (fun ℓ hℓ ↦ hs0 ℓ (Finset.mem_insert_of_mem hℓ))
            (fun ℓ hℓ ↦ hsle ℓ (Finset.mem_insert_of_mem hℓ)))
          (Finset.prod_nonneg fun ℓ hℓ ↦ hs0 ℓ (Finset.mem_insert_of_mem hℓ)) hM
    exact haux T hx (fun ℓ hℓ ↦ Finset.le_sup' x hℓ)
  calc (∏ ℓ ∈ T, x ℓ) ^ ((#T : ℝ)⁻¹)
      ≤ ((T.sup' hT x) ^ #T) ^ ((#T : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Finset.prod_nonneg hx) hprod (inv_nonneg.mpr hcard.le)
    _ = ((T.sup' hT x) ^ (#T : ℝ)) ^ ((#T : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ = (T.sup' hT x) ^ ((#T : ℝ) * (#T : ℝ)⁻¹) := (Real.rpow_mul hM _ _).symm
    _ = T.sup' hT x := by rw [mul_inv_cancel₀ hcard.ne', Real.rpow_one]

/-- The harmonic mean of positive values over a nonempty finite set is bounded above by their
maximum, extending the universal IBF bound to harmonic IBFs. -/
theorem harmMean_le_sup' {T : Finset ι} (hT : T.Nonempty) {x : ι → ℝ}
    (hx : ∀ ℓ ∈ T, 0 < x ℓ) :
    (#T : ℝ) / ∑ ℓ ∈ T, (x ℓ)⁻¹ ≤ T.sup' hT x := by
  have hcard : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  have hM : 0 < T.sup' hT x := by
    obtain ⟨ℓ₀, hℓ₀⟩ := hT
    exact lt_of_lt_of_le (hx ℓ₀ hℓ₀) (Finset.le_sup' x hℓ₀)
  have hsum : (#T : ℝ) * (T.sup' hT x)⁻¹ ≤ ∑ ℓ ∈ T, (x ℓ)⁻¹ := by
    calc (#T : ℝ) * (T.sup' hT x)⁻¹
        = ∑ _ℓ ∈ T, (T.sup' hT x)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ T, (x ℓ)⁻¹ :=
          Finset.sum_le_sum fun ℓ hℓ ↦ inv_anti₀ (hx ℓ hℓ) (Finset.le_sup' x hℓ)
  have hsum_pos : 0 < ∑ ℓ ∈ T, (x ℓ)⁻¹ := Finset.sum_pos (fun ℓ hℓ ↦ inv_pos.mpr (hx ℓ hℓ)) hT
  rw [div_le_iff₀ hsum_pos]
  calc (#T : ℝ)
      = (#T : ℝ) * (T.sup' hT x)⁻¹ * T.sup' hT x := by
        rw [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one]
    _ ≤ (∑ ℓ ∈ T, (x ℓ)⁻¹) * T.sup' hT x := mul_le_mul_of_nonneg_right hsum hM.le
    _ = T.sup' hT x * ∑ ℓ ∈ T, (x ℓ)⁻¹ := mul_comm _ _

end UniversalBounds

/-! ### Section 3.3.1: Valid p-Values and the Sellke--Bayarri--Berger Lower Bound -/

section SellkeBound

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- A statistic `p : Ω → ℝ` taking values in `[0, 1]` is a valid p-value for the null set `Θ₀`
when it is super-uniform under every null parameter $\theta \in \Theta_0$:
$P_\theta(p(Y) \le \alpha) \le \alpha$ for all $\alpha \in [0, 1]$. -/
def IsValidPValue (P : Θ → Measure Ω) (Θ₀ : Set Θ) (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) ∧
    ∀ θ ∈ Θ₀, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {ω | p ω ≤ α} ≤ α

lemma isValidPValue_iff (P : Θ → Measure Ω) (Θ₀ : Set Θ) (p : Ω → ℝ) :
    IsValidPValue P Θ₀ p ↔
      (∀ ω, 0 ≤ p ω ∧ p ω ≤ 1) ∧
        ∀ θ ∈ Θ₀, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {ω | p ω ≤ α} ≤ α :=
  Iff.rfl

/-- The Sellke--Bayarri--Berger (2001) p-value-based robust lower bound:
$-e p \log(p)$ for $p < e^{-1}$ and $1$ for $p \ge e^{-1}$. -/
def sellkeLowerBound (p : ℝ) : ℝ :=
  if p < Real.exp (-1) then -Real.exp 1 * p * Real.log p else 1

lemma sellkeLowerBound_def (p : ℝ) :
    sellkeLowerBound p =
      if p < Real.exp (-1) then -Real.exp 1 * p * Real.log p else 1 := rfl

lemma sellkeLowerBound_of_lt {p : ℝ} (hp : p < Real.exp (-1)) :
    sellkeLowerBound p = -Real.exp 1 * p * Real.log p := by
  simp [sellkeLowerBound_def, hp]

lemma sellkeLowerBound_of_ge {p : ℝ} (hp : Real.exp (-1) ≤ p) :
    sellkeLowerBound p = 1 := by
  simp [sellkeLowerBound_def, not_lt.mpr hp]

@[simp]
lemma sellkeLowerBound_zero : sellkeLowerBound 0 = 0 := by
  rw [sellkeLowerBound_of_lt (Real.exp_pos (-1))]
  simp

@[simp]
lemma sellkeLowerBound_exp_neg_one : sellkeLowerBound (Real.exp (-1)) = 1 :=
  sellkeLowerBound_of_ge le_rfl

/-- The Sellke--Bayarri--Berger lower bound is nonnegative on `[0, ∞)`. -/
theorem sellkeLowerBound_nonneg {p : ℝ} (hp0 : 0 ≤ p) : 0 ≤ sellkeLowerBound p := by
  by_cases h : p < Real.exp (-1)
  · rw [sellkeLowerBound_of_lt h]
    rcases hp0.eq_or_lt with rfl | hpos
    · simp
    · have hlog : Real.log p ≤ -1 := by
        have hlt : Real.log p < Real.log (Real.exp (-1)) := Real.log_lt_log hpos h
        rw [Real.log_exp] at hlt
        exact hlt.le
      have hneg : 0 ≤ -Real.log p := by linarith
      have : -Real.exp 1 * p * Real.log p = Real.exp 1 * p * (-Real.log p) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le hp0) hneg
  · rw [sellkeLowerBound_of_ge (not_lt.mp h)]
    exact zero_le_one

/-- The Sellke--Bayarri--Berger lower bound is uniformly bounded above by `1` for all `p ≥ 0`. -/
theorem sellkeLowerBound_le_one {p : ℝ} (hp0 : 0 ≤ p) : sellkeLowerBound p ≤ 1 := by
  by_cases h : p < Real.exp (-1)
  · rw [sellkeLowerBound_of_lt h]
    rcases hp0.eq_or_lt with rfl | hpos
    · simp
    · have hlog_eq : Real.log (Real.exp 1 * p) = 1 + Real.log p := by
        rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]
      have hep : 0 < Real.exp 1 * p := mul_pos (Real.exp_pos 1) hpos
      have hinv : Real.log (Real.exp 1 * p)⁻¹ ≤ (Real.exp 1 * p)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hep)
      rw [Real.log_inv, hlog_eq] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hep.le
      have hlhs : Real.exp 1 * p * -(1 + Real.log p) =
          -(Real.exp 1 * p) - Real.exp 1 * p * Real.log p := by ring
      have hrhs : Real.exp 1 * p * ((Real.exp 1 * p)⁻¹ - 1) = 1 - Real.exp 1 * p := by
        rw [mul_sub, mul_inv_cancel₀ hep.ne', mul_one]
      linarith
  · rw [sellkeLowerBound_of_ge (not_lt.mp h)]

/-- On `[0, e⁻¹]`, the Sellke--Bayarri--Berger lower bound is strictly increasing from `0` to
`1`. -/
theorem sellkeLowerBound_strictMonoOn :
    StrictMonoOn sellkeLowerBound (Icc 0 (Real.exp (-1))) := by
  let f : ℝ → ℝ := fun p ↦ Real.exp 1 * Real.negMulLog p
  have hfeq : ∀ p ∈ Icc (0 : ℝ) (Real.exp (-1)), sellkeLowerBound p = f p := by
    intro p hp
    rcases hp.2.eq_or_lt with rfl | hlt
    · rw [sellkeLowerBound_exp_neg_one]
      simp only [f, Real.negMulLog, Real.log_exp]
      rw [mul_neg_one, neg_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [sellkeLowerBound_of_lt hlt]
      simp only [f, Real.negMulLog]
      ring
  have hcont : ContinuousOn f (Icc 0 (Real.exp (-1))) :=
    (continuous_const.mul Real.continuous_negMulLog).continuousOn
  have hmono_f : StrictMonoOn f (Icc 0 (Real.exp (-1))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_
    intro x hx
    rw [interior_Icc] at hx
    have hderiv : HasDerivAt f (-Real.exp 1 * (Real.log x + 1)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')
      have h2 : HasDerivAt (fun t : ℝ ↦ -(t * Real.log t)) (-(1 * Real.log x + x * x⁻¹)) x :=
        h1.neg
      have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp 1 * -(t * Real.log t))
          (Real.exp 1 * -(1 * Real.log x + x * x⁻¹)) x := h2.const_mul (Real.exp 1)
      have heqf : f = fun t : ℝ ↦ Real.exp 1 * -(t * Real.log t) := by
        ext t; simp [f, Real.negMulLog]
      rw [heqf]
      convert h3 using 1
      rw [one_mul, mul_inv_cancel₀ hx.1.ne']
      ring
    rw [hderiv.deriv]
    have hlog : Real.log x < -1 := by
      have := Real.log_lt_log hx.1 hx.2
      rwa [Real.log_exp] at this
    have : -Real.exp 1 * (Real.log x + 1) = Real.exp 1 * (-(Real.log x + 1)) := by ring
    rw [this]
    exact mul_pos (Real.exp_pos 1) (by linarith)
  intro a ha b hb hab
  rw [hfeq a ha, hfeq b hb]
  exact hmono_f ha hb hab

end SellkeBound

end Papers.arxiv_2402_06112
