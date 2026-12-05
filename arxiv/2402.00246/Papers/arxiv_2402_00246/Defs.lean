module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert C. Soewongsono, Michael J. Landis,
   "A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and
   Extinction Dynamics", arXiv:2402.00246 (v1), https://arxiv.org/abs/2402.00246. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Shared Definitions for Diffusion-Based ClaSSE and GeoSSE Models

Core carriers and infinitesimal parameter definitions for the diffusion approximation of
cladogenetic state-dependent speciation and extinction (ClaSSE) and geographic-state speciation
and extinction (GeoSSE) models (`arXiv:2402.00246v1`, Sections 2.2–2.7).

## Main declarations

* `Papers.arxiv_2402_00246.transformedDrift`,
  `Papers.arxiv_2402_00246.transformedVariance`: one-dimensional Itô-transformed infinitesimal
  mean and variance parameters.
* `Papers.arxiv_2402_00246.multivariateTransformedMean`,
  `Papers.arxiv_2402_00246.multivariateTransformedVariance`: multivariate transformed
  infinitesimal mean and variance for independent coordinates.
* `Papers.arxiv_2402_00246.jumpStepMeasure`: conditional single-step discrete birth-death
  transition measure over time increment $\Delta t$.
* `Papers.arxiv_2402_00246.speciesTotalCount`, `Papers.arxiv_2402_00246.stateFrequency`:
  total clade size $N = \sum_{j \in S} N_j$ and state frequency $\Pi_i = N_i / N$.
* `Papers.arxiv_2402_00246.BiSSERates`: rate parameter bundle for the binary-state BiSSE model.
* `Papers.arxiv_2402_00246.RangeState`, `Papers.arxiv_2402_00246.GeoSSERates`: geographic
  range state space of nonempty subsets of regions and GeoSSE rate parameter structure.
* `Papers.arxiv_2402_00246.geosseGainRate`, `Papers.arxiv_2402_00246.geosseLossRate`,
  `Papers.arxiv_2402_00246.geosseCountMean`, `Papers.arxiv_2402_00246.geosseCountVariance`,
  `Papers.arxiv_2402_00246.reducedFreqDrift`, `Papers.arxiv_2402_00246.totalFlux`:
  GeoSSE gain/loss rates, infinitesimal moments, large-$N$ reduced drift, and total state flux.
* `Papers.arxiv_2402_00246.TwoRegion`, `Papers.arxiv_2402_00246.ThreeRegion`: canonical
  two-region $\{A, B\}$ and three-region $\{A, B, C\}$ geographic state types.

## Source correspondence

* `main.tex`, Section 2.2 (lines 126–166):
  `transformedDrift`, `transformedVariance`, `multivariateTransformedMean`,
  `multivariateTransformedVariance`.
* `main.tex`, Section 2.3 (lines 179–284):
  `jumpStepMeasure`, `speciesTotalCount`, `stateFrequency`, `BiSSERates`.
* `main.tex`, Section 2.4 (lines 340–423) and Section 2.6 (lines 668–762):
  `RangeState`, `GeoSSERates`, `withinSpecGainRate`, `dispersalGainRate`, `betweenSpecGainRate`,
  `extinctionGainRate`, `withinSpecLossRate`, `dispersalLossRate`, `betweenSpecLossRate`,
  `extinctionLossRate`, `geosseGainRate`, `geosseLossRate`, `geosseCountMean`,
  `geosseCountVariance`, `reducedFreqDrift`, `totalFlux`.

## Implementation notes

In Section 2.4, Eqs. (12)–(13) (lines 385–408) and Section 2.6 (lines 688–707) of
`arXiv:2402.00246v1`, the display summation for $E_i^+$ omits $i \subseteq j$ and the inner
summation for $D_i^-$ writes $\ell \in R \setminus \{k\}$ rather than $\ell \in R \setminus i$.
Both the adjusted definitions (`extinctionGainRate`, `dispersalLossRate`) matching the paper's
explicit 2-region formulas and the literal displays (`literalExtinctionGainRate`,
`literalDispersalLossRate`) are defined here for comparison.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_00246

section StochasticTransformDefs

/-- Pushed-forward one-dimensional infinitesimal drift parameter
$\mu_Y(y) = \mu(z) g'(z) + \frac{1}{2} \sigma^2(z) g''(z)$ with $z = g^{-1}(y)$ for a monotone
transformation $Y = g(Z)$. -/
noncomputable def transformedDrift (μ σSq g : ℝ → ℝ) (y : ℝ) : ℝ :=
  let z := Function.invFun g y
  μ z * deriv g z + (1 / 2 : ℝ) * σSq z * deriv (deriv g) z

lemma transformedDrift_def (μ σSq g : ℝ → ℝ) :
    transformedDrift μ σSq g = fun y ↦
      μ (Function.invFun g y) * deriv g (Function.invFun g y) +
        (1 / 2 : ℝ) * σSq (Function.invFun g y) * deriv (deriv g) (Function.invFun g y) := by
  rfl

@[simp]
lemma transformedDrift_apply (μ σSq g : ℝ → ℝ) (y : ℝ) :
    transformedDrift μ σSq g y =
      μ (Function.invFun g y) * deriv g (Function.invFun g y) +
        (1 / 2 : ℝ) * σSq (Function.invFun g y) * deriv (deriv g) (Function.invFun g y) := by
  rfl

/-- Pushed-forward one-dimensional infinitesimal variance parameter
$\sigma_Y^2(y) = \sigma^2(z) (g'(z))^2$ with $z = g^{-1}(y)$ for a monotone transformation
$Y = g(Z)$. -/
noncomputable def transformedVariance (σSq g : ℝ → ℝ) (y : ℝ) : ℝ :=
  let z := Function.invFun g y
  σSq z * (deriv g z) ^ 2

lemma transformedVariance_def (σSq g : ℝ → ℝ) :
    transformedVariance σSq g =
      fun y ↦ σSq (Function.invFun g y) * (deriv g (Function.invFun g y)) ^ 2 := by
  rfl

@[simp]
lemma transformedVariance_apply (σSq g : ℝ → ℝ) (y : ℝ) :
    transformedVariance σSq g y =
      σSq (Function.invFun g y) * (deriv g (Function.invFun g y)) ^ 2 := by
  rfl

/-- Multivariate transformed infinitesimal mean
$\mu_X(n) = \sum_{i \in S} \frac{\partial X}{\partial n_i}(n) \mu_i(n) +
\frac{1}{2} \sum_{i \in S} \frac{\partial^2 X}{\partial n_i^2}(n) \sigma_i^2(n)$
for an observable $X : (S \to \mathbb{R}) \to \mathbb{R}$ of independent processes. -/
noncomputable def multivariateTransformedMean {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) (n : S → ℝ) : ℝ :=
  ∑ i : S, coordPartial i X n * μ n i +
    (1 / 2 : ℝ) * ∑ i : S, coordPartial i (coordPartial i X) n * σSq n i

lemma multivariateTransformedMean_def {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) :
    multivariateTransformedMean μ σSq X = fun n ↦
      ∑ i : S, coordPartial i X n * μ n i +
        (1 / 2 : ℝ) * ∑ i : S, coordPartial i (coordPartial i X) n * σSq n i := by
  rfl

@[simp]
lemma multivariateTransformedMean_apply {S : Type*} [Fintype S] [DecidableEq S]
    (μ σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) (n : S → ℝ) :
    multivariateTransformedMean μ σSq X n =
      ∑ i : S, coordPartial i X n * μ n i +
        (1 / 2 : ℝ) * ∑ i : S, coordPartial i (coordPartial i X) n * σSq n i := by
  rfl

/-- Multivariate transformed infinitesimal variance
$\sigma_X^2(n) = \sum_{i \in S} \left(\frac{\partial X}{\partial n_i}(n)\right)^2 \sigma_i^2(n)$
for an observable $X : (S \to \mathbb{R}) \to \mathbb{R}$ of independent processes. -/
noncomputable def multivariateTransformedVariance {S : Type*} [Fintype S] [DecidableEq S]
    (σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) (n : S → ℝ) : ℝ :=
  ∑ i : S, (coordPartial i X n) ^ 2 * σSq n i

lemma multivariateTransformedVariance_def {S : Type*} [Fintype S] [DecidableEq S]
    (σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) :
    multivariateTransformedVariance σSq X =
      fun n ↦ ∑ i : S, (coordPartial i X n) ^ 2 * σSq n i := by
  rfl

@[simp]
lemma multivariateTransformedVariance_apply {S : Type*} [Fintype S] [DecidableEq S]
    (σSq : (S → ℝ) → S → ℝ) (X : (S → ℝ) → ℝ) (n : S → ℝ) :
    multivariateTransformedVariance σSq X n =
      ∑ i : S, (coordPartial i X n) ^ 2 * σSq n i := by
  rfl

end StochasticTransformDefs

section ClaSSEDefs

/-- Conditional single-step discrete birth-death transition measure for $N_i(t + \Delta t)$ given
$N_i(t) = n$, assigning weight $\mathbb{P}_i^+ \Delta t$ to $n + 1$, weight
$\mathbb{P}_i^- \Delta t$ to $n - 1$, and weight $1 - (\mathbb{P}_i^+ + \mathbb{P}_i^-) \Delta t$
to $n$. -/
noncomputable def jumpStepMeasure (n pPlus pMinus dt : ℝ) : Measure ℝ :=
  ENNReal.ofReal (pPlus * dt) • Measure.dirac (n + 1) +
    ENNReal.ofReal (pMinus * dt) • Measure.dirac (n - 1) +
    ENNReal.ofReal (1 - (pPlus + pMinus) * dt) • Measure.dirac n

lemma jumpStepMeasure_def (n pPlus pMinus dt : ℝ) :
    jumpStepMeasure n pPlus pMinus dt =
      ENNReal.ofReal (pPlus * dt) • Measure.dirac (n + 1) +
        ENNReal.ofReal (pMinus * dt) • Measure.dirac (n - 1) +
        ENNReal.ofReal (1 - (pPlus + pMinus) * dt) • Measure.dirac n := by
  rfl

/-- ClaSSE decomposition of total gain and loss event probabilities over $\Delta t$ into
speciation/cladogenetic ($S_i^\pm$), extinction ($E_i^\pm$), and anagenetic ($Q_i^\pm$)
components. -/
@[ext]
structure ClaSSEStepProbs where
  /-- Speciation and cladogenetic gain probability $S_i^+$. -/
  specGain : ℝ
  /-- Extinction-induced gain probability $E_i^+$. -/
  extGain : ℝ
  /-- Anagenetic gain probability $Q_i^+$. -/
  anaGain : ℝ
  /-- Speciation and cladogenetic loss probability $S_i^-$. -/
  specLoss : ℝ
  /-- Extinction-induced loss probability $E_i^-$. -/
  extLoss : ℝ
  /-- Anagenetic loss probability $Q_i^-$. -/
  anaLoss : ℝ

/-- Total ClaSSE gain probability $\mathbb{P}_i^+ \Delta t = S_i^+ + E_i^+ + Q_i^+$. -/
def ClaSSEStepProbs.totalGainProb (c : ClaSSEStepProbs) : ℝ :=
  c.specGain + c.extGain + c.anaGain

@[simp]
lemma ClaSSEStepProbs.totalGainProb_apply (c : ClaSSEStepProbs) :
    c.totalGainProb = c.specGain + c.extGain + c.anaGain := by
  rfl

/-- Total ClaSSE loss probability $\mathbb{P}_i^- \Delta t = S_i^- + E_i^- + Q_i^-$. -/
def ClaSSEStepProbs.totalLossProb (c : ClaSSEStepProbs) : ℝ :=
  c.specLoss + c.extLoss + c.anaLoss

@[simp]
lemma ClaSSEStepProbs.totalLossProb_apply (c : ClaSSEStepProbs) :
    c.totalLossProb = c.specLoss + c.extLoss + c.anaLoss := by
  rfl

/-- Total species count $N = \sum_{j \in S} n_j$ across a finite state space $S$. -/
def speciesTotalCount {S : Type*} [Fintype S] (n : S → ℝ) : ℝ :=
  ∑ j : S, n j

lemma speciesTotalCount_def {S : Type*} [Fintype S] :
    speciesTotalCount (S := S) = fun n ↦ ∑ j : S, n j := by
  rfl

@[simp]
lemma speciesTotalCount_apply {S : Type*} [Fintype S] (n : S → ℝ) :
    speciesTotalCount n = ∑ j : S, n j := by
  rfl

/-- Relative frequency $\Pi_i(n) = n_i / \sum_{j \in S} n_j$ of species in state $i \in S$. -/
noncomputable def stateFrequency {S : Type*} [Fintype S] (n : S → ℝ) (i : S) : ℝ :=
  n i / speciesTotalCount n

lemma stateFrequency_def {S : Type*} [Fintype S] :
    stateFrequency (S := S) = fun n i ↦ n i / speciesTotalCount n := by
  rfl

@[simp]
lemma stateFrequency_apply {S : Type*} [Fintype S] (n : S → ℝ) (i : S) :
    stateFrequency n i = n i / speciesTotalCount n := by
  rfl

/-- Rate parameters $(\lambda_1, \lambda_2, \mu_1, \mu_2, q_{12}, q_{21})$ for the binary-state
speciation and extinction (BiSSE) model on $S = \{1, 2\}$. -/
@[ext]
structure BiSSERates where
  /-- Speciation rate $\lambda_1$ in state $1$. -/
  lam1 : ℝ
  /-- Speciation rate $\lambda_2$ in state $2$. -/
  lam2 : ℝ
  /-- Extinction rate $\mu_1$ in state $1$. -/
  mu1 : ℝ
  /-- Extinction rate $\mu_2$ in state $2$. -/
  mu2 : ℝ
  /-- Anagenetic transition rate $q_{12}$ from state $1$ to state $2$. -/
  q12 : ℝ
  /-- Anagenetic transition rate $q_{21}$ from state $2$ to state $1$. -/
  q21 : ℝ

end ClaSSEDefs

section GeoSSEDefs

/-- Geographic species range state space $S = \{i \subseteq R \mid i \neq \emptyset\}$ of nonempty
finite subsets of a region type $R$. -/
abbrev RangeState (R : Type*) : Type _ := {s : Finset R // s.Nonempty}

/-- Rate parameters $(w_\ell, d_{k\ell}, b^i_j, e_\ell)$ for an $n$-region GeoSSE model over a
region type $R$. -/
@[ext]
structure GeoSSERates (R : Type*) where
  /-- Per-lineage within-region speciation rate $w_\ell$ in region $\ell$. -/
  w : R → ℝ
  /-- Per-lineage dispersal rate $d_{k\ell}$ from region $k$ to region $\ell$. -/
  d : R → R → ℝ
  /-- Per-lineage between-region speciation rate $b^i_j$ splitting $i \cup j$ into $i$ and $j$. -/
  b : Finset R → Finset R → ℝ
  /-- Per-lineage local extinction rate $e_\ell$ in region $\ell$. -/
  e : R → ℝ

/-- Symmetry condition $b^i_j = b^j_i$ on between-region speciation rates. -/
def GeoSSERates.IsSymmetric {R : Type*} (rates : GeoSSERates R) : Prop :=
  ∀ s t : Finset R, rates.b s t = rates.b t s

@[simp]
lemma GeoSSERates.isSymmetric_iff {R : Type*} (rates : GeoSSERates R) :
    rates.IsSymmetric ↔ ∀ s t : Finset R, rates.b s t = rates.b t s := by
  rfl

/-- Standing strict positivity condition on active GeoSSE rate parameters: $w_r > 0$, $e_r > 0$,
$d_{k\ell} > 0$ for distinct regions $k \neq \ell$, and $b^s_t > 0$ for disjoint nonempty daughter
ranges $s, t \subseteq R$. -/
def GeoSSERates.IsPositive {R : Type*} (rates : GeoSSERates R) : Prop :=
  (∀ r : R, 0 < rates.w r) ∧
    (∀ r : R, 0 < rates.e r) ∧
    (∀ k l : R, k ≠ l → 0 < rates.d k l) ∧
    (∀ s t : Finset R, s.Nonempty → t.Nonempty → Disjoint s t → 0 < rates.b s t)

@[simp]
lemma GeoSSERates.isPositive_iff {R : Type*} (rates : GeoSSERates R) :
    rates.IsPositive ↔
      (∀ r : R, 0 < rates.w r) ∧
        (∀ r : R, 0 < rates.e r) ∧
        (∀ k l : R, k ≠ l → 0 < rates.d k l) ∧
        (∀ s t : Finset R, s.Nonempty → t.Nonempty → Disjoint s t → 0 < rates.b s t) := by
  rfl

/-- Within-region speciation loss rate $W_i^- / \Delta t = 0$. -/
def withinSpecLossRate {R : Type*} (_rates : GeoSSERates R) (_N : RangeState R → ℝ)
    (_i : RangeState R) : ℝ := 0

@[simp]
lemma withinSpecLossRate_apply {R : Type*} (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : withinSpecLossRate rates N i = 0 := by
  rfl

/-- Local-extinction loss rate $E_i^- / \Delta t = \sum_{\ell \in i} N_i e_\ell$. -/
def extinctionLossRate {R : Type*} (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  ∑ l ∈ i.1, N i * rates.e l

@[simp]
lemma extinctionLossRate_apply {R : Type*} (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : extinctionLossRate rates N i = ∑ l ∈ i.1, N i * rates.e l := by
  rfl

/-- Dispersal gain rate $D_i^+ / \Delta t =
\sum_{k \in i} \sum_{\ell \in i, \ell \neq k} N_{i \setminus \{\ell\}} d_{k\ell}$. -/
def dispersalGainRate {R : Type*} [DecidableEq R] (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  ∑ k ∈ i.1.attach, ∑ l ∈ (i.1.erase k.1).attach,
    N ⟨i.1.erase l.1, ⟨k.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp l.2).1.symm, k.2⟩⟩⟩ *
      rates.d k.1 l.1

@[simp]
lemma dispersalGainRate_apply {R : Type*} [DecidableEq R] (rates : GeoSSERates R)
    (N : RangeState R → ℝ) (i : RangeState R) :
    dispersalGainRate rates N i =
      ∑ k ∈ i.1.attach, ∑ l ∈ (i.1.erase k.1).attach,
        N ⟨i.1.erase l.1, ⟨k.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp l.2).1.symm, k.2⟩⟩⟩ *
          rates.d k.1 l.1 := by
  rfl

section FiniteEventRates

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Within-region speciation gain rate $W_i^+ / \Delta t =
\sum_{j \in S} \sum_{\ell \in j, \{\ell\} = i} N_j w_\ell$. -/
def withinSpecGainRate (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) : ℝ :=
  ∑ j : RangeState R, ∑ l ∈ j.1, if ({l} : Finset R) = i.1 then N j * rates.w l else 0

@[simp]
lemma withinSpecGainRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    withinSpecGainRate rates N i =
      ∑ j : RangeState R, ∑ l ∈ j.1, if ({l} : Finset R) = i.1 then N j * rates.w l else 0 := by
  rfl

/-- Between-region speciation gain rate $B_i^+ / \Delta t =
\sum_{j \in S, i \subset j} N_j b^i_{j \setminus i}$. -/
def betweenSpecGainRate (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) : ℝ :=
  ∑ j : RangeState R, if i.1 ⊂ j.1 then N j * rates.b i.1 (j.1 \ i.1) else 0

@[simp]
lemma betweenSpecGainRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    betweenSpecGainRate rates N i =
      ∑ j : RangeState R, if i.1 ⊂ j.1 then N j * rates.b i.1 (j.1 \ i.1) else 0 := by
  rfl

/-- Local-extinction gain rate $E_i^+ / \Delta t =
\sum_{j \in S, i \subseteq j, |j \setminus i| = 1} \sum_{\ell \in j \setminus i} N_j e_\ell$
(with the ancestral containment condition $i \subseteq j$ made explicit). -/
def extinctionGainRate (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) : ℝ :=
  ∑ j : RangeState R,
    if i.1 ⊆ j.1 ∧ (j.1 \ i.1).card = 1 then ∑ l ∈ j.1 \ i.1, N j * rates.e l else 0

@[simp]
lemma extinctionGainRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    extinctionGainRate rates N i =
      ∑ j : RangeState R,
        if i.1 ⊆ j.1 ∧ (j.1 \ i.1).card = 1 then ∑ l ∈ j.1 \ i.1, N j * rates.e l else 0 := by
  rfl

/-- Un-repaired display formula for $E_i^+ / \Delta t$ from Eq. (12) omitting
$i \subseteq j$. -/
def literalExtinctionGainRate (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  ∑ j : RangeState R, if (j.1 \ i.1).card = 1 then ∑ l ∈ j.1 \ i.1, N j * rates.e l else 0

@[simp]
lemma literalExtinctionGainRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) :
    literalExtinctionGainRate rates N i =
      ∑ j : RangeState R,
        if (j.1 \ i.1).card = 1 then ∑ l ∈ j.1 \ i.1, N j * rates.e l else 0 := by
  rfl

/-- Dispersal loss rate $D_i^- / \Delta t =
\sum_{k \in i} \sum_{\ell \in R \setminus i} N_i d_{k\ell}$ for dispersal outside $i$. -/
def dispersalLossRate (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) : ℝ :=
  ∑ k ∈ i.1, ∑ l ∈ Finset.univ \ i.1, N i * rates.d k l

@[simp]
lemma dispersalLossRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    dispersalLossRate rates N i = ∑ k ∈ i.1, ∑ l ∈ Finset.univ \ i.1, N i * rates.d k l := by
  rfl

/-- Un-repaired display formula for $D_i^- / \Delta t$ from Eq. (13) summing over
$\ell \in R \setminus \{k\}$ whenever $|i| < |R|$. -/
def literalDispersalLossRate (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  if i.1.card < Fintype.card R then
    ∑ k ∈ i.1, ∑ l ∈ Finset.univ.erase k, N i * rates.d k l
  else 0

@[simp]
lemma literalDispersalLossRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) :
    literalDispersalLossRate rates N i =
      if i.1.card < Fintype.card R then
        ∑ k ∈ i.1, ∑ l ∈ Finset.univ.erase k, N i * rates.d k l
      else 0 := by
  rfl

/-- Between-region speciation loss rate $B_i^- / \Delta t =
\sum_{j \in S, j \subset i} \frac{1}{2} N_i b^j_{i \setminus j}$. -/
noncomputable def betweenSpecLossRate (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  ∑ j : RangeState R, if j.1 ⊂ i.1 then (1 / 2 : ℝ) * N i * rates.b j.1 (i.1 \ j.1) else 0

@[simp]
lemma betweenSpecLossRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) :
    betweenSpecLossRate rates N i =
      ∑ j : RangeState R, if j.1 ⊂ i.1 then (1 / 2 : ℝ) * N i * rates.b j.1 (i.1 \ j.1) else 0 := by
  rfl

/-- Total GeoSSE gain rate $\mathbb{P}_i^+(N) = (W_i^+ + D_i^+ + B_i^+ + E_i^+) / \Delta t$
(and $\hat{\mathbb{P}}_i^+(\Pi)$ when evaluated on state frequencies $\Pi$). -/
def geosseGainRate (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) : ℝ :=
  withinSpecGainRate rates N i + dispersalGainRate rates N i +
    betweenSpecGainRate rates N i + extinctionGainRate rates N i

lemma geosseGainRate_def (rates : GeoSSERates R) (N : RangeState R → ℝ) :
    geosseGainRate rates N = fun i ↦
      withinSpecGainRate rates N i + dispersalGainRate rates N i +
        betweenSpecGainRate rates N i + extinctionGainRate rates N i := by
  rfl

@[simp]
lemma geosseGainRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    geosseGainRate rates N i =
      withinSpecGainRate rates N i + dispersalGainRate rates N i +
        betweenSpecGainRate rates N i + extinctionGainRate rates N i := by
  rfl

/-- Total GeoSSE loss rate $\mathbb{P}_i^-(N) = (W_i^- + D_i^- + B_i^- + E_i^-) / \Delta t$
(and $\hat{\mathbb{P}}_i^-(\Pi)$ when evaluated on state frequencies $\Pi$). -/
noncomputable def geosseLossRate (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  withinSpecLossRate rates N i + dispersalLossRate rates N i +
    betweenSpecLossRate rates N i + extinctionLossRate rates N i

lemma geosseLossRate_def (rates : GeoSSERates R) (N : RangeState R → ℝ) :
    geosseLossRate rates N = fun i ↦
      withinSpecLossRate rates N i + dispersalLossRate rates N i +
        betweenSpecLossRate rates N i + extinctionLossRate rates N i := by
  rfl

@[simp]
lemma geosseLossRate_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    geosseLossRate rates N i =
      withinSpecLossRate rates N i + dispersalLossRate rates N i +
        betweenSpecLossRate rates N i + extinctionLossRate rates N i := by
  rfl

/-- GeoSSE count infinitesimal mean $\mu_i(N) = \mathbb{P}_i^+(N) - \mathbb{P}_i^-(N)$. -/
noncomputable def geosseCountMean (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  geosseGainRate rates N i - geosseLossRate rates N i

@[simp]
lemma geosseCountMean_apply (rates : GeoSSERates R) (N : RangeState R → ℝ) (i : RangeState R) :
    geosseCountMean rates N i = geosseGainRate rates N i - geosseLossRate rates N i := by
  rfl

/-- GeoSSE count infinitesimal variance $\sigma_i^2(N) = \mathbb{P}_i^+(N) + \mathbb{P}_i^-(N)$. -/
noncomputable def geosseCountVariance (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  geosseGainRate rates N i + geosseLossRate rates N i

@[simp]
lemma geosseCountVariance_apply (rates : GeoSSERates R) (N : RangeState R → ℝ)
    (i : RangeState R) :
    geosseCountVariance rates N i = geosseGainRate rates N i + geosseLossRate rates N i := by
  rfl

/-- Paper's un-normalized large-$N$ frequency drift
$\hat{\mu}_{\Pi_i}(\Pi) = \hat{\mathbb{P}}_i^+(\Pi) - \hat{\mathbb{P}}_i^-(\Pi)$
(Section 2.6, Eqs. (23) and (25)). -/
noncomputable def reducedFreqDrift (rates : GeoSSERates R) (freq : RangeState R → ℝ)
    (i : RangeState R) : ℝ :=
  geosseGainRate rates freq i - geosseLossRate rates freq i

@[simp]
lemma reducedFreqDrift_apply (rates : GeoSSERates R) (freq : RangeState R → ℝ)
    (i : RangeState R) :
    reducedFreqDrift rates freq i = geosseGainRate rates freq i - geosseLossRate rates freq i := by
  rfl

/-- Total unweighted event rate flux $\Phi_{\mathrm{total}, i} =
(r_{W_i^+} + r_{D_i^+} + r_{B_i^+} + r_{E_i^+}) - (r_{D_i^-} + r_{B_i^-} + r_{E_i^-})$ for range
state $i \in S$ (Section 2.6, line 755). -/
noncomputable def totalFlux (rates : GeoSSERates R) (i : RangeState R) : ℝ :=
  geosseGainRate rates (fun _ ↦ 1) i - geosseLossRate rates (fun _ ↦ 1) i

lemma totalFlux_def (rates : GeoSSERates R) :
    totalFlux rates = fun i ↦ geosseGainRate rates (fun _ ↦ 1) i -
      geosseLossRate rates (fun _ ↦ 1) i := by
  rfl

@[simp]
lemma totalFlux_apply (rates : GeoSSERates R) (i : RangeState R) :
    totalFlux rates i =
      geosseGainRate rates (fun _ ↦ 1) i - geosseLossRate rates (fun _ ↦ 1) i := by
  rfl

end FiniteEventRates

/-- Canonical two-region geographic state space $R = \{A, B\}$. -/
inductive TwoRegion : Type
  | A : TwoRegion
  | B : TwoRegion
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the two geographic regions $\{A, B\}$. -/
instance instFintypeTwoRegion : Fintype TwoRegion where
  elems := {.A, .B}
  complete := by rintro (_ | _) <;> simp

/-- Endemic range state $\{A\}$ in the 2-region GeoSSE model. -/
def rangeA : RangeState TwoRegion := ⟨{TwoRegion.A}, Finset.singleton_nonempty _⟩

/-- Endemic range state $\{B\}$ in the 2-region GeoSSE model. -/
def rangeB : RangeState TwoRegion := ⟨{TwoRegion.B}, Finset.singleton_nonempty _⟩

/-- Widespread range state $\{A, B\}$ in the 2-region GeoSSE model. -/
def rangeAB : RangeState TwoRegion :=
  ⟨{TwoRegion.A, TwoRegion.B}, ⟨TwoRegion.A, by simp⟩⟩

/-- Canonical rate parameter constructor for the 2-region GeoSSE model from the 7 scalar parameters
$(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B)$. -/
def twoRegionRates (wA wB eA eB dAB dBA bAB : ℝ) : GeoSSERates TwoRegion where
  w r := match r with | .A => wA | .B => wB
  e r := match r with | .A => eA | .B => eB
  d k l := match k, l with
    | .A, .B => dAB
    | .B, .A => dBA
    | _, _ => 0
  b s t := if (s = {TwoRegion.A} ∧ t = {TwoRegion.B}) ∨
      (s = {TwoRegion.B} ∧ t = {TwoRegion.A}) then bAB else 0

@[simp]
lemma univ_twoRegion : (Finset.univ : Finset TwoRegion) = {.A, .B} := by
  rfl

@[simp]
lemma card_twoRegion : Fintype.card TwoRegion = 2 := by
  decide

@[simp]
lemma rangeA_val : rangeA.1 = {TwoRegion.A} := by
  rfl

@[simp]
lemma rangeB_val : rangeB.1 = {TwoRegion.B} := by
  rfl

@[simp]
lemma rangeAB_val : rangeAB.1 = {TwoRegion.A, TwoRegion.B} := by
  rfl

/-- Exhaustive case split on the three nonempty geographic ranges of `TwoRegion`. -/
lemma rangeState_twoRegion_cases (s : RangeState TwoRegion) :
    s = rangeA ∨ s = rangeB ∨ s = rangeAB := by
  rcases s with ⟨s, hs⟩
  have hsub : s ⊆ ({.A, .B} : Finset TwoRegion) := fun x _ ↦ by cases x <;> simp
  by_cases hA : TwoRegion.A ∈ s <;> by_cases hB : TwoRegion.B ∈ s
  · right; right; apply Subtype.ext; ext x; cases x <;> simp [hA, hB]
  · left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB]
  · right; left; apply Subtype.ext; ext x; cases x <;> simp [hA, hB]
  · exfalso; rcases hs with ⟨x, hx⟩; cases x <;> contradiction

lemma rangeA_ne_rangeB : rangeA ≠ rangeB := by decide

lemma rangeA_ne_rangeAB : rangeA ≠ rangeAB := by decide

lemma rangeB_ne_rangeAB : rangeB ≠ rangeAB := by decide

/-- Sum expansion across the three range states $\{A\}, \{B\}, \{A, B\}$ of a 2-region GeoSSE
system. -/
lemma sum_rangeState_twoRegion {M : Type*} [AddCommMonoid M] (f : RangeState TwoRegion → M) :
    (∑ s : RangeState TwoRegion, f s) = f rangeA + f rangeB + f rangeAB := by
  have huniv : (Finset.univ : Finset (RangeState TwoRegion)) = {rangeA, rangeB, rangeAB} := by
    ext s; simp [rangeState_twoRegion_cases s]
  rw [huniv, Finset.sum_insert (by simp [rangeA_ne_rangeB, rangeA_ne_rangeAB]),
    Finset.sum_insert (by simp [rangeB_ne_rangeAB]), Finset.sum_singleton, add_assoc]

@[simp]
lemma card_rangeState_twoRegion : Fintype.card (RangeState TwoRegion) = 3 := by
  rw [Fintype.card_eq_sum_ones, sum_rangeState_twoRegion]

@[simp]
lemma twoRegionRates_w_A (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).w .A = wA := by rfl

@[simp]
lemma twoRegionRates_w_B (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).w .B = wB := by rfl

@[simp]
lemma twoRegionRates_e_A (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).e .A = eA := by rfl

@[simp]
lemma twoRegionRates_e_B (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).e .B = eB := by rfl

@[simp]
lemma twoRegionRates_d_A_B (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).d .A .B = dAB := by rfl

@[simp]
lemma twoRegionRates_d_B_A (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).d .B .A = dBA := by rfl

@[simp]
lemma twoRegionRates_d_A_A (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).d .A .A = 0 := by rfl

@[simp]
lemma twoRegionRates_d_B_B (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).d .B .B = 0 := by rfl

lemma twoRegionRates_b_apply (wA wB eA eB dAB dBA bAB : ℝ) (s t : Finset TwoRegion) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).b s t =
      if (s = {TwoRegion.A} ∧ t = {TwoRegion.B}) ∨
        (s = {TwoRegion.B} ∧ t = {TwoRegion.A}) then bAB else 0 := by rfl

@[simp]
lemma twoRegionRates_b_A_B (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).b {TwoRegion.A} {TwoRegion.B} = bAB := by
  simp [twoRegionRates_b_apply]

@[simp]
lemma twoRegionRates_b_B_A (wA wB eA eB dAB dBA bAB : ℝ) :
    (twoRegionRates wA wB eA eB dAB dBA bAB).b {TwoRegion.B} {TwoRegion.A} = bAB := by
  simp [twoRegionRates_b_apply]

/-- Canonical three-region geographic state space $R = \{A, B, C\}$. -/
inductive ThreeRegion : Type
  | A : ThreeRegion
  | B : ThreeRegion
  | C : ThreeRegion
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the three geographic regions $\{A, B, C\}$. -/
instance instFintypeThreeRegion : Fintype ThreeRegion where
  elems := {.A, .B, .C}
  complete := by rintro (_ | _ | _) <;> simp

@[simp]
lemma univ_threeRegion : (Finset.univ : Finset ThreeRegion) = {.A, .B, .C} := by
  rfl

@[simp]
lemma card_threeRegion : Fintype.card ThreeRegion = 3 := by
  decide

end GeoSSEDefs

end Papers.arxiv_2402_00246
