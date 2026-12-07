module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v2),
   https://arxiv.org/abs/2411.02694v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.NetworkModel
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial-Temporal Bernoulli Process and Vector GLM on Networks

Formalization of the spatial-temporal Bernoulli process representation of discrete-time unit
uncertainty network point processes, equivalence of conditional intensities and log-likelihoods,
constructive finite-horizon probability measure on `Fin M → Option (Fin V)`, history filtration,
vector generalized linear model (GLM) link mapping `Φ`, and conditional expectation identity from
Section 5.3 and Appendix C.4 of:

- Xiuyuan Cheng, Tingnan Gong, and Yao Xie, *"Point processes with event time uncertainty"*,
  `arXiv:2411.02694v2`.

## Main declarations

- **Binary trajectory encoding & Bernoulli equivalence**:
  `Papers.arxiv_2411_02694.nodeIndicator`,
  `Papers.arxiv_2411_02694.anyEventIndicator`,
  `Papers.arxiv_2411_02694.trajectoryOfEvents`,
  `Papers.arxiv_2411_02694.networkBernoulliIntensity`,
  `Papers.arxiv_2411_02694.networkBernoulliIntensity_trajectoryOfEvents_eq`,
  `Papers.arxiv_2411_02694.networkBernoulliIntensity_historyAdapted`,
  `Papers.arxiv_2411_02694.networkBernoulliLogLikelihood`,
  `Papers.arxiv_2411_02694.networkBernoulliLogLikelihood_eq`.
- **Constructive spatial-temporal Bernoulli law & history filtration**:
  `Papers.arxiv_2411_02694.networkBernoulliStepProb`,
  `Papers.arxiv_2411_02694.sum_networkBernoulliStepProb`,
  `Papers.arxiv_2411_02694.networkBernoulliTrajProb`,
  `Papers.arxiv_2411_02694.sum_networkBernoulliTrajProb`,
  `Papers.arxiv_2411_02694.networkBernoulliPMF`,
  `Papers.arxiv_2411_02694.networkBernoulliMeasure`,
  `Papers.arxiv_2411_02694.networkHistoryFiltration`,
  `Papers.arxiv_2411_02694.measurable_of_historyAdapted`,
  `Papers.arxiv_2411_02694.stronglyMeasurable_of_historyAdapted`.
- **Network GLM link & conditional expectation**:
  `Papers.arxiv_2411_02694.networkGLMLink`,
  `Papers.arxiv_2411_02694.networkGLMLink_smul`,
  `Papers.arxiv_2411_02694.networkGLMLink_smul_eq_glmLink_mul`,
  `Papers.arxiv_2411_02694.condExp_networkBernoulli_eq_link`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
- Section 5.3:
  `nodeIndicator`, `anyEventIndicator`, `trajectoryOfEvents`, `networkBernoulliIntensity`,
  `networkBernoulliIntensity_trajectoryOfEvents_eq`.
- Section 5.3:
  `networkBernoulliLogLikelihood`, `networkBernoulliLogLikelihood_eq`.
- Section 5.3 & Appendix C.4:
  `networkBernoulliStepProb`, `networkBernoulliTrajProb`, `networkBernoulliPMF`,
  `networkBernoulliMeasure`, `networkHistoryFiltration`, `networkGLMLink`,
  `networkGLMLink_smul_eq_glmLink_mul`, `condExp_networkBernoulli_eq_link`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02694

open MeasureTheory Filter

/-! ### Spatial-Temporal Bernoulli Process & Vector GLM -/

section BernoulliNetwork

/-- Node-level event indicator `y_t(u) ∈ {0, 1}` for a single step `x : Option (Fin V)`
(`1` iff `x = some u`). -/
def nodeIndicator {V : ℕ} (x : Option (Fin V)) (u : Fin V) : ℝ :=
  if x = some u then 1 else 0

/-- Definitional unfolding of `nodeIndicator`. -/
theorem nodeIndicator_def {V : ℕ} (x : Option (Fin V)) (u : Fin V) :
    nodeIndicator x u = if x = some u then 1 else 0 :=
  rfl

@[simp]
theorem nodeIndicator_none {V : ℕ} (u : Fin V) : nodeIndicator none u = 0 := by
  simp [nodeIndicator]

@[simp]
theorem nodeIndicator_some {V : ℕ} (u v : Fin V) :
    nodeIndicator (some u) v = if u = v then 1 else 0 := by
  simp [nodeIndicator]

theorem nodeIndicator_nonneg {V : ℕ} (x : Option (Fin V)) (u : Fin V) :
    0 ≤ nodeIndicator x u := by
  rw [nodeIndicator_def]
  split_ifs <;> norm_num

/-- Network-wide event indicator `ȳ_t = ∑ u, y_t(u) ∈ {0, 1}` for a single step
`x : Option (Fin V)` (`1` iff `x ≠ none`). -/
def anyEventIndicator {V : ℕ} (x : Option (Fin V)) : ℝ :=
  ∑ u : Fin V, nodeIndicator x u

/-- Definitional unfolding of `anyEventIndicator`. -/
theorem anyEventIndicator_def {V : ℕ} (x : Option (Fin V)) :
    anyEventIndicator x = ∑ u : Fin V, nodeIndicator x u :=
  rfl

@[simp]
theorem anyEventIndicator_none {V : ℕ} : anyEventIndicator (none : Option (Fin V)) = 0 := by
  simp [anyEventIndicator]

@[simp]
theorem anyEventIndicator_some {V : ℕ} (u : Fin V) : anyEventIndicator (some u) = 1 := by
  simp [anyEventIndicator]

/-- Trajectory `Fin N → Option (Fin V)` induced by `n` events at strictly increasing grid bins
`eventIdx : Fin n → Fin N` and node locations `loc : Fin n → Fin V`. -/
noncomputable def trajectoryOfEvents {n N V : ℕ} (eventIdx : Fin n → Fin N)
    (loc : Fin n → Fin V) (t : Fin N) : Option (Fin V) :=
  if h : ∃ k : Fin n, eventIdx k = t then some (loc h.choose) else none

/-- Definitional unfolding of `trajectoryOfEvents`. -/
theorem trajectoryOfEvents_def {n N V : ℕ} (eventIdx : Fin n → Fin N)
    (loc : Fin n → Fin V) (t : Fin N) :
    trajectoryOfEvents eventIdx loc t =
      if h : ∃ k : Fin n, eventIdx k = t then some (loc h.choose) else none :=
  rfl

@[simp]
theorem trajectoryOfEvents_eventIdx {n N V : ℕ} (eventIdx : Fin n → Fin N)
    (hinj : Function.Injective eventIdx) (loc : Fin n → Fin V) (k : Fin n) :
    trajectoryOfEvents eventIdx loc (eventIdx k) = some (loc k) := by
  have hex : ∃ k' : Fin n, eventIdx k' = eventIdx k := ⟨k, rfl⟩
  simp only [trajectoryOfEvents, hex, ↓reduceDIte]
  congr 2
  exact hinj hex.choose_spec

@[simp]
theorem trajectoryOfEvents_of_notMem {n N V : ℕ} (eventIdx : Fin n → Fin N)
    (loc : Fin n → Fin V) {t : Fin N} (ht : ∀ k : Fin n, eventIdx k ≠ t) :
    trajectoryOfEvents eventIdx loc t = none := by
  have hnot : ¬ ∃ k : Fin n, eventIdx k = t := fun ⟨k, hk⟩ ↦ ht k hk
  simp only [trajectoryOfEvents, hnot, ↓reduceDIte]

/-- Autoregressive spatial-temporal Bernoulli conditional intensity
`Λ_t[θ](u) = μ u + ∑_{i < t} ∑_{u' : Fin V} nodeIndicator (y i) u' * K i t u' u`
on grid bin `t : Fin N` and node `u : Fin V`. -/
def networkBernoulliIntensity {N V : ℕ} (μ : Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) (y : Fin N → Option (Fin V))
    (t : Fin N) (u : Fin V) : ℝ :=
  μ u + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < t),
    ∑ u' : Fin V, nodeIndicator (y i) u' * K i t u' u

/-- Definitional unfolding of `networkBernoulliIntensity`. -/
theorem networkBernoulliIntensity_def {N V : ℕ} (μ : Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) (y : Fin N → Option (Fin V))
    (t : Fin N) (u : Fin V) :
    networkBernoulliIntensity μ K y t u =
      μ u + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < t),
        ∑ u' : Fin V, nodeIndicator (y i) u' * K i t u' u :=
  rfl

/-- Causality (history adaptedness) of `networkBernoulliIntensity`: at step `t`, `Λ_t[θ]` depends
only on trajectory coordinates `i < t`. -/
theorem networkBernoulliIntensity_historyAdapted {N V : ℕ} (μ : Fin V → ℝ)
    (K : Fin N → Fin N → Fin V → Fin V → ℝ) (t : Fin N)
    (ω ω' : Fin N → Option (Fin V)) (hagree : ∀ i : Fin N, i < t → ω i = ω' i) :
    networkBernoulliIntensity μ K ω t = networkBernoulliIntensity μ K ω' t := by
  ext u
  rw [networkBernoulliIntensity_def, networkBernoulliIntensity_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hagree i (Finset.mem_filter.mp hi).2]

/-- Equivalence between the Bernoulli intensity `networkBernoulliIntensity` evaluated on
`trajectoryOfEvents eventIdx loc` and the discrete-time event intensity
`networkDiscreteIntensity` for strictly increasing event indices `eventIdx`. -/
theorem networkBernoulliIntensity_trajectoryOfEvents_eq {n N V : ℕ}
    (μ : Fin V → ℝ) (K : Fin N → Fin N → Fin V → Fin V → ℝ)
    (eventIdx : Fin n → Fin N) (hevent : StrictMono eventIdx)
    (loc : Fin n → Fin V) (j : Fin N) (u : Fin V) :
    networkBernoulliIntensity μ K (trajectoryOfEvents eventIdx loc) j u =
      networkDiscreteIntensity μ K eventIdx loc j u := by
  classical
  rw [networkBernoulliIntensity_def, networkDiscreteIntensity_def]
  congr 1
  let S : Finset (Fin N) :=
    (Finset.univ.filter (fun k : Fin n ↦ eventIdx k < j)).image eventIdx
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin N ↦ i < j) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ hevent.injective hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [trajectoryOfEvents_eventIdx eventIdx hevent.injective loc k]
    simp only [nodeIndicator_some, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · intro i hi hni
    have hnot : ∀ k : Fin n, eventIdx k ≠ i := by
      intro k hk
      apply hni
      refine Finset.mem_image.mpr ⟨k, ?_, hk⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ (Finset.mem_filter.mp hi).2⟩
    rw [trajectoryOfEvents_of_notMem eventIdx loc hnot]
    simp

/-- Spatial-temporal Bernoulli process log-likelihood on a trajectory `y : Fin N → Option (Fin V)`
under step size `h` and discrete intensities `Λ : Fin N → Fin V → ℝ`. -/
noncomputable def networkBernoulliLogLikelihood {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (y : Fin N → Option (Fin V)) : ℝ :=
  ∑ t : Fin N,
    (anyEventIndicator (y t) *
        Real.log ((1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ t)) *
          ∑ u : Fin V, nodeIndicator (y t) u * (Λ t u / totalDiscreteNetworkIntensity Λ t)) -
      (1 - anyEventIndicator (y t)) * h * totalDiscreteNetworkIntensity Λ t)

/-- Definitional unfolding of `networkBernoulliLogLikelihood`. -/
theorem networkBernoulliLogLikelihood_def {N V : ℕ} (h : ℝ) (Λ : Fin N → Fin V → ℝ)
    (y : Fin N → Option (Fin V)) :
    networkBernoulliLogLikelihood h Λ y =
      ∑ t : Fin N,
        (anyEventIndicator (y t) *
            Real.log ((1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ t)) *
              ∑ u : Fin V, nodeIndicator (y t) u * (Λ t u / totalDiscreteNetworkIntensity Λ t)) -
          (1 - anyEventIndicator (y t)) * h * totalDiscreteNetworkIntensity Λ t) :=
  rfl

/-- Equivalence between the spatial-temporal Bernoulli vector log-likelihood and the discrete-time
network log-likelihood. -/
theorem networkBernoulliLogLikelihood_eq {n N V : ℕ} {h : ℝ} (hh : 0 < h)
    (eventIdx : Fin n → Fin N) (hevent : StrictMono eventIdx) (loc : Fin n → Fin V)
    (Λ : Fin N → Fin V → ℝ)
    (hpos : ∀ k : Fin n, 0 < Λ (eventIdx k) (loc k))
    (htot : ∀ j : Fin N, 0 < totalDiscreteNetworkIntensity Λ j) :
    networkBernoulliLogLikelihood h Λ (trajectoryOfEvents eventIdx loc) =
      (∑ k : Fin n, Real.log
        ((Real.exp (h * totalDiscreteNetworkIntensity Λ (eventIdx k)) - 1) *
          (Λ (eventIdx k) (loc k) / totalDiscreteNetworkIntensity Λ (eventIdx k)))) -
      h * ∑ j : Fin N, totalDiscreteNetworkIntensity Λ j := by
  classical
  rw [networkBernoulliLogLikelihood_def]
  let S : Finset (Fin N) := Finset.univ.image eventIdx
  let term : Fin N → ℝ := fun t ↦
    anyEventIndicator (trajectoryOfEvents eventIdx loc t) *
        Real.log ((1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ t)) *
          ∑ u : Fin V, nodeIndicator (trajectoryOfEvents eventIdx loc t) u *
            (Λ t u / totalDiscreteNetworkIntensity Λ t)) -
      (1 - anyEventIndicator (trajectoryOfEvents eventIdx loc t)) *
        h * totalDiscreteNetworkIntensity Λ t
  have hsplit1 :
      (∑ t : Fin N, term t) =
        (∑ t ∈ S, term t) + ∑ t ∈ Finset.univ.filter (fun t ↦ t ∉ S), term t := by
    have hfilter := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin N))) (p := fun t ↦ t ∈ S) (f := term)
    rw [← hfilter]
    congr 1
    congr 1
    ext t
    simp
  have hS_sum :
      (∑ t ∈ S, term t) =
        ∑ k : Fin n, Real.log
          ((1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ (eventIdx k))) *
            (Λ (eventIdx k) (loc k) / totalDiscreteNetworkIntensity Λ (eventIdx k))) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hevent.injective hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]
    rw [trajectoryOfEvents_eventIdx eventIdx hevent.injective loc k]
    simp [Finset.sum_ite_eq]
  have hSc_sum :
      (∑ t ∈ Finset.univ.filter (fun t ↦ t ∉ S), term t) =
        - ∑ t ∈ Finset.univ.filter (fun t ↦ t ∉ S), h * totalDiscreteNetworkIntensity Λ t := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_not : ∀ k : Fin n, eventIdx k ≠ t := by
      intro k hk
      exact (Finset.mem_filter.mp ht).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    dsimp only [term]
    rw [trajectoryOfEvents_of_notMem eventIdx loc ht_not]
    simp
  have htot_split :
      h * ∑ j : Fin N, totalDiscreteNetworkIntensity Λ j =
        (∑ k : Fin n, h * totalDiscreteNetworkIntensity Λ (eventIdx k)) +
        ∑ t ∈ Finset.univ.filter (fun t ↦ t ∉ S), h * totalDiscreteNetworkIntensity Λ t := by
    rw [Finset.mul_sum]
    have hfilter := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun t ↦ t ∈ S) (f := fun t ↦ h * totalDiscreteNetworkIntensity Λ t)
    rw [← hfilter]
    congr 1
    have hS_eq : Finset.univ.filter (fun t : Fin N ↦ t ∈ S) = S := by ext t; simp
    rw [hS_eq, Finset.sum_image (fun a _ b _ hab ↦ hevent.injective hab)]
  change (∑ t : Fin N, term t) = _
  rw [hsplit1, hS_sum, hSc_sum, htot_split]
  have hlog_eq :
      (∑ k : Fin n, Real.log
        ((Real.exp (h * totalDiscreteNetworkIntensity Λ (eventIdx k)) - 1) *
          (Λ (eventIdx k) (loc k) / totalDiscreteNetworkIntensity Λ (eventIdx k)))) -
      (∑ k : Fin n, h * totalDiscreteNetworkIntensity Λ (eventIdx k)) =
      ∑ k : Fin n, Real.log
        ((1 - Real.exp (-h * totalDiscreteNetworkIntensity Λ (eventIdx k))) *
          (Λ (eventIdx k) (loc k) / totalDiscreteNetworkIntensity Λ (eventIdx k))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set B := totalDiscreteNetworkIntensity Λ (eventIdx k)
    set r := Λ (eventIdx k) (loc k) / B
    have hB : 0 < B := htot (eventIdx k)
    have hr : 0 < r := div_pos (hpos k) hB
    have hexp1 : 0 < Real.exp (h * B) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hh hB))
    have hexp2 : 0 < Real.exp (-(h * B)) := Real.exp_pos _
    have hprod_eq :
        ((Real.exp (h * B) - 1) * r) * Real.exp (-(h * B)) =
          (1 - Real.exp (-h * B)) * r := by
      have hmul : Real.exp (h * B) * Real.exp (-(h * B)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        ((Real.exp (h * B) - 1) * r) * Real.exp (-(h * B))
          = (Real.exp (h * B) * Real.exp (-(h * B)) - Real.exp (-(h * B))) * r := by ring
        _ = (1 - Real.exp (-h * B)) * r := by rw [hmul]; ring_nf
    rw [← hprod_eq, Real.log_mul (mul_pos hexp1 hr).ne' hexp2.ne', Real.log_exp]
    ring
  linarith

/-- Single-step transition probability on `Option (Fin V)` under step size `h` and node
intensities `lamVec : Fin V → ℝ`: `exp (-h * ∑ v, lamVec v)` at `none` and
`(1 - exp (-h * ∑ v, lamVec v)) * (lamVec u / ∑ v, lamVec v)` at `some u`. -/
noncomputable def networkBernoulliStepProb {V : ℕ} (h : ℝ) (lamVec : Fin V → ℝ) :
    Option (Fin V) → ℝ
  | none => Real.exp (-h * ∑ v : Fin V, lamVec v)
  | some u =>
    (1 - Real.exp (-h * ∑ v : Fin V, lamVec v)) * (lamVec u / ∑ v : Fin V, lamVec v)

/-- Definitional unfolding of `networkBernoulliStepProb`. -/
theorem networkBernoulliStepProb_def {V : ℕ} (h : ℝ) (lamVec : Fin V → ℝ) (x : Option (Fin V)) :
    networkBernoulliStepProb h lamVec x =
      match x with
      | none => Real.exp (-h * ∑ v : Fin V, lamVec v)
      | some u =>
        (1 - Real.exp (-h * ∑ v : Fin V, lamVec v)) * (lamVec u / ∑ v : Fin V, lamVec v) :=
  rfl

@[simp]
theorem networkBernoulliStepProb_none {V : ℕ} (h : ℝ) (lamVec : Fin V → ℝ) :
    networkBernoulliStepProb h lamVec none = Real.exp (-h * ∑ v : Fin V, lamVec v) :=
  rfl

@[simp]
theorem networkBernoulliStepProb_some {V : ℕ} (h : ℝ) (lamVec : Fin V → ℝ) (u : Fin V) :
    networkBernoulliStepProb h lamVec (some u) =
      (1 - Real.exp (-h * ∑ v : Fin V, lamVec v)) * (lamVec u / ∑ v : Fin V, lamVec v) :=
  rfl

/-- Nonnegativity of `networkBernoulliStepProb` whenever `0 ≤ h` and all node intensities are
nonnegative. -/
theorem networkBernoulliStepProb_nonneg {V : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {lamVec : Fin V → ℝ} (hlam : ∀ u : Fin V, 0 ≤ lamVec u) (x : Option (Fin V)) :
    0 ≤ networkBernoulliStepProb h lamVec x := by
  cases x with
  | none =>
    simp only [networkBernoulliStepProb_none]
    exact (Real.exp_pos _).le
  | some u =>
    simp only [networkBernoulliStepProb_some]
    have hsum : 0 ≤ ∑ v : Fin V, lamVec v := Finset.sum_nonneg fun v _ ↦ hlam v
    have h1 : 0 ≤ 1 - Real.exp (-h * ∑ v : Fin V, lamVec v) := by
      have hexp : Real.exp (-h * ∑ v : Fin V, lamVec v) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      linarith
    exact mul_nonneg h1 (div_nonneg (hlam u) hsum)

/-- Normalization of `networkBernoulliStepProb`: the probabilities over `Option (Fin V)` sum to
`1` whenever `0 < V` and all node intensities are strictly positive. -/
theorem sum_networkBernoulliStepProb {V : ℕ} (hV : 0 < V) (h : ℝ)
    {lamVec : Fin V → ℝ} (hlam : ∀ u : Fin V, 0 < lamVec u) :
    ∑ x : Option (Fin V), networkBernoulliStepProb h lamVec x = 1 := by
  rw [Fintype.sum_option]
  simp only [networkBernoulliStepProb_none, networkBernoulliStepProb_some]
  have hsum_pos : 0 < ∑ v : Fin V, lamVec v :=
    Finset.sum_pos (fun v _ ↦ hlam v) ⟨⟨0, hV⟩, Finset.mem_univ _⟩
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self hsum_pos.ne']
  ring

/-- Joint trajectory probability weight
`∏ t : Fin M, networkBernoulliStepProb h (Λ t ω) (ω t)`. -/
noncomputable def networkBernoulliTrajProb {M V : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (ω : Fin M → Option (Fin V)) : ℝ :=
  ∏ t : Fin M, networkBernoulliStepProb h (Λ t ω) (ω t)

/-- Definitional unfolding of `networkBernoulliTrajProb`. -/
theorem networkBernoulliTrajProb_def {M V : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (ω : Fin M → Option (Fin V)) :
    networkBernoulliTrajProb h Λ ω = ∏ t : Fin M, networkBernoulliStepProb h (Λ t ω) (ω t) :=
  rfl

/-- Nonnegativity of `networkBernoulliTrajProb`. -/
theorem networkBernoulliTrajProb_nonneg {M V : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u)
    (ω : Fin M → Option (Fin V)) :
    0 ≤ networkBernoulliTrajProb h Λ ω :=
  Finset.prod_nonneg fun t _ ↦ networkBernoulliStepProb_nonneg hh (fun u ↦ (hpos t ω u).le) (ω t)

private def refStepProb {V : ℕ} : Option (Fin V) → ℝ
  | none => 1
  | some _ => 0

private noncomputable def hybridTrajProb {M V : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (k : ℕ) (ω : Fin M → Option (Fin V)) : ℝ :=
  ∏ i : Fin M, if i.1 < k then networkBernoulliStepProb h (Λ i ω) (ω i) else refStepProb (ω i)

private lemma sum_hybridTrajProb_zero {M V : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ) :
    ∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ 0 ω = 1 := by
  simp only [hybridTrajProb, Nat.not_lt_zero, ↓reduceIte]
  rw [← Fintype.prod_sum (fun (_ : Fin M) (x : Option (Fin V)) ↦ refStepProb x)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fintype.sum_option]
  simp [refStepProb]

private lemma hybridTrajProb_eq_trajProb {M V : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (ω : Fin M → Option (Fin V)) :
    hybridTrajProb h Λ M ω = networkBernoulliTrajProb h Λ ω := by
  rw [hybridTrajProb, networkBernoulliTrajProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [i.2, ↓reduceIte]

private lemma sum_hybridTrajProb_succ_mul {M V : ℕ} (hV : 0 < V) (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u)
    {k : ℕ} (hk : k < M) (F : (Fin M → Option (Fin V)) → ℝ)
    (hF : ∀ (ω : Fin M → Option (Fin V)) (x : Option (Fin V)),
      F (Function.update ω ⟨k, hk⟩ x) = F ω) :
    (∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ (k + 1) ω * F ω) =
      ∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ k ω * F ω := by
  let r : Fin M := ⟨k, hk⟩
  let e := (Equiv.funSplitAt r (Option (Fin V))).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  nth_rw 2 [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  let ω₀ : Fin M → Option (Fin V) := e (none, ω')
  have hupdate : ∀ x : Option (Fin V), e (x, ω') = Function.update ω₀ r x := by
    intro x
    ext j
    by_cases hj : j = r
    · subst hj
      simp [e, ω₀]
    · simp [e, ω₀, hj]
  have hLam_lt : ∀ (x : Option (Fin V)) (i : Fin M), i.1 < k →
      Λ i (e (x, ω')) = Λ i ω₀ := by
    intro x i hik
    refine hadapt i (e (x, ω')) ω₀ fun j hji ↦ ?_
    have hjr : j ≠ r := fun hjeq ↦ by
      have h1 : j.1 < i.1 := hji
      have h2 : j.1 = k := Fin.ext_iff.mp hjeq
      omega
    simp [e, ω₀, hjr]
  have hsplit_prod : ∀ x : Option (Fin V),
      hybridTrajProb h Λ (k + 1) (e (x, ω')) =
        (∏ i ∈ Finset.univ.erase r,
          if i.1 < k then networkBernoulliStepProb h (Λ i ω₀) (ω₀ i) else refStepProb (ω₀ i)) *
        networkBernoulliStepProb h (Λ r ω₀) x := by
    intro x
    rw [hybridTrajProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hr_lt : r.1 < k + 1 := Nat.lt_succ_self k
    have hxr : e (x, ω') r = x := by simp [e]
    have hLam_r : Λ r (e (x, ω')) = Λ r ω₀ := by
      refine hadapt r (e (x, ω')) ω₀ fun j hjr ↦ ?_
      have hjr' : j ≠ r := ne_of_lt hjr
      simp [e, ω₀, hjr']
    simp only [hr_lt, ↓reduceIte, hxr, hLam_r]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir := Finset.ne_of_mem_erase hi
    have hir_val : i.1 ≠ k := fun hval ↦ hir (Fin.ext hval)
    have hxi : e (x, ω') i = ω₀ i := by simp [e, ω₀, hir]
    by_cases hik : i.1 < k
    · have hik1 : i.1 < k + 1 := Nat.lt_succ_of_lt hik
      simp only [hik1, hik, ↓reduceIte, hxi, hLam_lt x i hik]
    · have hnik1 : ¬(i.1 < k + 1) := by omega
      simp only [hnik1, hik, ↓reduceIte, hxi]
  have hsplit_prod0 : ∀ x : Option (Fin V),
      hybridTrajProb h Λ k (e (x, ω')) =
        (∏ i ∈ Finset.univ.erase r,
          if i.1 < k then networkBernoulliStepProb h (Λ i ω₀) (ω₀ i) else refStepProb (ω₀ i)) *
        refStepProb x := by
    intro x
    rw [hybridTrajProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hr_nlt : ¬ (r.1 < k) := Nat.lt_irrefl k
    have hxr : e (x, ω') r = x := by simp [e]
    simp only [hr_nlt, ↓reduceIte, hxr]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir := Finset.ne_of_mem_erase hi
    have hxi : e (x, ω') i = ω₀ i := by simp [e, ω₀, hir]
    by_cases hik : i.1 < k
    · simp only [hik, ↓reduceIte, hxi, hLam_lt x i hik]
    · simp only [hik, ↓reduceIte, hxi]
  have hFx : ∀ x : Option (Fin V), F (e (x, ω')) = F ω₀ := fun x ↦ by
    rw [hupdate x, hF ω₀ x]
  simp_rw [hsplit_prod, hsplit_prod0, hFx, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  rw [sum_networkBernoulliStepProb hV h (hpos r ω₀), Fintype.sum_option]
  simp [refStepProb]

/-- Normalization of `networkBernoulliTrajProb` over all trajectories `Fin M → Option (Fin V)`. -/
theorem sum_networkBernoulliTrajProb {M V : ℕ} (hV : 0 < V) (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u) :
    ∑ ω : Fin M → Option (Fin V), networkBernoulliTrajProb h Λ ω = 1 := by
  have hind : ∀ k : ℕ, k ≤ M → ∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ k ω = 1 := by
    intro k hk
    induction k with
    | zero => exact sum_hybridTrajProb_zero h Λ
    | succ k ih =>
      have hkM : k < M := hk
      have hstep :=
        sum_hybridTrajProb_succ_mul hV h Λ hadapt hpos hkM (fun _ ↦ 1) (fun _ _ ↦ rfl)
      simp only [mul_one] at hstep
      exact hstep.trans (ih hkM.le)
  have hM := hind M le_rfl
  simp_rw [hybridTrajProb_eq_trajProb] at hM
  exact hM

/-- Constructive probability mass function of the autoregressive spatial-temporal Bernoulli
process on `Fin M → Option (Fin V)`. -/
noncomputable def networkBernoulliPMF {M V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u) :
    PMF (Fin M → Option (Fin V)) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal (networkBernoulliTrajProb h Λ ω))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun ω _ ↦ networkBernoulliTrajProb_nonneg hh Λ hpos ω)]
      rw [sum_networkBernoulliTrajProb hV h Λ hadapt hpos, ENNReal.ofReal_one])

/-- Evaluation of `networkBernoulliPMF` at a trajectory `ω`. -/
@[simp]
theorem networkBernoulliPMF_apply {M V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u)
    (ω : Fin M → Option (Fin V)) :
    (networkBernoulliPMF hV hh Λ hadapt hpos ω).toReal = networkBernoulliTrajProb h Λ ω := by
  rw [networkBernoulliPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (networkBernoulliTrajProb_nonneg hh Λ hpos ω)]

/-- Constructive probability measure on `Fin M → Option (Fin V)` for the spatial-temporal
Bernoulli process with step probabilities `exp (-h * bar_Λ_t)` at `none` and
`(1 - exp (-h * bar_Λ_t)) * (Λ_t(u) / bar_Λ_t)` at `some u`. -/
noncomputable def networkBernoulliMeasure {M V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u) :
    Measure (Fin M → Option (Fin V)) :=
  (networkBernoulliPMF hV hh Λ hadapt hpos).toMeasure

/-- Definitional unfolding of `networkBernoulliMeasure`. -/
theorem networkBernoulliMeasure_def {M V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u) :
    networkBernoulliMeasure hV hh Λ hadapt hpos =
      (networkBernoulliPMF hV hh Λ hadapt hpos).toMeasure :=
  rfl

/-- Probability measure instance for `networkBernoulliMeasure`. -/
instance instIsProbabilityMeasureNetworkBernoulliMeasure {M V : ℕ} (hV : 0 < V)
    {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u) :
    IsProbabilityMeasure (networkBernoulliMeasure hV hh Λ hadapt hpos) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- History filtration `ℱ_t = σ{ ω i : i < t }` on trajectories `Fin M → Option (Fin V)`. -/
@[instance_reducible]
def networkHistoryFiltration (M V : ℕ) (t : Fin M) :
    MeasurableSpace (Fin M → Option (Fin V)) :=
  ⨆ (i : Fin M) (_ : i < t), MeasurableSpace.comap (fun ω ↦ ω i) inferInstance

/-- Definitional unfolding of `networkHistoryFiltration`. -/
theorem networkHistoryFiltration_def (M V : ℕ) (t : Fin M) :
    networkHistoryFiltration M V t =
      ⨆ (i : Fin M) (_ : i < t), MeasurableSpace.comap (fun ω ↦ ω i) inferInstance :=
  rfl

/-- Each σ-algebra in `networkHistoryFiltration` is a sub-σ-algebra of the ambient product
measurable space. -/
theorem networkHistoryFiltration_le (M V : ℕ) (t : Fin M) :
    networkHistoryFiltration M V t ≤
      (inferInstance : MeasurableSpace (Fin M → Option (Fin V))) := by
  refine iSup₂_le fun i _ ↦ ?_
  exact (measurable_pi_apply i).comap_le

/-- Monotonicity of `networkHistoryFiltration` with respect to time `t`. -/
theorem networkHistoryFiltration_mono (M V : ℕ) :
    Monotone (networkHistoryFiltration M V) := by
  intro s t hst
  refine iSup₂_le fun i his ↦ ?_
  exact le_iSup₂_of_le i (lt_of_lt_of_le his hst) le_rfl

@[instance_reducible]
private def historyInvariantMeasurableSpace (M V : ℕ) (t : Fin M) :
    MeasurableSpace (Fin M → Option (Fin V)) where
  MeasurableSet' A :=
    ∀ ω ω' : Fin M → Option (Fin V), (∀ i : Fin M, i < t → ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)
  measurableSet_empty := fun _ _ _ ↦ Iff.rfl
  measurableSet_compl _ hA ω ω' h := not_congr (hA ω ω' h)
  measurableSet_iUnion _ hA ω ω' h := by
    simp only [Set.mem_iUnion]
    exact exists_congr fun n ↦ hA n ω ω' h

private lemma networkHistoryFiltration_le_invariant (M V : ℕ) (t : Fin M) :
    networkHistoryFiltration M V t ≤ historyInvariantMeasurableSpace M V t := by
  refine iSup₂_le fun i hit _ ⟨B, _, hB⟩ ω ω' h ↦ ?_
  subst hB
  change ω i ∈ B ↔ ω' i ∈ B
  rw [h i hit]

private lemma measurableSet_option_singleton {V : ℕ} (x : Option (Fin V)) :
    MeasurableSet ({x} : Set (Option (Fin V))) := by
  cases x with
  | none => exact Option.measurableSet_none
  | some u =>
    rw [← Set.image_singleton]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton u)

private lemma measurableSet_historyCylinder {M V : ℕ} (t : Fin M)
    (ω₀ : Fin M → Option (Fin V)) :
    @MeasurableSet (Fin M → Option (Fin V)) (networkHistoryFiltration M V t)
      {ω | ∀ i : Fin M, i < t → ω i = ω₀ i} := by
  have heq : {ω : Fin M → Option (Fin V) | ∀ i : Fin M, i < t → ω i = ω₀ i} =
      ⋂ i : {i : Fin M // i < t}, (fun ω : Fin M → Option (Fin V) ↦ ω i.1) ⁻¹' {ω₀ i.1} := by
    ext ω
    simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hle :
      MeasurableSpace.comap (fun ω : Fin M → Option (Fin V) ↦ ω i.1) inferInstance ≤
        networkHistoryFiltration M V t :=
    le_iSup₂_of_le i.1 i.2 le_rfl
  exact hle _ ⟨{ω₀ i.1}, measurableSet_option_singleton (ω₀ i.1), rfl⟩

/-- Any real-valued function on `Fin M → Option (Fin V)` depending only on coordinates `i < t`
is measurable with respect to `networkHistoryFiltration M V t`. -/
theorem measurable_of_historyAdapted {M V : ℕ} {t : Fin M}
    {f : (Fin M → Option (Fin V)) → ℝ}
    (hf : ∀ ω ω' : Fin M → Option (Fin V), (∀ i : Fin M, i < t → ω i = ω' i) → f ω = f ω') :
    @Measurable (Fin M → Option (Fin V)) ℝ (networkHistoryFiltration M V t) _ f := by
  classical
  intro s _
  have heq : f ⁻¹' s =
      ⋃ ω₀ ∈ (Finset.univ.filter (fun ω₀ ↦ f ω₀ ∈ s) : Finset (Fin M → Option (Fin V))),
        {ω | ∀ i : Fin M, i < t → ω i = ω₀ i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hω
      exact ⟨ω, hω, fun _ _ ↦ rfl⟩
    · rintro ⟨ω₀, hω₀, hagree⟩
      rwa [hf ω ω₀ hagree]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun ω₀ _ ↦ measurableSet_historyCylinder t ω₀

/-- Any real-valued function on `Fin M → Option (Fin V)` depending only on coordinates `i < t`
is strongly measurable with respect to `networkHistoryFiltration M V t`. -/
theorem stronglyMeasurable_of_historyAdapted {M V : ℕ} {t : Fin M}
    {f : (Fin M → Option (Fin V)) → ℝ}
    (hf : ∀ ω ω' : Fin M → Option (Fin V), (∀ i : Fin M, i < t → ω i = ω' i) → f ω = f ω') :
    @StronglyMeasurable (Fin M → Option (Fin V)) ℝ _ (networkHistoryFiltration M V t) f :=
  (measurable_of_historyAdapted hf).stronglyMeasurable

/-- Network generalized linear model (GLM) vector link function
`Φ(x)_u = ((1 - exp (-∑ v, x v)) / (∑ v, x v)) * x u`. -/
noncomputable def networkGLMLink {V : ℕ} (x : Fin V → ℝ) : Fin V → ℝ :=
  fun u ↦ ((1 - Real.exp (-∑ v : Fin V, x v)) / (∑ v : Fin V, x v)) * x u

/-- Definitional unfolding of `networkGLMLink`. -/
theorem networkGLMLink_def {V : ℕ} (x : Fin V → ℝ) (u : Fin V) :
    networkGLMLink x u = ((1 - Real.exp (-∑ v : Fin V, x v)) / (∑ v : Fin V, x v)) * x u :=
  rfl

@[simp]
theorem networkGLMLink_apply {V : ℕ} (x : Fin V → ℝ) (u : Fin V) :
    networkGLMLink x u = ((1 - Real.exp (-∑ v : Fin V, x v)) / (∑ v : Fin V, x v)) * x u :=
  rfl

/-- Positive scalar scaling identity for `networkGLMLink`. -/
theorem networkGLMLink_smul {V : ℕ} {h : ℝ} (hh : h ≠ 0) (x : Fin V → ℝ) (u : Fin V) :
    networkGLMLink (fun v ↦ h * x v) u =
      ((1 - Real.exp (-h * ∑ v : Fin V, x v)) / (∑ v : Fin V, x v)) * x u := by
  rw [networkGLMLink_def, ← Finset.mul_sum]
  field_simp

/-- Factorization of `networkGLMLink (fun v ↦ h * x v) u` in terms of the scalar link `glmLink`:
`Φ(h x)_u = φ(h * ∑ v, x v) * (x u / ∑ v, x v)` whenever `h ≠ 0`. -/
theorem networkGLMLink_smul_eq_glmLink_mul {V : ℕ} {h : ℝ} (hh : h ≠ 0)
    (x : Fin V → ℝ) (u : Fin V) :
    networkGLMLink (fun v ↦ h * x v) u =
      glmLink (h * ∑ v : Fin V, x v) * (x u / ∑ v : Fin V, x v) := by
  rw [networkGLMLink_smul hh x u, glmLink_apply]
  ring_nf

/-- Expectation under `networkBernoulliMeasure` as a finite trajectory sum. -/
theorem integral_networkBernoulliMeasure {M V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u)
    (F : (Fin M → Option (Fin V)) → ℝ) :
    ∫ ω, F ω ∂(networkBernoulliMeasure hV hh Λ hadapt hpos) =
      ∑ ω : Fin M → Option (Fin V), networkBernoulliTrajProb h Λ ω * F ω := by
  let _ : MeasurableSingletonClass (Option (Fin V)) := ⟨measurableSet_option_singleton⟩
  rw [networkBernoulliMeasure_def, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [networkBernoulliPMF_apply hV hh Λ hadapt hpos ω, smul_eq_mul]

/-- Every function from a finite `Option (Fin V)`-valued trajectory space into a normed additive
commutative group is integrable with respect to any finite measure. -/
theorem integrable_of_optionTrajectory {M V : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure (Fin M → Option (Fin V))) [MeasureTheory.IsFiniteMeasure μ]
    (F : (Fin M → Option (Fin V)) → E) :
    MeasureTheory.Integrable F μ := by
  let _ : MeasurableSingletonClass (Option (Fin V)) := ⟨measurableSet_option_singleton⟩
  let _ : DiscreteMeasurableSpace (Option (Fin V)) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  let _ : DiscreteMeasurableSpace (Fin M → Option (Fin V)) := ⟨fun s ↦ s.toFinite.measurableSet⟩
  exact MeasureTheory.Integrable.of_finite

/-- Spatial-temporal Bernoulli GLM conditional expectation identity: for every step `t : Fin M`
and node `u : Fin V`, `Λ t · u` is measurable with respect to `networkHistoryFiltration M V t`
and the conditional expectation of `nodeIndicator (ω t) u` given `networkHistoryFiltration M V t`
equals `networkGLMLink (fun v ↦ h * Λ t ω v) u` almost surely. -/
theorem condExp_networkBernoulli_eq_link {M V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Option (Fin V)) → Fin V → ℝ)
    (hadapt : ∀ (t : Fin M) (ω ω' : Fin M → Option (Fin V)),
      (∀ i : Fin M, i < t → ω i = ω' i) → Λ t ω = Λ t ω')
    (hpos : ∀ (t : Fin M) (ω : Fin M → Option (Fin V)) (u : Fin V), 0 < Λ t ω u)
    (t : Fin M) (u : Fin V) :
    @Measurable (Fin M → Option (Fin V)) ℝ (networkHistoryFiltration M V t) _
      (fun ω ↦ Λ t ω u) ∧
    MeasureTheory.condExp (networkHistoryFiltration M V t)
      (networkBernoulliMeasure hV hh Λ hadapt hpos)
      (fun ω ↦ nodeIndicator (ω t) u) =ᵐ[networkBernoulliMeasure hV hh Λ hadapt hpos]
      fun ω ↦ networkGLMLink (fun v ↦ h * Λ t ω v) u := by
  have hΛ_meas : @Measurable (Fin M → Option (Fin V)) ℝ (networkHistoryFiltration M V t) _
      (fun ω ↦ Λ t ω u) := by
    refine measurable_of_historyAdapted fun ω ω' hagree ↦ ?_
    rw [hadapt t ω ω' hagree]
  refine ⟨hΛ_meas, ?_⟩
  let P := networkBernoulliMeasure hV hh Λ hadapt hpos
  let f : (Fin M → Option (Fin V)) → ℝ := fun ω ↦ nodeIndicator (ω t) u
  let g : (Fin M → Option (Fin V)) → ℝ := fun ω ↦ networkGLMLink (fun v ↦ h * Λ t ω v) u
  have hg_adapt : ∀ ω ω' : Fin M → Option (Fin V),
      (∀ i : Fin M, i < t → ω i = ω' i) → g ω = g ω' := by
    intro ω ω' hagree
    simp only [g, hadapt t ω ω' hagree]
  have hg_smeas :
      @StronglyMeasurable (Fin M → Option (Fin V)) ℝ _ (networkHistoryFiltration M V t) g :=
    stronglyMeasurable_of_historyAdapted hg_adapt
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq
    (networkHistoryFiltration_le M V t)
    (integrable_of_optionTrajectory P f)
    (fun _ _ _ ↦ (integrable_of_optionTrajectory P g).integrableOn)
    (fun s hs _ ↦ ?_)
    hg_smeas.aestronglyMeasurable).symm
  have hs_amb : MeasurableSet s := networkHistoryFiltration_le M V t s hs
  rw [← MeasureTheory.integral_indicator hs_amb, ← MeasureTheory.integral_indicator hs_amb]
  rw [integral_networkBernoulliMeasure hV hh Λ hadapt hpos,
    integral_networkBernoulliMeasure hV hh Λ hadapt hpos]
  simp_rw [← hybridTrajProb_eq_trajProb h Λ]
  have hs_inv : ∀ ω ω' : Fin M → Option (Fin V),
      (∀ i : Fin M, i < t → ω i = ω' i) → (ω ∈ s ↔ ω' ∈ s) :=
    networkHistoryFiltration_le_invariant M V t s hs
  have hpeel : ∀ (k : ℕ) (hk : k ≤ M), t.1 + 1 ≤ k →
      (∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ k ω * s.indicator g ω) =
        (∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ (t.1 + 1) ω * s.indicator g ω) ∧
      (∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ k ω * s.indicator f ω) =
        (∑ ω : Fin M → Option (Fin V), hybridTrajProb h Λ (t.1 + 1) ω * s.indicator f ω) := by
    intro k hk htk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le htk with heq | hlt
      · rw [heq]
        exact ⟨rfl, rfl⟩
      · have htk' : t.1 + 1 ≤ k := Nat.lt_succ_iff.mp hlt
        have hkM : k < M := hk
        obtain ⟨ih_g, ih_f⟩ := ih hkM.le htk'
        let r : Fin M := ⟨k, hkM⟩
        have htr : t < r := htk'
        have hg_upd : ∀ ω x, s.indicator g (Function.update ω r x) = s.indicator g ω := by
          intro ω x
          have hagree : ∀ i : Fin M, i < t → Function.update ω r x i = ω i := by
            intro i hit
            have hir : i ≠ r := ne_of_lt (lt_trans hit htr)
            simp [hir]
          have hs_eq : Function.update ω r x ∈ s ↔ ω ∈ s := hs_inv _ _ hagree
          have hg_eq : g (Function.update ω r x) = g ω := hg_adapt _ _ hagree
          simp only [Set.indicator]
          split_ifs with h1 h2 h2
          · exact hg_eq
          · exact False.elim (h2 (hs_eq.mp h1))
          · exact False.elim (h1 (hs_eq.mpr h2))
          · rfl
        have hf_upd : ∀ ω x, s.indicator f (Function.update ω r x) = s.indicator f ω := by
          intro ω x
          have hagree : ∀ i : Fin M, i < t → Function.update ω r x i = ω i := by
            intro i hit
            have hir : i ≠ r := ne_of_lt (lt_trans hit htr)
            simp [hir]
          have hs_eq : Function.update ω r x ∈ s ↔ ω ∈ s := hs_inv _ _ hagree
          have htr_ne : t ≠ r := ne_of_lt htr
          have hf_eq : f (Function.update ω r x) = f ω := by simp [f, htr_ne]
          simp only [Set.indicator]
          split_ifs with h1 h2 h2
          · exact hf_eq
          · exact False.elim (h2 (hs_eq.mp h1))
          · exact False.elim (h1 (hs_eq.mpr h2))
          · rfl
        refine ⟨?_, ?_⟩
        · exact (sum_hybridTrajProb_succ_mul hV h Λ hadapt hpos hkM (s.indicator g) hg_upd).trans
            ih_g
        · exact (sum_hybridTrajProb_succ_mul hV h Λ hadapt hpos hkM (s.indicator f) hf_upd).trans
            ih_f
  obtain ⟨hg_peel, hf_peel⟩ := hpeel M le_rfl t.2
  rw [hg_peel, hf_peel]
  let e := (Equiv.funSplitAt t (Option (Fin V))).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  nth_rw 2 [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  let ω₀ : Fin M → Option (Fin V) := e (none, ω')
  have hagree_t : ∀ x : Option (Fin V), ∀ i : Fin M, i < t → e (x, ω') i = ω₀ i := by
    intro x i hit
    have hit_ne : i ≠ t := ne_of_lt hit
    simp [e, ω₀, hit_ne]
  have hsplit_t : ∀ x : Option (Fin V),
      hybridTrajProb h Λ (t.1 + 1) (e (x, ω')) =
        (∏ i ∈ Finset.univ.erase t,
          if i.1 < t.1 then networkBernoulliStepProb h (Λ i ω₀) (ω₀ i) else refStepProb (ω₀ i)) *
        networkBernoulliStepProb h (Λ t ω₀) x := by
    intro x
    rw [hybridTrajProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    have ht_lt : t.1 < t.1 + 1 := Nat.lt_succ_self t.1
    have hxt : e (x, ω') t = x := by simp [e]
    have hLam_t : Λ t (e (x, ω')) = Λ t ω₀ := hadapt t _ _ (hagree_t x)
    simp only [ht_lt, ↓reduceIte, hxt, hLam_t]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hit_ne := Finset.ne_of_mem_erase hi
    have hit_val : i.1 ≠ t.1 := fun hval ↦ hit_ne (Fin.ext hval)
    have hxi : e (x, ω') i = ω₀ i := by simp [e, ω₀, hit_ne]
    by_cases hit_lt : i.1 < t.1
    · have hit_lt1 : i.1 < t.1 + 1 := Nat.lt_succ_of_lt hit_lt
      have hLam_i : Λ i (e (x, ω')) = Λ i ω₀ := by
        refine hadapt i _ _ fun j hji ↦ ?_
        have hjt : j ≠ t := fun hjeq ↦ by
          have h1 : j.1 < i.1 := hji
          have h2 : j.1 = t.1 := Fin.ext_iff.mp hjeq
          omega
        simp [e, ω₀, hjt]
      simp only [hit_lt1, hit_lt, ↓reduceIte, hxi, hLam_i]
    · have hnit_lt1 : ¬(i.1 < t.1 + 1) := by omega
      simp only [hnit_lt1, hit_lt, ↓reduceIte, hxi]
  by_cases hmem : ω₀ ∈ s
  · have hmem_x : ∀ x : Option (Fin V), e (x, ω') ∈ s :=
      fun x ↦ (hs_inv _ _ (hagree_t x)).mpr hmem
    have hg_x : ∀ x : Option (Fin V), s.indicator g (e (x, ω')) = g ω₀ := by
      intro x
      rw [Set.indicator_of_mem (hmem_x x)]
      exact hg_adapt _ _ (hagree_t x)
    have hf_x : ∀ x : Option (Fin V), s.indicator f (e (x, ω')) = nodeIndicator x u := by
      intro x
      rw [Set.indicator_of_mem (hmem_x x)]
      simp [f, e]
    simp_rw [hsplit_t, hg_x, hf_x, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul, sum_networkBernoulliStepProb hV h (hpos t ω₀), one_mul]
    rw [Fintype.sum_option]
    simp only [nodeIndicator_none, mul_zero, zero_add]
    have hsum_u :
        (∑ v : Fin V, networkBernoulliStepProb h (Λ t ω₀) (some v) * nodeIndicator (some v) u) =
          networkBernoulliStepProb h (Λ t ω₀) (some u) := by
      simp only [nodeIndicator_some, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum_u]
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · simp [g, networkGLMLink]
    · simp only [g, networkGLMLink_smul hh_pos.ne', networkBernoulliStepProb_some]
      ring
  · have hnmem_x : ∀ x : Option (Fin V), e (x, ω') ∉ s :=
      fun x hmem' ↦ hmem ((hs_inv _ _ (hagree_t x)).mp hmem')
    have hg_x : ∀ x : Option (Fin V), s.indicator g (e (x, ω')) = 0 :=
      fun x ↦ Set.indicator_of_notMem (hnmem_x x) g
    have hf_x : ∀ x : Option (Fin V), s.indicator f (e (x, ω')) = 0 :=
      fun x ↦ Set.indicator_of_notMem (hnmem_x x) f
    simp [hg_x, hf_x]

end BernoulliNetwork

end Papers.arxiv_2411_02694
