module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Decentralized Neural
   Networks for Robust and Scalable Eigenvalue Computation", arXiv:2409.06746 (v2),
   https://arxiv.org/abs/2409.06746. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06746.ErrorAnalysis
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Infinite-Product Bernoulli Link Failures & Conditional Expectation (`arXiv:2409.06746v2`, §4.4)

This module formalizes the stochastic link-failure probability model, history filtration, adapted
consensus process, and conditional/total expectation identities (`lines 347–365`) from Section 4.4
of Ronald Katende, *"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v2`).

All probabilistic constructions reuse canonical `Mathlib` and `PaperLib` carriers:
- `ProbabilityTheory.bernoulliProdMeasure` / `Measure.infinitePi`
  (`PaperLib.Probability.Percolation.BernoulliProduct`);
- `MeasureTheory.Filtration`, `MeasureTheory.StronglyAdapted`, and `MeasureTheory.condExp`
  (`Mathlib.Probability.*`).

## Main declarations

- **Bernoulli link-failure probability space & filtration (`lines 347–360`)**:
  - `EdgeFailureSpace`, `linkFailureMeasure`, `instIsProbabilityMeasure_linkFailureMeasure`:
    sample space `(ℕ × Sym2 V) → Bool` equipped with `ProbabilityTheory.bernoulliProdMeasure`.
  - `pastEdgeIndices`, `stepEdgeIndices`, `pastFiltration`, `stepSigma`,
    `indep_stepSigma_pastFiltration`: canonical past history filtration $\mathcal{F}_k$ and
    independence of round-`k` link realizations from $\mathcal{F}_k$.
  - `randomActiveGraph`, `randomLaplacianWeightMatrix`,
    `randomLaplacianWeightMatrix_mem_doublyStochastic`: random active graph $\mathcal{G}_k(\omega)$
    and doubly stochastic Laplacian communication weights under link failures.
- **Adapted process, conditional expectation (`eq. 361`), and Bochner expectation (`eq. 364`)**:
  - `randomConsensusProcess`, `stronglyAdapted_randomConsensusProcess`.
  - `expectedStepWeightMatrix`, `expectedStepWeightMatrix_mem_doublyStochastic`.
  - `condExp_randomConsensusProcess_succ`, `timeVaryingConsensusIterate`,
    `integral_randomConsensusProcess_succ`, `integral_randomConsensusProcess_eq_timeVarying`.

## Source correspondence

Corresponds to `Distributed_NN_Eigen_Paper.tex`
(`arXiv:2409.06746v2`):
- §4.4 (`lines 347–364`): random graphs $\mathcal{G}_t$, adapted doubly stochastic weights $W_t$,
  conditional expectation $\mathbb{E}[\boldsymbol{\lambda}^{(k+1)} \mid \mathcal{F}_k]$ (`eq. 361`),
  and expected state recurrence $\mathbb{E}[\boldsymbol{\lambda}^{(k+1)}]$ (`eq. 364`).
-/

public section

namespace Papers.arxiv_2409_06746

open Matrix SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Infinite-Product Bernoulli Link-Failure Space & Conditional Expectation
(`lines 347–364`) -/

section BernoulliProbabilitySpace

/-- Sample space of time-indexed undirected link states on `V`:
`ω (k, s(u, v)) = true` iff link `{u, v}` survives (does not fail) at iteration `k`. -/
abbrev EdgeFailureSpace (V : Type*) := (ℕ × Sym2 V) → Bool

/-- Product Bernoulli probability measure on `EdgeFailureSpace V` with survival probability
`q k e ∈ [0, 1]` (equivalently link-failure probability `1 - q k e`). -/
noncomputable def linkFailureMeasure {V : Type*} (q : ℕ → Sym2 V → unitInterval) :
    Measure (EdgeFailureSpace V) :=
  ProbabilityTheory.bernoulliProdMeasure (fun p : ℕ × Sym2 V ↦ q p.1 p.2)

/-- Definitional expansion of `linkFailureMeasure`. -/
theorem linkFailureMeasure_def {V : Type*} (q : ℕ → Sym2 V → unitInterval) :
    linkFailureMeasure q =
      ProbabilityTheory.bernoulliProdMeasure (fun p : ℕ × Sym2 V ↦ q p.1 p.2) := by
  rfl

/-- Every `linkFailureMeasure q` is a probability measure. -/
noncomputable scoped instance instIsProbabilityMeasure_linkFailureMeasure {V : Type*}
    (q : ℕ → Sym2 V → unitInterval) : IsProbabilityMeasure (linkFailureMeasure q) := by
  rw [linkFailureMeasure_def]
  infer_instance

/-- Coordinate index set of all link events strictly prior to step `k`: `{p | p.1 < k}`. -/
def pastEdgeIndices (V : Type*) (k : ℕ) : Set (ℕ × Sym2 V) :=
  {p | p.1 < k}

/-- Coordinate index set of all link events at step `k`: `{p | p.1 = k}`. -/
def stepEdgeIndices (V : Type*) (k : ℕ) : Set (ℕ × Sym2 V) :=
  {p | p.1 = k}

/-- Past link events (`< k`) and step-`k` link events (`= k`) are disjoint index subsets. -/
theorem disjoint_pastEdgeIndices_stepEdgeIndices (V : Type*) (k : ℕ) :
    Disjoint (pastEdgeIndices V k) (stepEdgeIndices V k) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ ne_of_lt hx hy

/-- Canonical past-history filtration $\mathcal{F}_k$ generated by link states in rounds `< k`. -/
def pastFiltration (V : Type*) :
    MeasureTheory.Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (EdgeFailureSpace V)) where
  seq k := MeasurableSpace.comap (pastEdgeIndices V k).domRestrict MeasurableSpace.pi
  mono' i j hij := by
    let incl : pastEdgeIndices V i → pastEdgeIndices V j :=
      fun p ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 hij⟩
    have hm1 : Measurable (fun z : pastEdgeIndices V j → Bool ↦ fun p ↦ z (incl p)) :=
      Measurable.of_eval fun p ↦ measurable_pi_apply (incl p)
    have hm2 :
        Measurable[MeasurableSpace.comap (pastEdgeIndices V j).domRestrict MeasurableSpace.pi]
          ((pastEdgeIndices V j).domRestrict :
            EdgeFailureSpace V → (pastEdgeIndices V j → Bool)) :=
      comap_measurable _
    have hm :
        Measurable[MeasurableSpace.comap (pastEdgeIndices V j).domRestrict MeasurableSpace.pi]
          ((pastEdgeIndices V i).domRestrict :
            EdgeFailureSpace V → (pastEdgeIndices V i → Bool)) :=
      hm1.comp hm2
    exact hm.comap_le
  le' k :=
    (Measurable.of_eval fun p : pastEdgeIndices V k ↦ measurable_pi_apply p.1).comap_le

/-- Sub-$\sigma$-algebra generated by the round-`k` link-failure realizations. -/
@[instance_reducible]
def stepSigma (V : Type*) (k : ℕ) : MeasurableSpace (EdgeFailureSpace V) :=
  MeasurableSpace.comap (stepEdgeIndices V k).domRestrict MeasurableSpace.pi

/-- `stepSigma V k` is a sub-$\sigma$-algebra of the product $\sigma$-algebra. -/
theorem stepSigma_le (V : Type*) (k : ℕ) :
    stepSigma V k ≤ (MeasurableSpace.pi : MeasurableSpace (EdgeFailureSpace V)) :=
  (Measurable.of_eval fun p : stepEdgeIndices V k ↦ measurable_pi_apply p.1).comap_le

/-- Round-`k` link realizations are measurable with respect to `pastFiltration V (k + 1)`. -/
theorem stepSigma_le_pastFiltration_succ (V : Type*) (k : ℕ) :
    stepSigma V k ≤ pastFiltration V (k + 1) := by
  let incl : stepEdgeIndices V k → pastEdgeIndices V (k + 1) :=
    fun p ↦ ⟨p.1, Nat.lt_succ_iff.mpr p.2.le⟩
  have hm1 : Measurable (fun z : pastEdgeIndices V (k + 1) → Bool ↦ fun p ↦ z (incl p)) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (incl p)
  have hm2 : Measurable[pastFiltration V (k + 1)] (pastEdgeIndices V (k + 1)).domRestrict :=
    comap_measurable _
  have hm : Measurable[pastFiltration V (k + 1)] (stepEdgeIndices V k).domRestrict :=
    hm1.comp hm2
  exact hm.comap_le

/-- Evaluating coordinate `ω (k, e)` is measurable with respect to `stepSigma V k`. -/
theorem measurable_eval_stepSigma {V : Type*} (k : ℕ) (e : Sym2 V) :
    Measurable[stepSigma V k] (fun ω : EdgeFailureSpace V ↦ ω (k, e)) := by
  have hk : (k, e) ∈ stepEdgeIndices V k := rfl
  have hm1 :
      Measurable (fun z : stepEdgeIndices V k → Bool ↦ z (⟨(k, e), hk⟩ : stepEdgeIndices V k)) :=
    measurable_pi_apply (⟨(k, e), hk⟩ : stepEdgeIndices V k)
  exact hm1.comp (comap_measurable _)

/-- Under `linkFailureMeasure q`, the step-`k` $\sigma$-algebra `stepSigma V k` and the past history
$\mathcal{F}_k$ (`pastFiltration V k`) are independent (`lines 348, 360`). -/
theorem indep_stepSigma_pastFiltration {V : Type*} (q : ℕ → Sym2 V → unitInterval) (k : ℕ) :
    ProbabilityTheory.Indep (stepSigma V k) (pastFiltration V k) (linkFailureMeasure q) :=
  ProbabilityTheory.indep_comap_domRestrict_bernoulliProdMeasure (fun p : ℕ × Sym2 V ↦ q p.1 p.2)
    (Disjoint.symm (disjoint_pastEdgeIndices_stepEdgeIndices V k))

/-- Real-valued marginal probability that link `e` is active (`ω (k, e) = true`) at time `k`. -/
theorem linkFailureMeasure_real_eval_true {V : Type*} (q : ℕ → Sym2 V → unitInterval)
    (k : ℕ) (e : Sym2 V) :
    (linkFailureMeasure q).real {ω : EdgeFailureSpace V | ω (k, e) = true} = (q k e : ℝ) := by
  rw [linkFailureMeasure_def]
  exact ProbabilityTheory.bernoulliProdMeasure_real_eval_true
    (fun p : ℕ × Sym2 V ↦ q p.1 p.2) (k, e)

/-- Integral of an indicator weight `if ω (k, e) then c else 0` under `linkFailureMeasure q`
equals `(q k e : ℝ) * c`. -/
theorem integral_ite_eval_linkFailureMeasure {V : Type*} (q : ℕ → Sym2 V → unitInterval)
    (k : ℕ) (e : Sym2 V) (c : ℝ) :
    ∫ ω : EdgeFailureSpace V, (if ω (k, e) = true then c else 0) ∂linkFailureMeasure q =
      (q k e : ℝ) * c := by
  let S : Set (EdgeFailureSpace V) := {ω | ω (k, e) = true}
  have hS : MeasurableSet S :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (k, e))
  have hind : (fun ω : EdgeFailureSpace V ↦ if ω (k, e) = true then c else 0) =
      S.indicator (fun _ ↦ c) := by
    ext ω
    simp [S, Set.indicator]
  rw [hind, integral_indicator_const c hS, smul_eq_mul, linkFailureMeasure_real_eval_true]

/-- Random active communication graph $\mathcal{G}_k(\omega)$ obtained by retaining edges of
`G k` that succeed (`ω (k, s(u, v)) = true`) at iteration `k` (`line 348`). -/
def randomActiveGraph {V : Type*} (G : TimeVaryingGraph V) (k : ℕ)
    (ω : EdgeFailureSpace V) : SimpleGraph V where
  Adj u v := (G k).Adj u v ∧ ω (k, s(u, v)) = true
  symm := ⟨fun _ _ h ↦ ⟨((G k).adj_comm _ _).mp h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ (G k).irrefl h.1⟩

/-- Adjacency characterization of `randomActiveGraph`. -/
@[simp, grind =]
theorem randomActiveGraph_adj_iff {V : Type*} (G : TimeVaryingGraph V) (k : ℕ)
    (ω : EdgeFailureSpace V) (u v : V) :
    (randomActiveGraph G k ω).Adj u v ↔ (G k).Adj u v ∧ ω (k, s(u, v)) = true := by
  rfl

/-- `randomActiveGraph G k ω` is a subgraph of `G k`. -/
theorem randomActiveGraph_le {V : Type*} (G : TimeVaryingGraph V) (k : ℕ)
    (ω : EdgeFailureSpace V) :
    randomActiveGraph G k ω ≤ G k :=
  fun _ _ h ↦ h.1

/-- Decidable adjacency relation for `randomActiveGraph G k ω`. -/
local instance instDecidableRelRandomActiveGraph {V : Type*} (G : TimeVaryingGraph V)
    [∀ t, DecidableRel (G t).Adj] (k : ℕ) (ω : EdgeFailureSpace V) :
    DecidableRel (randomActiveGraph G k ω).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((G k).Adj u v ∧ ω (k, s(u, v)) = true))

/-- Random Laplacian communication weight matrix at step `k` on `randomActiveGraph G k ω`. -/
def randomLaplacianWeightMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : TimeVaryingGraph V) [∀ t, DecidableRel (G t).Adj] (α : ℝ)
    (k : ℕ) (ω : EdgeFailureSpace V) : Matrix V V ℝ :=
  laplacianWeightMatrix (randomActiveGraph G k ω) α

/-- Symmetry of `randomLaplacianWeightMatrix`. -/
theorem isSymm_randomLaplacianWeightMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : TimeVaryingGraph V) [∀ t, DecidableRel (G t).Adj] (α : ℝ)
    (k : ℕ) (ω : EdgeFailureSpace V) :
    (randomLaplacianWeightMatrix G α k ω).IsSymm :=
  isSymm_laplacianWeightMatrix (randomActiveGraph G k ω) α

/-- Entrywise explicit formula for `randomLaplacianWeightMatrix` in terms of `ω (k, s(i, j))`. -/
theorem randomLaplacianWeightMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : TimeVaryingGraph V) [∀ t, DecidableRel (G t).Adj] (α : ℝ)
    (k : ℕ) (ω : EdgeFailureSpace V) (i j : V) :
    randomLaplacianWeightMatrix G α k ω i j =
      if i = j then
        1 - α * ∑ l : V, if (G k).Adj i l ∧ ω (k, s(i, l)) = true then (1 : ℝ) else 0
      else if (G k).Adj i j ∧ ω (k, s(i, j)) = true then α else 0 := by
  have hdeg :
      ((randomActiveGraph G k ω).degree i : ℝ) =
        ∑ l : V, if (G k).Adj i l ∧ ω (k, s(i, l)) = true then (1 : ℝ) else 0 := by
    rw [SimpleGraph.degree_eq_sum_if_adj (G := randomActiveGraph G k ω) (R := ℝ)]
    rfl
  change laplacianWeightMatrix (randomActiveGraph G k ω) α i j = _
  rw [laplacianWeightMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, hdeg]
  · simp only [hij, ↓reduceIte, zero_sub, mul_neg, sub_neg_eq_add, zero_add]
    split_ifs with h <;> simp_all

/-- Entrywise measurability of `randomLaplacianWeightMatrix G α k` wrt `stepSigma V k`. -/
theorem measurable_randomLaplacianWeightMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : TimeVaryingGraph V) [∀ t, DecidableRel (G t).Adj] (α : ℝ)
    (k : ℕ) (i j : V) :
    Measurable[stepSigma V k] (fun ω ↦ randomLaplacianWeightMatrix G α k ω i j) := by
  simp_rw [randomLaplacianWeightMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ ?_))
    by_cases hadj : (G k).Adj i l
    · have heq :
          (fun ω : EdgeFailureSpace V ↦
            if (G k).Adj i l ∧ ω (k, s(i, l)) = true then (1 : ℝ) else 0) =
            fun ω ↦ if ω (k, s(i, l)) = true then (1 : ℝ) else 0 := by
        ext ω
        simp [hadj]
      rw [heq]
      exact Measurable.ite ((measurableSet_singleton true).preimage (measurable_eval_stepSigma k _))
        measurable_const measurable_const
    · have heq :
          (fun ω : EdgeFailureSpace V ↦
            if (G k).Adj i l ∧ ω (k, s(i, l)) = true then (1 : ℝ) else 0) = fun _ ↦ 0 := by
        ext ω
        simp [hadj]
      rw [heq]
      exact measurable_const
  · simp only [hij, ↓reduceIte]
    by_cases hadj : (G k).Adj i j
    · have heq :
          (fun ω : EdgeFailureSpace V ↦
            if (G k).Adj i j ∧ ω (k, s(i, j)) = true then α else 0) =
            fun ω ↦ if ω (k, s(i, j)) = true then α else 0 := by
        ext ω
        simp [hadj]
      rw [heq]
      exact Measurable.ite ((measurableSet_singleton true).preimage (measurable_eval_stepSigma k _))
        measurable_const measurable_const
    · have heq :
          (fun ω : EdgeFailureSpace V ↦
            if (G k).Adj i j ∧ ω (k, s(i, j)) = true then α else 0) = fun _ ↦ 0 := by
        ext ω
        simp [hadj]
      rw [heq]
      exact measurable_const

/-- For every realization `ω`, `randomLaplacianWeightMatrix G α k ω ∈ doublyStochastic ℝ V`
whenever `0 ≤ α` and `∀ i, α * ((G k).degree i : ℝ) ≤ 1` (`line 352`). -/
theorem randomLaplacianWeightMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (G : TimeVaryingGraph V) [∀ t, DecidableRel (G t).Adj] {α : ℝ} (hα_nn : 0 ≤ α)
    {k : ℕ} (hα_deg : ∀ i : V, α * ((G k).degree i : ℝ) ≤ 1) (ω : EdgeFailureSpace V) :
    randomLaplacianWeightMatrix G α k ω ∈ doublyStochastic ℝ V := by
  refine laplacianWeightMatrix_mem_doublyStochastic (randomActiveGraph G k ω) hα_nn fun i ↦ ?_
  have hdeg_le : (randomActiveGraph G k ω).degree i ≤ (G k).degree i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun v hv ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact hv.1
  have hcast : ((randomActiveGraph G k ω).degree i : ℝ) ≤ ((G k).degree i : ℝ) := by
    exact_mod_cast hdeg_le
  exact (mul_le_mul_of_nonneg_left hcast hα_nn).trans (hα_deg i)

/-- Stochastic consensus process $\boldsymbol{\lambda}^{(k)}(\omega)$ on `EdgeFailureSpace V`
evolving under random weight matrices `W k ω` (`line 358`):
$$\boldsymbol{\lambda}^{(k+1)}(\omega) =
  \mathbf{W}_k(\omega)\boldsymbol{\lambda}^{(k)}(\omega) + \mathbf{f}.$$ -/
def randomConsensusProcess {V : Type*} [Fintype V]
    (W : ℕ → EdgeFailureSpace V → Matrix V V ℝ) (f lam₀ : V → ℝ) :
    ℕ → EdgeFailureSpace V → V → ℝ
  | 0, _ => lam₀
  | k + 1, ω => matrixConsensusStep (W k ω) f (randomConsensusProcess W f lam₀ k ω)

/-- Base case $k = 0$ of `randomConsensusProcess`. -/
@[simp, grind =]
theorem randomConsensusProcess_zero {V : Type*} [Fintype V]
    (W : ℕ → EdgeFailureSpace V → Matrix V V ℝ) (f lam₀ : V → ℝ) (ω : EdgeFailureSpace V) :
    randomConsensusProcess W f lam₀ 0 ω = lam₀ := by
  rfl

/-- Successor step $k + 1$ of `randomConsensusProcess`. -/
@[simp, grind =]
theorem randomConsensusProcess_succ {V : Type*} [Fintype V]
    (W : ℕ → EdgeFailureSpace V → Matrix V V ℝ) (f lam₀ : V → ℝ)
    (k : ℕ) (ω : EdgeFailureSpace V) :
    randomConsensusProcess W f lam₀ (k + 1) ω =
      W k ω *ᵥ randomConsensusProcess W f lam₀ k ω + f := by
  rw [randomConsensusProcess, matrixConsensusStep_def]

/-- `randomConsensusProcess` is adapted (`MeasureTheory.StronglyAdapted`) to `pastFiltration V`
whenever `W k` is `stepSigma V k`-measurable (`line 352`). -/
theorem stronglyAdapted_randomConsensusProcess {V : Type*} [Fintype V]
    {W : ℕ → EdgeFailureSpace V → Matrix V V ℝ}
    (hW_meas : ∀ k i j, Measurable[stepSigma V k] (fun ω ↦ W k ω i j))
    (f lam₀ : V → ℝ) :
    MeasureTheory.StronglyAdapted (pastFiltration V) (randomConsensusProcess W f lam₀) := by
  have hcoord : ∀ k : ℕ, ∀ i : V,
      Measurable[pastFiltration V k] (fun ω ↦ randomConsensusProcess W f lam₀ k ω i) := by
    intro k
    induction k with
    | zero =>
      intro i
      exact measurable_const
    | succ k ih =>
      intro i
      simp only [randomConsensusProcess_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
      let _ : MeasurableSpace (EdgeFailureSpace V) := pastFiltration V (k + 1)
      refine Measurable.add (Finset.measurable_sum _ fun j _ ↦ ?_) measurable_const
      have hw : Measurable[pastFiltration V (k + 1)] (fun ω ↦ W k ω i j) :=
        (hW_meas k i j).mono (stepSigma_le_pastFiltration_succ V k) le_rfl
      have hx : Measurable[pastFiltration V (k + 1)]
          (fun ω ↦ randomConsensusProcess W f lam₀ k ω j) :=
        (ih j).mono ((pastFiltration V).mono (Nat.le_succ k)) le_rfl
      exact hw.mul hx
  intro k
  exact (@Measurable.of_eval (EdgeFailureSpace V) V _ (pastFiltration V k)
    (fun _ ↦ inferInstance) _ (hcoord k)).stronglyMeasurable

/-- Expected step-`k` weight matrix $\overline{\mathbf{W}}_k = \mathbb{E}[\mathbf{W}_k]$ under
probability measure `μ` on `EdgeFailureSpace V` (`line 362`). -/
noncomputable def expectedStepWeightMatrix {V : Type*}
    (μ : Measure (EdgeFailureSpace V)) (W : ℕ → EdgeFailureSpace V → Matrix V V ℝ) (k : ℕ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∫ ω, W k ω i j ∂μ

/-- Entrywise evaluation of `expectedStepWeightMatrix`. -/
@[simp, grind =]
theorem expectedStepWeightMatrix_apply {V : Type*}
    (μ : Measure (EdgeFailureSpace V)) (W : ℕ → EdgeFailureSpace V → Matrix V V ℝ)
    (k : ℕ) (i j : V) :
    expectedStepWeightMatrix μ W k i j = ∫ ω, W k ω i j ∂μ := by
  rfl

/-- **Convexity of Doubly Stochastic Weight Matrices under Bochner Expectation (`line 362`)**:
If `W k ω ∈ doublyStochastic ℝ V` for every realization `ω` and each entry is `μ`-integrable
under probability measure `μ`, then `expectedStepWeightMatrix μ W k ∈ doublyStochastic ℝ V`. -/
theorem expectedStepWeightMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {μ : Measure (EdgeFailureSpace V)} [IsProbabilityMeasure μ]
    {W : ℕ → EdgeFailureSpace V → Matrix V V ℝ} {k : ℕ}
    (hW_ds : ∀ ω : EdgeFailureSpace V, W k ω ∈ doublyStochastic ℝ V)
    (hW_int : ∀ i j : V, Integrable (fun ω ↦ W k ω i j) μ) :
    expectedStepWeightMatrix μ W k ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [expectedStepWeightMatrix_apply]
    exact integral_nonneg fun ω ↦ nonneg_of_mem_doublyStochastic (hW_ds ω)
  · simp_rw [expectedStepWeightMatrix_apply]
    rw [← integral_finsetSum _ fun j _ ↦ hW_int i j]
    have hsum1 : (fun ω : EdgeFailureSpace V ↦ ∑ j : V, W k ω i j) = fun _ ↦ (1 : ℝ) := by
      ext ω
      exact sum_row_of_mem_doublyStochastic (hW_ds ω) i
    rw [hsum1, integral_const, smul_eq_mul, probReal_univ, mul_one]
  · simp_rw [expectedStepWeightMatrix_apply]
    rw [← integral_finsetSum _ fun i _ ↦ hW_int i j]
    have hsum1 : (fun ω : EdgeFailureSpace V ↦ ∑ i : V, W k ω i j) = fun _ ↦ (1 : ℝ) := by
      ext ω
      exact sum_col_of_mem_doublyStochastic (hW_ds ω) j
    rw [hsum1, integral_const, smul_eq_mul, probReal_univ, mul_one]

/-- Helper: uniform `[0, 1]` entrywise bound of doubly stochastic random matrices implies
integrability of all entries and of every iterate of `randomConsensusProcess`. -/
private lemma integrable_of_stepSigma_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {μ : Measure (EdgeFailureSpace V)} [IsProbabilityMeasure μ]
    {W : ℕ → EdgeFailureSpace V → Matrix V V ℝ}
    (hW_meas : ∀ k i j, Measurable[stepSigma V k] (fun ω ↦ W k ω i j))
    (hW_ds : ∀ k ω, W k ω ∈ doublyStochastic ℝ V)
    (f lam₀ : V → ℝ) :
    (∀ k i j, Integrable (fun ω ↦ W k ω i j) μ) ∧
    (∀ k, Integrable (randomConsensusProcess W f lam₀ k) μ) := by
  have hW_abs : ∀ k ω i j, |W k ω i j| ≤ 1 := fun k ω i j ↦ by
    have hnn := nonneg_of_mem_doublyStochastic (hW_ds k ω) (i := i) (j := j)
    have hle : W k ω i j ≤ ∑ l : V, W k ω i l :=
      Finset.single_le_sum (fun l _ ↦ nonneg_of_mem_doublyStochastic (hW_ds k ω) (i := i) (j := l))
        (Finset.mem_univ j)
    rw [sum_row_of_mem_doublyStochastic (hW_ds k ω) i] at hle
    rwa [abs_of_nonneg hnn]
  have hW_int : ∀ k i j, Integrable (fun ω ↦ W k ω i j) μ := fun k i j ↦ by
    have hm : Measurable (fun ω ↦ W k ω i j) := (hW_meas k i j).mono (stepSigma_le V k) le_rfl
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using hW_abs k ω i j)
  have hadapt := stronglyAdapted_randomConsensusProcess hW_meas f lam₀
  let B₀ : ℝ := ‖lam₀‖
  let Bf : ℝ := ‖f‖
  have hX_bdd : ∀ k ω, ‖randomConsensusProcess W f lam₀ k ω‖ ≤ B₀ + (k : ℝ) * Bf := by
    intro k
    induction k with
    | zero =>
      intro ω
      simp [B₀]
    | succ k ih =>
      intro ω
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [randomConsensusProcess_succ, Pi.add_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
      have htri : |∑ j : V, W k ω i j * randomConsensusProcess W f lam₀ k ω j + f i| ≤
          |∑ j : V, W k ω i j * randomConsensusProcess W f lam₀ k ω j| + |f i| :=
        abs_add_le _ _
      have hmulVec : |∑ j : V, W k ω i j * randomConsensusProcess W f lam₀ k ω j| ≤
          B₀ + (k : ℝ) * Bf := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : V, |W k ω i j * randomConsensusProcess W f lam₀ k ω j|
            = ∑ j : V, W k ω i j * |randomConsensusProcess W f lam₀ k ω j| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic (hW_ds k ω))]
          _ ≤ ∑ j : V, W k ω i j * (B₀ + (k : ℝ) * Bf) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (nonneg_of_mem_doublyStochastic (hW_ds k ω))
              simpa [Real.norm_eq_abs] using
                (norm_le_pi_norm (randomConsensusProcess W f lam₀ k ω) j).trans (ih ω)
          _ = (∑ j : V, W k ω i j) * (B₀ + (k : ℝ) * Bf) := (Finset.sum_mul _ _ _).symm
          _ = B₀ + (k : ℝ) * Bf := by
              rw [sum_row_of_mem_doublyStochastic (hW_ds k ω) i, one_mul]
      have hfi : |f i| ≤ Bf := by simpa [Bf, Real.norm_eq_abs] using norm_le_pi_norm f i
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have hX_int : ∀ k, Integrable (randomConsensusProcess W f lam₀ k) μ := fun k ↦
    Integrable.of_bound ((hadapt k).mono (pastFiltration V |>.le k)).aestronglyMeasurable
      (B₀ + (k : ℝ) * Bf) (ae_of_all _ (hX_bdd k))
  exact ⟨hW_int, hX_int⟩

/-- **Conditional Expectation Step Identity (`§4.4 eq. 361`)**:
For any round-`k` independent doubly stochastic random weight matrix `W k ω` under
`μ = linkFailureMeasure q`, the conditional expectation given the past history $\mathcal{F}_k$
equals the expected weight matrix applied to the current iterate plus `f`:
$$\mathbb{E}\left[\boldsymbol{\lambda}^{(k+1)} \mid \mathcal{F}_k\right] =
  \overline{\mathbf{W}}_k \boldsymbol{\lambda}^{(k)} + \mathbf{f} \quad \text{a.s.}$$ -/
theorem condExp_randomConsensusProcess_succ {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ → Sym2 V → unitInterval)
    {W : ℕ → EdgeFailureSpace V → Matrix V V ℝ}
    (hW_meas : ∀ k i j, Measurable[stepSigma V k] (fun ω ↦ W k ω i j))
    (hW_ds : ∀ k ω, W k ω ∈ doublyStochastic ℝ V)
    (f lam₀ : V → ℝ) (k : ℕ) :
    (linkFailureMeasure q)[randomConsensusProcess W f lam₀ (k + 1) | pastFiltration V k] =ᵐ[
      linkFailureMeasure q]
      fun ω ↦ matrixConsensusStep (expectedStepWeightMatrix (linkFailureMeasure q) W k) f
        (randomConsensusProcess W f lam₀ k ω) := by
  let μ := linkFailureMeasure q
  obtain ⟨hW_int, hX_int⟩ := integrable_of_stepSigma_doublyStochastic
    (μ := μ) hW_meas hW_ds f lam₀
  have hadapt := stronglyAdapted_randomConsensusProcess hW_meas f lam₀
  have hcomp_coord : ∀ i : V,
      (fun ω ↦ μ[randomConsensusProcess W f lam₀ (k + 1) | pastFiltration V k] ω i) =ᵐ[μ]
        fun ω ↦ matrixConsensusStep (expectedStepWeightMatrix μ W k) f
          (randomConsensusProcess W f lam₀ k ω) i := by
    intro i
    let proj_i : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
    have hcomm := proj_i.comp_condExp_comm (m := pastFiltration V k) (hX_int (k + 1))
    have hX_coord : ∀ j : V, Integrable (fun ω ↦ randomConsensusProcess W f lam₀ k ω j) μ :=
      fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).integrable_comp
        (hX_int k)
    have hprod_int : ∀ j : V,
        Integrable (fun ω ↦ W k ω i j * randomConsensusProcess W f lam₀ k ω j) μ := fun j ↦ by
      have hm_w : AEStronglyMeasurable (fun ω ↦ W k ω i j) μ :=
        ((hW_meas k i j).mono (stepSigma_le V k) le_rfl).aestronglyMeasurable
      exact (hX_coord j).bdd_mul hm_w (ae_of_all _ fun ω ↦ by
        have hnn := nonneg_of_mem_doublyStochastic (hW_ds k ω) (i := i) (j := j)
        have hle : W k ω i j ≤ ∑ l : V, W k ω i l :=
          Finset.single_le_sum (fun l _ ↦
            nonneg_of_mem_doublyStochastic (hW_ds k ω) (i := i) (j := l)) (Finset.mem_univ j)
        rw [sum_row_of_mem_doublyStochastic (hW_ds k ω) i] at hle
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hle)
    have hsum_int :
        Integrable (∑ j : V, fun ω ↦ W k ω i j * randomConsensusProcess W f lam₀ k ω j) μ :=
      integrable_finsetSum' _ fun j _ ↦ hprod_int j
    have hsplit :
        (proj_i ∘ randomConsensusProcess W f lam₀ (k + 1)) =
          (∑ j : V, fun ω ↦ W k ω i j * randomConsensusProcess W f lam₀ k ω j) +
            fun _ ↦ f i := by
      ext ω
      simp [proj_i, randomConsensusProcess_succ, Matrix.mulVec, dotProduct, Finset.sum_apply]
    have hadd := condExp_add hsum_int (integrable_const (f i)) (pastFiltration V k)
    have hsum := condExp_finsetSum (s := Finset.univ) (fun j _ ↦ hprod_int j) (pastFiltration V k)
    have hconst := condExp_const (μ := μ) ((pastFiltration V).le k) (f i)
    have hterm : ∀ j : V,
        μ[fun ω ↦ W k ω i j * randomConsensusProcess W f lam₀ k ω j | pastFiltration V k] =ᵐ[μ]
          fun ω ↦ expectedStepWeightMatrix μ W k i j * randomConsensusProcess W f lam₀ k ω j := by
      intro j
      have hproj_j : Continuous
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).continuous
      have hXj_sm : StronglyMeasurable[pastFiltration V k]
          (fun ω ↦ randomConsensusProcess W f lam₀ k ω j) :=
        hproj_j.comp_stronglyMeasurable (hadapt k)
      have hpi_mul :
          ((fun ω ↦ W k ω i j) * fun ω ↦ randomConsensusProcess W f lam₀ k ω j) =
            fun ω ↦ W k ω i j * randomConsensusProcess W f lam₀ k ω j := rfl
      have hpull :
          μ[fun ω ↦ W k ω i j * randomConsensusProcess W f lam₀ k ω j | pastFiltration V k] =ᵐ[μ]
            μ[fun ω ↦ W k ω i j | pastFiltration V k] *
              fun ω ↦ randomConsensusProcess W f lam₀ k ω j := by
        rw [← hpi_mul]
        exact MeasureTheory.condExp_mul_of_stronglyMeasurable_right hXj_sm (hprod_int j)
          (hW_int k i j)
      have hindep :
          μ[fun ω ↦ W k ω i j | pastFiltration V k] =ᵐ[μ]
            fun _ ↦ expectedStepWeightMatrix μ W k i j := by
        have hcond := condExp_indep_eq (stepSigma_le V k) ((pastFiltration V).le k)
          (hW_meas k i j).stronglyMeasurable (indep_stepSigma_pastFiltration q k)
        simpa [expectedStepWeightMatrix_apply] using hcond
      filter_upwards [hpull, hindep] with ω hp hi_ind
      rw [hp, Pi.mul_apply, hi_ind]
    have hterm_all := Filter.eventually_all.mpr hterm
    filter_upwards [hcomm, hadd, hsum, hterm_all] with ω hc ha hs ht
    have h1 : μ[randomConsensusProcess W f lam₀ (k + 1) | pastFiltration V k] ω i =
        μ[proj_i ∘ randomConsensusProcess W f lam₀ (k + 1) | pastFiltration V k] ω := hc
    rw [h1, hsplit, ha, Pi.add_apply, hconst, hs, Finset.sum_apply]
    simp only [matrixConsensusStep_apply, Matrix.mulVec, dotProduct, expectedStepWeightMatrix_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ ht j
  filter_upwards [Filter.eventually_all.mpr hcomp_coord] with ω hω
  exact funext hω

/-- Deterministic time-varying consensus trajectory $\bar{\boldsymbol{\lambda}}^{(k)}$ evolving
under deterministic weight matrices `W k` (`line 364`):
$$\bar{\boldsymbol{\lambda}}^{(k+1)} =
  \mathbf{W}_k \bar{\boldsymbol{\lambda}}^{(k)} + \mathbf{f}.$$ -/
def timeVaryingConsensusIterate {V : Type*} [Fintype V] (W : ℕ → Matrix V V ℝ) (f lam₀ : V → ℝ) :
    ℕ → V → ℝ
  | 0 => lam₀
  | k + 1 => matrixConsensusStep (W k) f (timeVaryingConsensusIterate W f lam₀ k)

/-- Base case $k = 0$ of `timeVaryingConsensusIterate`. -/
@[simp, grind =]
theorem timeVaryingConsensusIterate_zero {V : Type*} [Fintype V]
    (W : ℕ → Matrix V V ℝ) (f lam₀ : V → ℝ) :
    timeVaryingConsensusIterate W f lam₀ 0 = lam₀ := by
  rfl

/-- Successor step $k + 1$ of `timeVaryingConsensusIterate`. -/
@[simp, grind =]
theorem timeVaryingConsensusIterate_succ {V : Type*} [Fintype V]
    (W : ℕ → Matrix V V ℝ) (f lam₀ : V → ℝ) (k : ℕ) :
    timeVaryingConsensusIterate W f lam₀ (k + 1) =
      W k *ᵥ timeVaryingConsensusIterate W f lam₀ k + f := by
  rw [timeVaryingConsensusIterate, matrixConsensusStep_def]

/-- **Expected State Recurrence (`§4.4 eq. 364`)**:
Taking Bochner expectation of `condExp_randomConsensusProcess_succ` via `integral_condExp` yields
$$\mathbb{E}[\boldsymbol{\lambda}^{(k+1)}] =
  \overline{\mathbf{W}}_k\, \mathbb{E}[\boldsymbol{\lambda}^{(k)}] + \mathbf{f}.$$ -/
theorem integral_randomConsensusProcess_succ {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ → Sym2 V → unitInterval)
    {W : ℕ → EdgeFailureSpace V → Matrix V V ℝ}
    (hW_meas : ∀ k i j, Measurable[stepSigma V k] (fun ω ↦ W k ω i j))
    (hW_ds : ∀ k ω, W k ω ∈ doublyStochastic ℝ V)
    (f lam₀ : V → ℝ) (k : ℕ) :
    (∫ ω : EdgeFailureSpace V, randomConsensusProcess W f lam₀ (k + 1) ω
      ∂linkFailureMeasure q) =
      matrixConsensusStep (expectedStepWeightMatrix (linkFailureMeasure q) W k) f
        (∫ ω : EdgeFailureSpace V, randomConsensusProcess W f lam₀ k ω
          ∂linkFailureMeasure q) := by
  let μ := linkFailureMeasure q
  obtain ⟨_, hX_int⟩ := integrable_of_stepSigma_doublyStochastic (μ := μ) hW_meas hW_ds f lam₀
  let T : (V → ℝ) →L[ℝ] (V → ℝ) := ContinuousLinearMap.pi fun i ↦
    ∑ j : V, (expectedStepWeightMatrix μ W k i j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j
  have hT_eq : ∀ x : V → ℝ, T x = expectedStepWeightMatrix μ W k *ᵥ x := fun x ↦ by
    ext i
    simp [T, Matrix.mulVec, dotProduct]
  have hcond_eq := integral_congr_ae
    (condExp_randomConsensusProcess_succ q hW_meas hW_ds f lam₀ k)
  rw [← integral_condExp ((pastFiltration V).le k), hcond_eq]
  have hrew :
      (fun ω : EdgeFailureSpace V ↦
        matrixConsensusStep (expectedStepWeightMatrix μ W k) f
          (randomConsensusProcess W f lam₀ k ω)) =
        fun ω ↦ T (randomConsensusProcess W f lam₀ k ω) + f := by
    ext ω i
    rw [matrixConsensusStep_apply, hT_eq]
    rfl
  rw [hrew, integral_add (T.integrable_comp (hX_int k)) (integrable_const f),
    T.integral_comp_comm (hX_int k), integral_const, probReal_univ, one_smul,
    matrixConsensusStep_def, hT_eq]

/-- Exact equality between the Bochner expectation $\mathbb{E}[\boldsymbol{\lambda}^{(k)}]$ on
`EdgeFailureSpace V` and the deterministic trajectory
`timeVaryingConsensusIterate (expectedStepWeightMatrix (linkFailureMeasure q) W) f lam₀ k`. -/
theorem integral_randomConsensusProcess_eq_timeVarying {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ → Sym2 V → unitInterval)
    {W : ℕ → EdgeFailureSpace V → Matrix V V ℝ}
    (hW_meas : ∀ k i j, Measurable[stepSigma V k] (fun ω ↦ W k ω i j))
    (hW_ds : ∀ k ω, W k ω ∈ doublyStochastic ℝ V)
    (f lam₀ : V → ℝ) (k : ℕ) :
    (∫ ω : EdgeFailureSpace V, randomConsensusProcess W f lam₀ k ω ∂linkFailureMeasure q) =
      timeVaryingConsensusIterate (expectedStepWeightMatrix (linkFailureMeasure q) W) f lam₀ k := by
  induction k with
  | zero =>
    simp [integral_const, probReal_univ]
  | succ k ih =>
    rw [integral_randomConsensusProcess_succ q hW_meas hW_ds f lam₀ k,
      timeVaryingConsensusIterate_succ, ← matrixConsensusStep_def, ih]

end BernoulliProbabilitySpace

end Papers.arxiv_2409_06746
