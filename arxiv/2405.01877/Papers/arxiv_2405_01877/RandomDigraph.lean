module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2405_01877.DivisorSeries
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random Acyclic Digraphs and Asymptotic Reachability Moments

This module formalizes the genuine Simon--Crippa--Collenberg $G_{n, p}$ random acyclic digraph
model on `Digraph (Fin n)` via `ProbabilityTheory.prodPMF`, the reachable vertex count
$\gamma_n^*(1)$, its exact finite-$n$ probability distribution and Andrews--Crippa--Simon
recurrence, the dominated-convergence theorem for all centered complement moments
$\mathbb{E}[(n - \gamma_n^*(1))^m]$, the asymptotic expectation gap
$\lim_{n \to \infty} (n - \mathbb{E}[\gamma_n^*(1)]) = \sum_{m = 1}^\infty d(m) q^m$, and the
asymptotic variance $\lim_{n \to \infty} \mathrm{Var}(\gamma_n^*(1)) = \sum_{m = 1}^\infty
\sigma_1(m) q^m$ from Section 3.2 of `arXiv:2405.01877`.

## Main declarations

- `DagEdge`, `edgeDigraph`, `edgeDigraph_acyclic`, `edgeDigraph_injective`, `bernoulliBoolPMF`,
  `gnpDagPMF`: genuine $G_{n, p}$ random acyclic digraph model on `Digraph (Fin n)`.
- `dagReachSet`, `dagReachCount`, `dagReachPMF`, `dagEdgeSuccEquiv`: reachable vertex set and
  count $\gamma_n^*(1)$, its induced distribution, and the edge-splitting equivalence
  `DagEdge (n + 1) ≃ DagEdge n ⊕ Fin n`.
- `dagReachProb`, `dagReachProb_nonneg`, `sum_dagReachProb_eq_one`, `dagReachPMF_toReal_succ`,
  `dagReachPMF_toReal_eq_dagReachProb`: exact distribution
  $\mathrm{Pr}(\gamma_n^*(1) = h) = q^{n - h} \prod_{j = 1}^{h - 1} (1 - q^{n - j})$ for
  $1 \le h \le n$.
- `dagReachMean`, `dagReachVar`, `dagReachExpectation_zero`, `dagReachExpectation_succ`,
  `dagReachMean_succ`: expectation, variance, and the Andrews--Crippa--Simon recurrence with
  $f(n) = 1$.
- `tendsto_sub_dagReachCount_moment`, `tendsto_sub_dagReachMean`,
  `tendsto_sub_dagReach_expectation`, `tendsto_dagReachVar`: general complement moments and the
  asymptotic expectation and variance limits.
- `dagReachPMF_two_one`, `dagReachPMF_two_two`, `dagReachMean_one`, `dagReachVar_one`: concrete
  finite-$n$ non-vacuity evaluations.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{Prob}` (`main.tex:616`): `dagReachProb`, `dagReachProb_nonneg`,
  `sum_dagReachProb_eq_one`, `dagReachPMF_toReal_succ`, `dagReachPMF_toReal_eq_dagReachProb`.
- `\label{Expectation_Andrews}` (`main.tex:620`): `tendsto_sub_dagReachMean`,
  `tendsto_sub_dagReach_expectation`.
- `\label{Variance_Andrews}` (`main.tex:624`): `tendsto_dagReachVar`.
- `\label{recurrence_Andrews}` (`main.tex:634`, `647`): `dagReachExpectation_zero`,
  `dagReachExpectation_succ`, `dagReachMean_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology
open scoped BigOperators ENNReal

/-! ### The genuine $G_{n, p}$ random acyclic digraph model and reachability count -/

section RandomDigraphModel

/-- Directed edge index $(u, v)$ with $u < v$ on vertex set $\mathrm{Fin}\,n$, representing the
potential edges of the random acyclic digraph $G_{n, p}$. -/
abbrev DagEdge (n : ℕ) : Type :=
  {e : Fin n × Fin n // e.1 < e.2}

/-- Directed acyclic graph on $\mathrm{Fin}\,n$ determined by edge indicators
$\omega : \mathrm{DagEdge}\,n \to \mathrm{Bool}$. -/
def edgeDigraph (n : ℕ) (ω : DagEdge n → Bool) : Digraph (Fin n) where
  Adj u v := ∃ h : u < v, ω ⟨(u, v), h⟩ = true

/-- Definitional adjacency characterization for `edgeDigraph`. -/
@[simp, grind =]
theorem edgeDigraph_adj (n : ℕ) (ω : DagEdge n → Bool) (u v : Fin n) :
    (edgeDigraph n ω).Adj u v ↔ ∃ h : u < v, ω ⟨(u, v), h⟩ = true :=
  Iff.rfl

/-- Acyclicity of `edgeDigraph`: every directed edge goes strictly forward in $\mathrm{Fin}\,n$. -/
theorem edgeDigraph_acyclic {n : ℕ} {ω : DagEdge n → Bool} {u v : Fin n}
    (h : (edgeDigraph n ω).Adj u v) : u < v :=
  h.1

/-- Reachability along `edgeDigraph` is order-preserving on $\mathrm{Fin}\,n$. -/
theorem edgeDigraph_reflTransGen_le {n : ℕ} {ω : DagEdge n → Bool} {u v : Fin n}
    (huv : Relation.ReflTransGen (edgeDigraph n ω).Adj u v) : u ≤ v := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (edgeDigraph_acyclic hbc).le

/-- Distinct edge indicator functions determine distinct digraphs on $\mathrm{Fin}\,n$. -/
theorem edgeDigraph_injective (n : ℕ) : Function.Injective (edgeDigraph n) := by
  intro ω₁ ω₂ hEq
  funext e
  rcases e with ⟨⟨u, v⟩, huv⟩
  have hadj : (edgeDigraph n ω₁).Adj u v ↔ (edgeDigraph n ω₂).Adj u v := by rw [hEq]
  simpa [edgeDigraph_adj, huv, Bool.coe_iff_coe] using hadj

/-- Bernoulli probability mass function on `Bool` with success probability $p \in [0, 1]$,
assigning mass $p$ to `true` and $1 - p$ to `false`. -/
noncomputable def bernoulliBoolPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ cond b (ENNReal.ofReal p) (ENNReal.ofReal (1 - p)))
    (by simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)])

/-- Pointwise evaluation of `bernoulliBoolPMF`. -/
@[simp, grind =]
theorem bernoulliBoolPMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliBoolPMF hp0 hp1 b = cond b (ENNReal.ofReal p) (ENNReal.ofReal (1 - p)) :=
  rfl

/-- Real mass of `true` under `bernoulliBoolPMF`. -/
theorem toReal_bernoulliBoolPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF hp0 hp1 true).toReal = p := by
  simp [ENNReal.toReal_ofReal hp0]

/-- Real mass of `false` under `bernoulliBoolPMF`. -/
theorem toReal_bernoulliBoolPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF hp0 hp1 false).toReal = 1 - p := by
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- The $G_{n, p}$ probability mass function on `Digraph (Fin n)` obtained by sampling each
forward edge $(u, v)$ with $u < v$ independently with probability $p$. -/
noncomputable def gnpDagPMF (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Digraph (Fin n)) :=
  (ProbabilityTheory.prodPMF (fun _ : DagEdge n ↦ bernoulliBoolPMF hp0 hp1)).map
    (edgeDigraph n)

/-- Definitional formula for `gnpDagPMF`. -/
theorem gnpDagPMF_def (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gnpDagPMF n hp0 hp1 =
      (ProbabilityTheory.prodPMF (fun _ : DagEdge n ↦ bernoulliBoolPMF hp0 hp1)).map
        (edgeDigraph n) :=
  rfl

/-- Set of vertices in $\mathrm{Fin}\,n$ reachable by a directed path from vertex `0`
(including `0` itself) in a digraph $G$, modeling the reachable vertex set of $\gamma_n^*(1)$. -/
noncomputable def dagReachSet (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun v : Fin n ↦ Relation.ReflTransGen G.Adj ⟨0, hn⟩ v

/-- Definitional expansion of `dagReachSet`. -/
theorem dagReachSet_def (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) :
    dagReachSet n hn G =
      (by classical exact Finset.univ.filter fun v : Fin n ↦
        Relation.ReflTransGen G.Adj ⟨0, hn⟩ v) :=
  rfl

/-- Membership characterization for `dagReachSet`. -/
@[simp, grind =]
theorem mem_dagReachSet (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) (v : Fin n) :
    v ∈ dagReachSet n hn G ↔ Relation.ReflTransGen G.Adj ⟨0, hn⟩ v := by
  classical simp [dagReachSet_def]

/-- Vertex `0` always belongs to `dagReachSet n hn G`. -/
theorem zero_mem_dagReachSet (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) :
    ⟨0, hn⟩ ∈ dagReachSet n hn G := by
  simp [Relation.ReflTransGen.refl]

/-- Number of vertices reachable from vertex `0` in $G$, modeling $\gamma_n^*(1)$. -/
noncomputable def dagReachCount (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) : ℕ :=
  (dagReachSet n hn G).card

/-- Definitional formula for `dagReachCount`. -/
theorem dagReachCount_def (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) :
    dagReachCount n hn G = (dagReachSet n hn G).card :=
  rfl

/-- Lower bound $1 \le \gamma_n^*(1)$: vertex `0` is always reachable from itself. -/
theorem one_le_dagReachCount (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) :
    1 ≤ dagReachCount n hn G :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, zero_mem_dagReachSet n hn G⟩

/-- Upper bound $\gamma_n^*(1) \le n$. -/
theorem dagReachCount_le (n : ℕ) (hn : 1 ≤ n) (G : Digraph (Fin n)) :
    dagReachCount n hn G ≤ n := by
  rw [dagReachCount_def]
  simpa using Finset.card_le_univ (dagReachSet n hn G)

/-- Probability mass function of the reachability count $\gamma_n^*(1)$ under $G_{n, p}$. -/
noncomputable def dagReachPMF (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ℕ :=
  (gnpDagPMF n hp0 hp1).map (dagReachCount n hn)

/-- Definitional formula for `dagReachPMF`. -/
theorem dagReachPMF_def (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachPMF n hn hp0 hp1 = (gnpDagPMF n hp0 hp1).map (dagReachCount n hn) :=
  rfl

private lemma dagReachPMF_apply_eq_sum {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ℕ) :
    (dagReachPMF n hn hp0 hp1 h).toReal =
      ∑ ω : DagEdge n → Bool,
        if h = dagReachCount n hn (edgeDigraph n ω) then
          (ProbabilityTheory.prodPMF (fun _ : DagEdge n ↦ bernoulliBoolPMF hp0 hp1) ω).toReal
        else 0 := by
  classical
  let P := ProbabilityTheory.prodPMF (fun _ : DagEdge n ↦ bernoulliBoolPMF hp0 hp1)
  have hcomp : dagReachPMF n hn hp0 hp1 = P.map (fun ω ↦ dagReachCount n hn (edgeDigraph n ω)) := by
    rw [dagReachPMF_def, gnpDagPMF_def, PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hcond : h = dagReachCount n hn (edgeDigraph n ω)
    · simp [hcond, P]
    · simp [hcond]
  · intro ω _
    by_cases hcond : h = dagReachCount n hn (edgeDigraph n ω)
    · simp [hcond, P.apply_ne_top ω]
    · simp [hcond]

private lemma sum_Icc_mul_toReal_dagReachPMF {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : ℕ → ℝ) :
    (∑ h ∈ Finset.Icc 1 n, f h * (dagReachPMF n hn hp0 hp1 h).toReal) =
      ∑ G : Digraph (Fin n), f (dagReachCount n hn G) * (gnpDagPMF n hp0 hp1 G).toReal := by
  classical
  have hpmf : ∀ h : ℕ, (dagReachPMF n hn hp0 hp1 h).toReal =
      ∑ G : Digraph (Fin n),
        if h = dagReachCount n hn G then (gnpDagPMF n hp0 hp1 G).toReal else 0 := by
    intro h
    rw [dagReachPMF_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun G _ ↦ ?_
      by_cases hcond : h = dagReachCount n hn G <;> simp [hcond]
    · intro G _
      by_cases hcond : h = dagReachCount n hn G
      · simp [hcond, (gnpDagPMF n hp0 hp1).apply_ne_top G]
      · simp [hcond]
  simp_rw [hpmf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  have hmem : dagReachCount n hn G ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨one_le_dagReachCount n hn G, dagReachCount_le n hn G⟩
  have hsum : (∑ h ∈ Finset.Icc 1 n,
      f h * if h = dagReachCount n hn G then (gnpDagPMF n hp0 hp1 G).toReal else 0) =
      ∑ h ∈ Finset.Icc 1 n,
        if h = dagReachCount n hn G then f h * (gnpDagPMF n hp0 hp1 G).toReal else 0 :=
    Finset.sum_congr rfl fun h _ ↦ by by_cases hcond : h = dagReachCount n hn G <;> simp [hcond]
  rw [hsum, Finset.sum_ite_eq' (Finset.Icc 1 n) (dagReachCount n hn G)
    (fun h ↦ f h * (gnpDagPMF n hp0 hp1 G).toReal)]
  simp [hmem]

/-- Outside `1 ≤ h ≤ n`, the reachability probability mass function vanishes. -/
theorem dagReachPMF_eq_zero_of_not_mem_Icc {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {h : ℕ} (hh : h ∉ Finset.Icc 1 n) :
    dagReachPMF n hn hp0 hp1 h = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  rw [dagReachPMF_def, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨G, _, rfl⟩
  exact hh (Finset.mem_Icc.mpr ⟨one_le_dagReachCount n hn G, dagReachCount_le n hn G⟩)

/-- Real masses of `dagReachPMF` over `1 ≤ h ≤ n` sum to `1`. -/
theorem sum_toReal_dagReachPMF_eq_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ h ∈ Finset.Icc 1 n, (dagReachPMF n hn hp0 hp1 h).toReal) = 1 := by
  have h1 := sum_Icc_mul_toReal_dagReachPMF hn hp0 hp1 (fun _ ↦ 1)
  simp_rw [one_mul] at h1
  exact h1.trans (PMF.sum_toReal_eq_one (gnpDagPMF n hp0 hp1))

end RandomDigraphModel

/-! ### Closed-form Simon--Crippa--Collenberg reachability distribution -/

section ClosedFormDistribution

/-- Simon--Crippa--Collenberg reachability probability in the random acyclic digraph $G_{n, p}$
with $q = 1 - p$:
$\mathrm{Pr}(\gamma_n^*(1) = h) = q^{n - h} \prod_{j = 1}^{h - 1} (1 - q^{n - j})$ for
$1 \le h \le n$, and $0$ otherwise. -/
noncomputable def dagReachProb (q : ℝ) (n h : ℕ) : ℝ :=
  if 1 ≤ h ∧ h ≤ n then q ^ (n - h) * ∏ j ∈ Finset.Icc 1 (h - 1), (1 - q ^ (n - j)) else 0

/-- Definitional formula for `dagReachProb`. -/
theorem dagReachProb_def (q : ℝ) (n h : ℕ) :
    dagReachProb q n h =
      if 1 ≤ h ∧ h ≤ n then q ^ (n - h) * ∏ j ∈ Finset.Icc 1 (h - 1), (1 - q ^ (n - j))
      else 0 :=
  rfl

/-- Nonnegativity of `dagReachProb q n h` for $0 \le q \le 1$. -/
theorem dagReachProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n h : ℕ) :
    0 ≤ dagReachProb q n h := by
  rw [dagReachProb_def]
  split_ifs
  · exact mul_nonneg (pow_nonneg hq0 _)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0 hq1))
  · exact le_rfl

private lemma prod_Icc_one_succ {M : Type*} [CommMonoid M] (g : ℕ → M) (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 (m + 1), g j) = g 1 * ∏ j ∈ Finset.Icc 1 m, g (j + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel, Finset.prod_range_succ', ← Finset.Ico_succ_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one, Nat.add_sub_cancel, mul_comm]
  simp only [Nat.add_zero, ← add_assoc]

private lemma prod_Icc_succ_top {M : Type*} [CommMonoid M] (g : ℕ → M) (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 (m + 1), g j) = (∏ j ∈ Finset.Icc 1 m, g j) * g (m + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ← Order.succ_eq_add_one,
    Finset.Ico_succ_right_eq_Icc]

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    (∑ h ∈ Finset.Icc 1 (n + 1), g h) = g 1 + ∑ m ∈ Finset.Icc 1 n, g (m + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel, Finset.sum_range_succ', ← Finset.Ico_succ_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one, Nat.add_sub_cancel, add_comm]
  simp only [Nat.add_zero, ← add_assoc]

private lemma dagReachProb_succ_succ (q : ℝ) {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    dagReachProb q (n + 1) (m + 1) = (1 - q ^ n) * dagReachProb q n m := by
  have h1 : 1 ≤ m + 1 ∧ m + 1 ≤ n + 1 := ⟨by omega, by omega⟩
  have h2 : 1 ≤ m ∧ m ≤ n := ⟨hm1, hmn⟩
  simp only [dagReachProb_def, h1, h2, and_self, ↓reduceIte]
  rw [Nat.succ_sub_succ, Nat.add_sub_cancel]
  have hprod : (∏ j ∈ Finset.Icc 1 m, (1 - q ^ (n + 1 - j))) =
      (1 - q ^ n) * ∏ j ∈ Finset.Icc 1 (m - 1), (1 - q ^ (n - j)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [prod_Icc_one_succ (fun j ↦ 1 - q ^ (n + 1 - j)) k, Nat.add_sub_cancel]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]
  rw [hprod]
  ring

/-- For every $1 \le n$, the Simon--Crippa--Collenberg probabilities sum to `1`. -/
theorem sum_dagReachProb_eq_one (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ h ∈ Finset.Icc 1 n, dagReachProb q n h) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp [dagReachProb_def]
  | succ k ih =>
    rw [sum_Icc_one_succ (dagReachProb q (k + 1 + 1)) (k + 1)]
    have h1 : dagReachProb q (k + 1 + 1) 1 = q ^ (k + 1) := by simp [dagReachProb_def]
    have hrest : (∑ m ∈ Finset.Icc 1 (k + 1), dagReachProb q (k + 1 + 1) (m + 1)) =
        (1 - q ^ (k + 1)) * ∑ m ∈ Finset.Icc 1 (k + 1), dagReachProb q (k + 1) m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      exact dagReachProb_succ_succ q hm.1 hm.2
    rw [h1, hrest, ih (Nat.succ_pos k)]
    ring

private lemma dagReachProb_recurrence (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    dagReachProb q (n + 1) h =
      (1 - q ^ (h - 1)) * dagReachProb q n (h - 1) + q ^ h * dagReachProb q n h := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [dagReachProb_def]
  rcases eq_or_ne h 1 with rfl | hh1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [dagReachProb_def, ← pow_succ']
  rcases lt_or_ge (n + 1) h with hgt | hle
  · have h1 : ¬ (1 ≤ h ∧ h ≤ n + 1) := by omega
    have h2 : ¬ (1 ≤ h - 1 ∧ h - 1 ≤ n) := by omega
    have h3 : ¬ (1 ≤ h ∧ h ≤ n) := by omega
    simp only [dagReachProb_def, h1, h2, h3, ↓reduceIte, mul_zero, add_zero]
  · have hh2 : 2 ≤ h := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hlhs : dagReachProb q (m + 1 + 1) (m + 1 + 1) =
          ∏ j ∈ Finset.Icc 1 (m + 1), (1 - q ^ (m + 1 + 1 - j)) := by
        simp [dagReachProb_def]
      have hmid : dagReachProb q (m + 1) (m + 1 + 1 - 1) =
          ∏ j ∈ Finset.Icc 1 m, (1 - q ^ (m + 1 - j)) := by
        simp [dagReachProb_def]
      have hright : dagReachProb q (m + 1) (m + 1 + 1) = 0 := by
        simp [dagReachProb_def]
      rw [hlhs, hmid, hright, Nat.add_sub_cancel, mul_zero, add_zero,
        prod_Icc_one_succ (fun j ↦ 1 - q ^ (m + 1 + 1 - j)) m, Nat.add_sub_cancel]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]
    · have hhn : h ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hhn
      have hcond1 : 1 ≤ m + 2 ∧ m + 2 ≤ n + 1 := ⟨by omega, by omega⟩
      have hcond2 : 1 ≤ m + 1 ∧ m + 1 ≤ n := ⟨by omega, by omega⟩
      have hcond3 : 1 ≤ m + 2 ∧ m + 2 ≤ n := ⟨by omega, hhn⟩
      simp only [dagReachProb_def, hcond1, hcond2, hcond3, and_self, ↓reduceIte,
        show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
      have hL_prod :
          (∏ j ∈ Finset.Icc 1 (m + 1), (1 - q ^ (n + 1 - j))) =
            (1 - q ^ n) * ∏ j ∈ Finset.Icc 1 m, (1 - q ^ (n - j)) := by
        rw [prod_Icc_one_succ (fun j ↦ 1 - q ^ (n + 1 - j)) m, Nat.add_sub_cancel]
        congr 1
        exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]
      have hR_prod :
          (∏ j ∈ Finset.Icc 1 (m + 1), (1 - q ^ (n - j))) =
            (∏ j ∈ Finset.Icc 1 m, (1 - q ^ (n - j))) * (1 - q ^ (n - (m + 1))) :=
        prod_Icc_succ_top (fun j ↦ 1 - q ^ (n - j)) m
      rw [hL_prod, hR_prod]
      have hpow : q ^ (n + 1 - (m + 2)) * (1 - q ^ n) =
          (1 - q ^ (m + 1)) * q ^ (n - (m + 1)) +
            q ^ (m + 2) * q ^ (n - (m + 2)) * (1 - q ^ (n - (m + 1))) := by
        rw [show n - (m + 1) = d + 1 by omega, show n - (m + 2) = d by omega,
          show n + 1 - (m + 2) = d + 1 by omega, hd]
        simp only [pow_add, pow_succ]
        ring
      linear_combination (∏ j ∈ Finset.Icc 1 m, (1 - q ^ (n - j))) * hpow

/-- Splitting equivalence `DagEdge (n + 1) ≃ DagEdge n ⊕ Fin n` separating edges among the first
$n$ vertices from edges entering the final vertex `Fin.last n`. -/
def dagEdgeSuccEquiv (n : ℕ) : DagEdge (n + 1) ≃ DagEdge n ⊕ Fin n where
  toFun e :=
    if hv : e.1.2.val < n then
      Sum.inl ⟨(⟨e.1.1.val, lt_trans e.2 hv⟩, ⟨e.1.2.val, hv⟩), e.2⟩
    else
      Sum.inr ⟨e.1.1.val, by
        have h1 : e.1.1.val < e.1.2.val := e.2
        have h2 : e.1.2.val < n + 1 := e.1.2.isLt
        omega⟩
  invFun x :=
    match x with
    | Sum.inl e => ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩
    | Sum.inr i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, huv⟩
    dsimp only
    split_ifs with hv
    · apply Subtype.ext; apply Prod.ext <;> exact Fin.ext rfl
    · apply Subtype.ext; apply Prod.ext
      · exact Fin.ext rfl
      · change Fin.last n = v
        apply Fin.ext
        simp only [Fin.val_last]
        have := v.isLt
        omega
  right_inv x := by
    rcases x with e | i
    · rcases e with ⟨⟨u, v⟩, huv⟩
      have hv : (v.castSucc).val < n := v.isLt
      simp only [hv, ↓reduceDIte]
      apply congrArg Sum.inl
      apply Subtype.ext; apply Prod.ext <;> exact Fin.ext rfl
    · have hnv : ¬ ((Fin.last n).val < n) := by simp
      simp only [hnv, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext rfl)

/-- Forward evaluation of `dagEdgeSuccEquiv` on an edge inside `Fin n`. -/
@[simp, grind =]
theorem dagEdgeSuccEquiv_castSucc (n : ℕ) (e : DagEdge n) :
    dagEdgeSuccEquiv n
        ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩ =
      Sum.inl e :=
  (dagEdgeSuccEquiv n).apply_symm_apply (Sum.inl e)

/-- Forward evaluation of `dagEdgeSuccEquiv` on an edge into `Fin.last n`. -/
@[simp, grind =]
theorem dagEdgeSuccEquiv_last (n : ℕ) (i : Fin n) :
    dagEdgeSuccEquiv n ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩ = Sum.inr i :=
  (dagEdgeSuccEquiv n).apply_symm_apply (Sum.inr i)

/-- Inverse evaluation of `dagEdgeSuccEquiv` on `Sum.inl`. -/
@[simp, grind =]
theorem dagEdgeSuccEquiv_symm_inl (n : ℕ) (e : DagEdge n) :
    (dagEdgeSuccEquiv n).symm (Sum.inl e) =
      ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩ :=
  rfl

/-- Inverse evaluation of `dagEdgeSuccEquiv` on `Sum.inr`. -/
@[simp, grind =]
theorem dagEdgeSuccEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (dagEdgeSuccEquiv n).symm (Sum.inr i) =
      ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩ :=
  rfl

private def joinEdges (n : ℕ) (ω₀ : DagEdge n → Bool) (τ : Fin n → Bool) :
    DagEdge (n + 1) → Bool :=
  fun e ↦ Sum.elim ω₀ τ (dagEdgeSuccEquiv n e)

private def joinEdgesEquiv (n : ℕ) :
    (DagEdge n → Bool) × (Fin n → Bool) ≃ (DagEdge (n + 1) → Bool) where
  toFun pair := joinEdges n pair.1 pair.2
  invFun ω :=
    (fun e ↦ ω ((dagEdgeSuccEquiv n).symm (Sum.inl e)),
      fun i ↦ ω ((dagEdgeSuccEquiv n).symm (Sum.inr i)))
  left_inv pair := by
    rcases pair with ⟨ω₀, τ⟩
    apply Prod.ext <;> funext x <;> simp [joinEdges]
  right_inv ω := by
    funext e
    dsimp only [joinEdges]
    cases h : dagEdgeSuccEquiv n e with
    | inl e₀ =>
      have he : e = (dagEdgeSuccEquiv n).symm (Sum.inl e₀) :=
        ((dagEdgeSuccEquiv n).symm_apply_eq.mpr h.symm).symm
      rw [he]; simp
    | inr i =>
      have he : e = (dagEdgeSuccEquiv n).symm (Sum.inr i) :=
        ((dagEdgeSuccEquiv n).symm_apply_eq.mpr h.symm).symm
      rw [he]; simp

private lemma toReal_prodPMF_joinEdges (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω₀ : DagEdge n → Bool) (τ : Fin n → Bool) :
    (ProbabilityTheory.prodPMF (fun _ : DagEdge (n + 1) ↦ bernoulliBoolPMF hp0 hp1)
        (joinEdges n ω₀ τ)).toReal =
      (ProbabilityTheory.prodPMF (fun _ : DagEdge n ↦ bernoulliBoolPMF hp0 hp1) ω₀).toReal *
        (ProbabilityTheory.prodPMF (fun _ : Fin n ↦ bernoulliBoolPMF hp0 hp1) τ).toReal := by
  rw [ProbabilityTheory.toReal_prodPMF_apply, ProbabilityTheory.toReal_prodPMF_apply,
    ProbabilityTheory.toReal_prodPMF_apply, ← (dagEdgeSuccEquiv n).symm.prod_comp,
    Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [joinEdges]

private lemma reflTransGen_joinEdges_lt {n : ℕ} (ω₀ : DagEdge n → Bool) (τ : Fin n → Bool)
    {u v : Fin (n + 1)} (hv : v.val < n)
    (huv : Relation.ReflTransGen (edgeDigraph (n + 1) (joinEdges n ω₀ τ)).Adj u v) :
    ∃ hu : u.val < n,
      Relation.ReflTransGen (edgeDigraph n ω₀).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  induction huv with
  | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    have hb : b.val < n := lt_trans (edgeDigraph_acyclic hbc) hv
    obtain ⟨hu, h_ub⟩ := ih hb
    refine ⟨hu, Relation.ReflTransGen.tail h_ub ?_⟩
    rcases hbc with ⟨hbc_fin, hω⟩
    have he : (⟨(b, c), hbc_fin⟩ : DagEdge (n + 1)) =
        (dagEdgeSuccEquiv n).symm
          (Sum.inl ⟨(⟨b.val, hb⟩, ⟨c.val, hv⟩), hbc_fin⟩) := by
      apply Subtype.ext; apply Prod.ext <;> exact Fin.ext rfl
    rw [he] at hω
    simp only [joinEdges, Equiv.apply_symm_apply, Sum.elim_inl] at hω
    exact ⟨hbc_fin, hω⟩

private lemma reflTransGen_joinEdges_castSucc_iff {n : ℕ} (hn : 1 ≤ n) (ω₀ : DagEdge n → Bool)
    (τ : Fin n → Bool) (i : Fin n) :
    Relation.ReflTransGen (edgeDigraph (n + 1) (joinEdges n ω₀ τ)).Adj
        ⟨0, Nat.succ_pos n⟩ i.castSucc ↔
      Relation.ReflTransGen (edgeDigraph n ω₀).Adj ⟨0, hn⟩ i := by
  constructor
  · intro h
    obtain ⟨_, h0i⟩ := reflTransGen_joinEdges_lt ω₀ τ i.isLt h
    simpa [Fin.eta] using h0i
  · intro h
    rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc from Fin.ext rfl]
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.tail ih ⟨Fin.castSucc_lt_castSucc_iff.mpr hbc.1, ?_⟩
      have hrew : (⟨(b.castSucc, c.castSucc), Fin.castSucc_lt_castSucc_iff.mpr hbc.1⟩ :
          DagEdge (n + 1)) = (dagEdgeSuccEquiv n).symm (Sum.inl ⟨(b, c), hbc.1⟩) := rfl
      rw [joinEdges, hrew, Equiv.apply_symm_apply, Sum.elim_inl]
      exact hbc.2

private lemma reflTransGen_joinEdges_last_iff {n : ℕ} (hn : 1 ≤ n) (ω₀ : DagEdge n → Bool)
    (τ : Fin n → Bool) :
    Relation.ReflTransGen (edgeDigraph (n + 1) (joinEdges n ω₀ τ)).Adj
        ⟨0, Nat.succ_pos n⟩ (Fin.last n) ↔
      ∃ i ∈ dagReachSet n hn (edgeDigraph n ω₀), τ i = true := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h_eq | ⟨b, h0b, hblt, hω⟩
    · exfalso; have hval := congrArg Fin.val h_eq; simp only [Fin.val_last] at hval; omega
    · have hb_lt : b.val < n := by simpa [Fin.lt_def] using hblt
      let i : Fin n := ⟨b.val, hb_lt⟩
      rw [show b = i.castSucc from Fin.ext rfl] at h0b
      have he : (⟨(b, Fin.last n), hblt⟩ : DagEdge (n + 1)) =
          (dagEdgeSuccEquiv n).symm (Sum.inr i) := by
        apply Subtype.ext; apply Prod.ext <;> [exact Fin.ext rfl; rfl]
      rw [he] at hω
      simp only [joinEdges, Equiv.apply_symm_apply, Sum.elim_inr] at hω
      exact ⟨i, (mem_dagReachSet _ _ _ _).mpr ((reflTransGen_joinEdges_castSucc_iff hn ω₀ τ i).mp
        h0b), hω⟩
  · rintro ⟨i, hi, hτ⟩
    have h0i := (reflTransGen_joinEdges_castSucc_iff hn ω₀ τ i).mpr
      ((mem_dagReachSet _ _ _ _).mp hi)
    refine Relation.ReflTransGen.tail h0i ⟨Fin.castSucc_lt_last i, ?_⟩
    simp only [joinEdges, dagEdgeSuccEquiv_last, Sum.elim_inr]
    exact hτ

private lemma dagReachCount_joinEdges {n : ℕ} (hn : 1 ≤ n) (ω₀ : DagEdge n → Bool)
    (τ : Fin n → Bool) :
    dagReachCount (n + 1) (Nat.succ_pos n) (edgeDigraph (n + 1) (joinEdges n ω₀ τ)) =
      if ∃ i ∈ dagReachSet n hn (edgeDigraph n ω₀), τ i = true then
        dagReachCount n hn (edgeDigraph n ω₀) + 1
      else
        dagReachCount n hn (edgeDigraph n ω₀) := by
  classical
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let S₀ := dagReachSet n hn (edgeDigraph n ω₀)
  let S₁ := dagReachSet (n + 1) (Nat.succ_pos n) (edgeDigraph (n + 1) (joinEdges n ω₀ τ))
  have hcast : ∀ i : Fin n, i.castSucc ∈ S₁ ↔ i ∈ S₀ := fun i ↦ by
    simp only [S₁, S₀, mem_dagReachSet]
    exact reflTransGen_joinEdges_castSucc_iff hn ω₀ τ i
  have hmem_map : ∀ v : Fin (n + 1), v ∈ S₀.map emb ↔ ∃ i ∈ S₀, i.castSucc = v := by
    intro v; simp [emb]
  have hnot_mem : Fin.last n ∉ S₀.map emb := by
    rw [hmem_map]; rintro ⟨i, _, hi⟩
    have hval := congrArg Fin.val hi
    have := i.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    omega
  have hmap_sub : ∀ i : Fin n, i.castSucc ∈ S₁ ↔ i.castSucc ∈ S₀.map emb := fun i ↦ by
    rw [hcast i, hmem_map]
    exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ ↦ (Fin.castSucc_injective n hji) ▸ hj⟩
  split_ifs with hhit
  · have hset : S₁ = insert (Fin.last n) (S₀.map emb) := by
      ext v
      cases v using Fin.lastCases with
      | last =>
        simp only [Finset.mem_insert, true_or, iff_true, S₁, mem_dagReachSet]
        exact (reflTransGen_joinEdges_last_iff hn ω₀ τ).mpr hhit
      | cast i =>
        have hne : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
        simp only [Finset.mem_insert, hne, false_or, hmap_sub i]
    rw [dagReachCount_def, dagReachCount_def]
    change S₁.card = S₀.card + 1
    rw [hset, Finset.card_insert_of_notMem hnot_mem, Finset.card_map]
  · have hset : S₁ = S₀.map emb := by
      ext v
      cases v using Fin.lastCases with
      | last =>
        constructor
        · intro hv
          exact absurd ((mem_dagReachSet _ _ _ _).mp hv |>
            (reflTransGen_joinEdges_last_iff hn ω₀ τ).mp) hhit
        · intro hv
          exact absurd hv hnot_mem
      | cast i => exact hmap_sub i
    rw [dagReachCount_def, dagReachCount_def]
    change S₁.card = S₀.card
    rw [hset, Finset.card_map]

private lemma sum_prodPMF_forall_false {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (∑ τ : Fin n → Bool,
        if ∀ i ∈ S, τ i = false then
          (ProbabilityTheory.prodPMF (fun _ : Fin n ↦ bernoulliBoolPMF hp0 hp1) τ).toReal
        else 0) =
      (1 - p) ^ S.card := by
  classical
  let fac : Fin n → Bool → ℝ := fun i b ↦
    if i ∈ S then (if b = false then 1 - p else 0) else (bernoulliBoolPMF hp0 hp1 b).toReal
  have hprod_eq : ∀ τ : Fin n → Bool,
      (∏ i : Fin n, fac i (τ i)) =
        if ∀ i ∈ S, τ i = false then
          (ProbabilityTheory.prodPMF (fun _ : Fin n ↦ bernoulliBoolPMF hp0 hp1) τ).toReal
        else 0 := by
    intro τ
    rw [ProbabilityTheory.toReal_prodPMF_apply]
    split_ifs with hall
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [fac]
      split_ifs with hi hτ
      · rw [hτ, toReal_bernoulliBoolPMF_false hp0 hp1]
      · exact absurd (hall i hi) hτ
      · rfl
    · push Not at hall
      rcases hall with ⟨i₀, hi₀, hτ₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [fac, hi₀, hτ₀]
  rw [Finset.sum_congr rfl fun τ _ ↦ (hprod_eq τ).symm, ← Fintype.prod_sum]
  have hfac_sum : ∀ i : Fin n, (∑ b : Bool, fac i b) = if i ∈ S then (1 - p) else 1 := by
    intro i; dsimp only [fac]; rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac_sum i]
  simp

private lemma sum_prodPMF_exists_true {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (∑ τ : Fin n → Bool,
        if ∃ i ∈ S, τ i = true then
          (ProbabilityTheory.prodPMF (fun _ : Fin n ↦ bernoulliBoolPMF hp0 hp1) τ).toReal
        else 0) =
      1 - (1 - p) ^ S.card := by
  classical
  let Q := ProbabilityTheory.prodPMF (fun _ : Fin n ↦ bernoulliBoolPMF hp0 hp1)
  have htot : (∑ τ : Fin n → Bool, (Q τ).toReal) = 1 := PMF.sum_toReal_eq_one Q
  have hsplit : ∀ τ : Fin n → Bool,
      (if ∃ i ∈ S, τ i = true then (Q τ).toReal else 0) +
        (if ∀ i ∈ S, τ i = false then (Q τ).toReal else 0) = (Q τ).toReal := by
    intro τ
    by_cases hex : ∃ i ∈ S, τ i = true
    · have hnot : ¬ (∀ i ∈ S, τ i = false) := by
        rcases hex with ⟨i, hi, hτ⟩; intro hall; have := hall i hi; simp [hτ] at this
      simp [hex, hnot]
    · have hall : ∀ i ∈ S, τ i = false := fun i hi ↦
        by_contra fun hne ↦ hex ⟨i, hi, Bool.eq_true_of_not_eq_false hne⟩
      simp [hex]
  have hsum :
      (∑ τ : Fin n → Bool, if ∃ i ∈ S, τ i = true then (Q τ).toReal else 0) +
        (∑ τ : Fin n → Bool, if ∀ i ∈ S, τ i = false then (Q τ).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun τ _ ↦ hsplit τ).trans htot
  rw [sum_prodPMF_forall_false hp0 hp1 S] at hsum
  linarith

private lemma dagReachPMF_succ_inner_coeff (p : ℝ) {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    (if h = k + 1 then 1 - (1 - p) ^ k else 0) + (if h = k then (1 - p) ^ k else 0) =
      (1 - (1 - p) ^ (h - 1)) * (if h - 1 = k then 1 else 0) +
        (1 - p) ^ h * (if h = k then 1 else 0) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [show (0 : ℕ) ≠ k by omega]
  rcases eq_or_ne h 1 with rfl | hh1
  · simp only [show (1 : ℕ) ≠ k + 1 by omega, ↓reduceIte, zero_add, Nat.sub_self, pow_zero,
      sub_self, zero_mul, show (0 : ℕ) ≠ k by omega, pow_one]
    by_cases hk1 : 1 = k
    · subst hk1; simp
    · simp [hk1]
  by_cases h1 : h = k + 1
  · subst h1
    simp
  · have h1' : h - 1 ≠ k := by omega
    by_cases h2 : h = k
    · subst h2
      simp [show h - 1 ≠ h by omega]
    · simp [h1, h1', h2]

/-- One-step recurrence for the reachability count distribution under $G_{n + 1, p}$:
for every $n \ge 1$, $0 \le p \le 1$, and $h \in \mathbb{N}$,
$$\mathrm{Pr}(\gamma_{n + 1}^*(1) = h) = (1 - q^{h - 1}) \mathrm{Pr}(\gamma_n^*(1) = h - 1) +
q^h \mathrm{Pr}(\gamma_n^*(1) = h), \quad q = 1 - p.$$ -/
theorem dagReachPMF_toReal_succ {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ℕ) :
    (dagReachPMF (n + 1) (Nat.le_succ_of_le hn) hp0 hp1 h).toReal =
      (1 - (1 - p) ^ (h - 1)) * (dagReachPMF n hn hp0 hp1 (h - 1)).toReal +
        (1 - p) ^ h * (dagReachPMF n hn hp0 hp1 h).toReal := by
  classical
  rw [dagReachPMF_apply_eq_sum (Nat.le_succ_of_le hn) hp0 hp1 h]
  rw [← Fintype.sum_equiv (joinEdgesEquiv n)
    (fun pair ↦ if h = dagReachCount (n + 1) (Nat.succ_pos n)
        (edgeDigraph (n + 1) (joinEdges n pair.1 pair.2)) then
      (ProbabilityTheory.prodPMF (fun _ : DagEdge (n + 1) ↦ bernoulliBoolPMF hp0 hp1)
        (joinEdges n pair.1 pair.2)).toReal
    else 0)
    (fun ω ↦ if h = dagReachCount (n + 1) (Nat.succ_pos n) (edgeDigraph (n + 1) ω) then
      (ProbabilityTheory.prodPMF (fun _ : DagEdge (n + 1) ↦ bernoulliBoolPMF hp0 hp1) ω).toReal
    else 0)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  let P := ProbabilityTheory.prodPMF (fun _ : DagEdge n ↦ bernoulliBoolPMF hp0 hp1)
  let Q := ProbabilityTheory.prodPMF (fun _ : Fin n ↦ bernoulliBoolPMF hp0 hp1)
  have hinner : ∀ ω₀ : DagEdge n → Bool,
      (∑ τ : Fin n → Bool,
          if h = dagReachCount (n + 1) (Nat.succ_pos n) (edgeDigraph (n + 1) (joinEdges n ω₀ τ))
          then (ProbabilityTheory.prodPMF (fun _ : DagEdge (n + 1) ↦ bernoulliBoolPMF hp0 hp1)
            (joinEdges n ω₀ τ)).toReal
          else 0) =
        (P ω₀).toReal *
          ((1 - (1 - p) ^ (h - 1)) *
              (if h - 1 = dagReachCount n hn (edgeDigraph n ω₀) then 1 else 0) +
            (1 - p) ^ h *
              (if h = dagReachCount n hn (edgeDigraph n ω₀) then 1 else 0)) := by
    intro ω₀
    let S₀ := dagReachSet n hn (edgeDigraph n ω₀)
    let k := dagReachCount n hn (edgeDigraph n ω₀)
    have hk1 : 1 ≤ k := one_le_dagReachCount n hn (edgeDigraph n ω₀)
    have hsplit_term : ∀ τ : Fin n → Bool,
        (if h = dagReachCount (n + 1) (Nat.succ_pos n)
            (edgeDigraph (n + 1) (joinEdges n ω₀ τ)) then
          (ProbabilityTheory.prodPMF (fun _ : DagEdge (n + 1) ↦ bernoulliBoolPMF hp0 hp1)
            (joinEdges n ω₀ τ)).toReal
        else 0) =
          (P ω₀).toReal *
            ((if h = k + 1 then (if ∃ i ∈ S₀, τ i = true then (Q τ).toReal else 0) else 0) +
              (if h = k then (if ∀ i ∈ S₀, τ i = false then (Q τ).toReal else 0) else 0)) := by
      intro τ
      rw [dagReachCount_joinEdges hn ω₀ τ, toReal_prodPMF_joinEdges n hp0 hp1 ω₀ τ]
      change (if h = (if ∃ i ∈ S₀, τ i = true then k + 1 else k) then
          (P ω₀).toReal * (Q τ).toReal else 0) = _
      by_cases hex : ∃ i ∈ S₀, τ i = true
      · have hnot : ¬ (∀ i ∈ S₀, τ i = false) := by
          rcases hex with ⟨i, hi, hτ⟩; intro hall; have := hall i hi; simp [hτ] at this
        have hite : (if ∀ i ∈ S₀, τ i = false then (Q τ).toReal else 0) = 0 := by simp [hnot]
        simp only [hex, ↓reduceIte, hite, ite_self, add_zero]
        by_cases h1 : h = k + 1 <;> simp [h1]
      · have hall : ∀ i ∈ S₀, τ i = false := fun i hi ↦
          by_contra fun hne ↦ hex ⟨i, hi, Bool.eq_true_of_not_eq_false hne⟩
        have hite : (if ∀ i ∈ S₀, τ i = false then (Q τ).toReal else 0) = (Q τ).toReal := by
          split_ifs
          rfl
        simp only [hex, ↓reduceIte, hite, ite_self, zero_add]
        by_cases h2 : h = k <;> simp [h2]
    calc
      (∑ τ : Fin n → Bool,
          if h = dagReachCount (n + 1) (Nat.succ_pos n) (edgeDigraph (n + 1) (joinEdges n ω₀ τ))
          then (ProbabilityTheory.prodPMF (fun _ : DagEdge (n + 1) ↦ bernoulliBoolPMF hp0 hp1)
            (joinEdges n ω₀ τ)).toReal
          else 0)
        = ∑ τ : Fin n → Bool, (P ω₀).toReal *
            ((if h = k + 1 then (if ∃ i ∈ S₀, τ i = true then (Q τ).toReal else 0) else 0) +
              (if h = k then (if ∀ i ∈ S₀, τ i = false then (Q τ).toReal else 0) else 0)) :=
          Finset.sum_congr rfl fun τ _ ↦ hsplit_term τ
      _ = (P ω₀).toReal *
            ((if h = k + 1 then
                ∑ τ : Fin n → Bool, if ∃ i ∈ S₀, τ i = true then (Q τ).toReal else 0 else 0) +
              (if h = k then
                ∑ τ : Fin n → Bool, if ∀ i ∈ S₀, τ i = false then (Q τ).toReal else 0 else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          by_cases h1 : h = k + 1 <;> by_cases h2 : h = k <;> simp [h1, h2]
      _ = (P ω₀).toReal *
            ((if h = k + 1 then 1 - (1 - p) ^ k else 0) +
              (if h = k then (1 - p) ^ k else 0)) := by
          rw [sum_prodPMF_exists_true hp0 hp1 S₀, sum_prodPMF_forall_false hp0 hp1 S₀]
          rfl
      _ = (P ω₀).toReal *
            ((1 - (1 - p) ^ (h - 1)) * (if h - 1 = k then 1 else 0) +
              (1 - p) ^ h * (if h = k then 1 else 0)) := by
          rw [dagReachPMF_succ_inner_coeff p hk1 h]
  rw [Finset.sum_congr rfl fun ω₀ _ ↦ hinner ω₀]
  simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [dagReachPMF_apply_eq_sum hn hp0 hp1 (h - 1), dagReachPMF_apply_eq_sum hn hp0 hp1 h,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
  · by_cases hc : h - 1 = dagReachCount n hn (edgeDigraph n ω₀)
    · simp [hc, P]; ring
    · simp [hc]
  · by_cases hc : h = dagReachCount n hn (edgeDigraph n ω₀)
    · simp [hc, P]; ring
    · simp [hc]

/-- **Simon--Crippa--Collenberg reachability distribution**:
for every $1 \le n$, $0 \le p \le 1$, and $h \in \mathbb{N}$,
$$\mathrm{Pr}(\gamma_n^*(1) = h) = q^{n - h} \prod_{j = 1}^{h - 1} (1 - q^{n - j})$$
for $1 \le h \le n$ (and $0$ otherwise), where $q = 1 - p$. -/
theorem dagReachPMF_toReal_eq_dagReachProb {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (h : ℕ) :
    (dagReachPMF n hn hp0 hp1 h).toReal = dagReachProb (1 - p) n h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k generalizing h with
  | zero =>
    have hcount1 : ∀ G : Digraph (Fin 1), dagReachCount 1 (le_refl 1) G = 1 := fun G ↦ by
      have hset : dagReachSet 1 (le_refl 1) G = Finset.univ := by
        ext v
        have hv : v = 0 := Subsingleton.elim v 0
        subst hv
        simp only [mem_dagReachSet, Finset.mem_univ, iff_true]
        exact Relation.ReflTransGen.refl
      rw [dagReachCount_def, hset, Finset.card_univ, Fintype.card_fin]
    rw [dagReachPMF_apply_eq_sum (le_refl 1) hp0 hp1 h]
    simp_rw [hcount1]
    have hpmf1 : (∑ ω : DagEdge 1 → Bool,
        (ProbabilityTheory.prodPMF (fun _ : DagEdge 1 ↦ bernoulliBoolPMF hp0 hp1) ω).toReal) =
        1 :=
      PMF.sum_toReal_eq_one (ProbabilityTheory.prodPMF
        (fun _ : DagEdge 1 ↦ bernoulliBoolPMF hp0 hp1))
    by_cases hh : h = 1
    · subst hh
      simp only [↓reduceIte]
      rw [hpmf1]
      simp [dagReachProb_def]
    · have hnot : ¬ (1 ≤ h ∧ h ≤ 1) := by omega
      simp [hh, dagReachProb_def, hnot]
  | succ k ih =>
    rw [dagReachPMF_toReal_succ (Nat.succ_pos k) hp0 hp1 h, ih (h - 1), ih h,
      dagReachProb_recurrence (1 - p) (Nat.succ_pos k) h]

end ClosedFormDistribution

/-! ### Expectation, variance, recurrence, and asymptotic limits -/

section MomentsAndLimits

/-- Expectation $\mathbb{E}[\gamma_n^*(1)] = \sum_{h = 1}^n h \, \mathrm{Pr}(\gamma_n^*(1) = h)$
of the reachability count from vertex `0` in $G_{n, p}$. -/
noncomputable def dagReachMean (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ∑ h ∈ Finset.Icc 1 n, (h : ℝ) * (dagReachPMF n hn hp0 hp1 h).toReal

/-- Definitional formula for `dagReachMean`. -/
theorem dagReachMean_def (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachMean n hn hp0 hp1 =
      ∑ h ∈ Finset.Icc 1 n, (h : ℝ) * (dagReachPMF n hn hp0 hp1 h).toReal :=
  rfl

/-- Digraph sample-space formula for `dagReachMean`:
$\mathbb{E}[\gamma_n^*(1)] = \sum_{G} \gamma_n^*(1)(G) \, \mathrm{Pr}_{G_{n, p}}(G)$. -/
theorem dagReachMean_eq_sum_digraph (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachMean n hn hp0 hp1 =
      ∑ G : Digraph (Fin n), (dagReachCount n hn G : ℝ) * (gnpDagPMF n hp0 hp1 G).toReal :=
  sum_Icc_mul_toReal_dagReachPMF hn hp0 hp1 (fun h ↦ (h : ℝ))

/-- Variance $\mathrm{Var}(\gamma_n^*(1)) =
\sum_{h = 1}^n (h - \mathbb{E}[\gamma_n^*(1)])^2 \, \mathrm{Pr}(\gamma_n^*(1) = h)$. -/
noncomputable def dagReachVar (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ∑ h ∈ Finset.Icc 1 n,
    ((h : ℝ) - dagReachMean n hn hp0 hp1) ^ 2 * (dagReachPMF n hn hp0 hp1 h).toReal

/-- Definitional formula for `dagReachVar`. -/
theorem dagReachVar_def (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachVar n hn hp0 hp1 =
      ∑ h ∈ Finset.Icc 1 n,
        ((h : ℝ) - dagReachMean n hn hp0 hp1) ^ 2 * (dagReachPMF n hn hp0 hp1 h).toReal :=
  rfl

/-- Digraph sample-space formula for `dagReachVar`:
$\mathrm{Var}(\gamma_n^*(1)) =
\sum_G (\gamma_n^*(1)(G) - \mathbb{E}[\gamma_n^*(1)])^2 \, \mathrm{Pr}_{G_{n, p}}(G)$. -/
theorem dagReachVar_eq_sum_digraph (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachVar n hn hp0 hp1 =
      ∑ G : Digraph (Fin n),
        ((dagReachCount n hn G : ℝ) - dagReachMean n hn hp0 hp1) ^ 2 *
          (gnpDagPMF n hp0 hp1 G).toReal :=
  sum_Icc_mul_toReal_dagReachPMF hn hp0 hp1
    (fun h ↦ ((h : ℝ) - dagReachMean n hn hp0 hp1) ^ 2)

/-- Expectation recurrence at $n = 0$: $\sum_{h = 1}^0 h \, \mathrm{Pr}(\gamma_0^*(1) = h) = 0$. -/
theorem dagReachExpectation_zero (q : ℝ) :
    (∑ h ∈ Finset.Icc (1 : ℕ) 0, (h : ℝ) * dagReachProb q 0 h) = 0 := by
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Andrews--Crippa--Simon recurrence for the random acyclic digraph reachability expectation:
$E_{n + 1} = 1 + (1 - q^n) E_n$. -/
theorem dagReachExpectation_succ (q : ℝ) (n : ℕ) :
    (∑ h ∈ Finset.Icc 1 (n + 1), (h : ℝ) * dagReachProb q (n + 1) h) =
      1 + (1 - q ^ n) * ∑ h ∈ Finset.Icc 1 n, (h : ℝ) * dagReachProb q n h := by
  rcases n with _ | n
  · simp [dagReachProb_def]
  · rw [sum_Icc_one_succ (fun h ↦ (h : ℝ) * dagReachProb q (n + 1 + 1) h) (n + 1)]
    have h1 : ((1 : ℕ) : ℝ) * dagReachProb q (n + 1 + 1) 1 = q ^ (n + 1) := by
      simp [dagReachProb_def]
    have hrest : (∑ m ∈ Finset.Icc 1 (n + 1), ((m + 1 : ℕ) : ℝ) *
          dagReachProb q (n + 1 + 1) (m + 1)) =
        (1 - q ^ (n + 1)) * (∑ m ∈ Finset.Icc 1 (n + 1), (m : ℝ) * dagReachProb q (n + 1) m +
          ∑ m ∈ Finset.Icc 1 (n + 1), dagReachProb q (n + 1) m) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [dagReachProb_succ_succ q hm.1 hm.2]
      push_cast
      ring
    rw [h1, hrest, sum_dagReachProb_eq_one q (Nat.succ_pos n)]
    ring

/-- Andrews--Crippa--Simon constant-forcing ($f(n) = 1$) recurrence for the genuine expectation
`dagReachMean`:
$\mathbb{E}[\gamma_{n + 1}^*(1)] = 1 + (1 - (1 - p)^n) \mathbb{E}[\gamma_n^*(1)]$. -/
theorem dagReachMean_succ {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachMean (n + 1) (Nat.le_succ_of_le hn) hp0 hp1 =
      1 + (1 - (1 - p) ^ n) * dagReachMean n hn hp0 hp1 := by
  simp_rw [dagReachMean_def, dagReachPMF_toReal_eq_dagReachProb]
  exact dagReachExpectation_succ (1 - p) n

private lemma dagReachProb_eq_qPochhammer (q : ℝ) {n k : ℕ} (hk : k ≤ n) :
    dagReachProb q (n + 1) (n + 1 - k) =
      q ^ k * TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) := by
  have hcond : 1 ≤ n + 1 - k ∧ n + 1 - k ≤ n + 1 := ⟨by omega, by omega⟩
  simp only [dagReachProb_def, hcond, and_self, ↓reduceIte]
  rw [show n + 1 - (n + 1 - k) = k by omega, show n + 1 - k - 1 = n - k by omega,
    TauCeti.qPochhammer_def]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ n - k - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro r hr; rw [Finset.mem_range] at hr; exact ⟨n - k - r, by simp; omega, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj
    rw [← pow_add, show k + 1 + (n - k - j) = n + 1 - j by omega]

private lemma qPochhammer_le_one_of_lt {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) : TauCeti.qPochhammer a q m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have hpow_le : a * q ^ m ≤ 1 :=
      (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1)).trans ha1.le
    calc TauCeti.qPochhammer a q m * (1 - a * q ^ m)
        ≤ 1 * (1 - a * q ^ m) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hpow_le)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left
          (sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hq0 m))) zero_le_one
      _ = 1 := one_mul 1

/-- Dominated-convergence theorem for all complement moments of $\gamma_n^*(1)$:
for every $m \in \mathbb{N}$ and $p \in (0, 1)$ with $q = 1 - p$,
$$\lim_{n \to \infty} \mathbb{E}\!\left[\bigl(n + 1 - \gamma_{n + 1}^*(1)\bigr)^m\right] =
\sum_{k = 0}^\infty k^m q^k (q^{k + 1}; q)_\infty.$$ -/
theorem tendsto_sub_dagReachCount_moment (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q : ℝ := 1 - p
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ h ∈ Finset.Icc 1 (n + 1),
        (((n + 1 : ℝ) - h) ^ m) * (dagReachPMF (n + 1) (Nat.succ_pos n) hp0.le hp1.le h).toReal)
      Filter.atTop
      (nhds (∑' k : ℕ, (k : ℝ) ^ m * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q)) := by
  intro q
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  let f : ℕ → ℕ → ℝ := fun n k ↦
    if k ≤ n then (k : ℝ) ^ m * q ^ k * TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) else 0
  have hsum_eq : ∀ n : ℕ,
      (∑ h ∈ Finset.Icc 1 (n + 1),
        (((n + 1 : ℝ) - h) ^ m) *
          (dagReachPMF (n + 1) (Nat.succ_pos n) hp0.le hp1.le h).toReal) =
        ∑' k : ℕ, f n k := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [f, show ¬ (k ≤ n) by omega]]
    refine Finset.sum_bij (fun h _ ↦ n + 1 - h) ?_ ?_ ?_ ?_
    · intro h hh; rw [Finset.mem_Icc] at hh; rw [Finset.mem_range]; omega
    · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Icc] at hh₁ hh₂; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨n + 1 - k, by simp; omega, by omega⟩
    · intro h hh
      rw [Finset.mem_Icc] at hh
      have hkn : n + 1 - h ≤ n := by omega
      have hsub : ((n + 1 : ℝ) - (h : ℝ)) = ((n + 1 - h : ℕ) : ℝ) := by
        rw [Nat.cast_sub hh.2, Nat.cast_add, Nat.cast_one]
      rw [hsub, dagReachPMF_toReal_eq_dagReachProb (Nat.succ_pos n) hp0.le hp1.le h]
      have hprob := dagReachProb_eq_qPochhammer q hkn
      rw [show n + 1 - (n + 1 - h) = h by omega] at hprob
      change ((n + 1 - h : ℕ) : ℝ) ^ m * dagReachProb q (n + 1) h = f n (n + 1 - h)
      rw [hprob]
      simp only [f, hkn, ↓reduceIte]
      ring
  simp_rw [hsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (summable_pow_mul_geometric_of_norm_lt_one m hq_norm) ?_ ?_
  · intro k
    have ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (q ^ (k + 1)) q (n - k))
        Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ (k + 1)) q)) :=
      (TauCeti.tendsto_qPochhammer hq_norm (q ^ (k + 1))).comp (tendsto_sub_atTop_nat k)
    refine ((tendsto_const_nhds (x := (k : ℝ) ^ m * q ^ k)).mul ht).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    simp [f, hn]
  · refine Filter.Eventually.of_forall fun n k ↦ ?_
    dsimp only [f]
    split_ifs with hkn
    · have hqp_pos : 0 < TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) :=
        TauCeti.qPochhammer_pos (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)) hq0.le hq1.le _
      have hqp_le : TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) ≤ 1 :=
        qPochhammer_le_one_of_lt (pow_nonneg hq0.le _)
          (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)) hq0.le hq1.le (n - k)
      have hnonneg : 0 ≤ (k : ℝ) ^ m * q ^ k * TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) :=
        mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m) (pow_nonneg hq0.le k)) hqp_pos.le
      rw [Real.norm_of_nonneg hnonneg]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m)
        (pow_nonneg hq0.le k)) hqp_le
    · rw [norm_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m) (pow_nonneg hq0.le k)

private lemma ofReal_qPochhammerInf {a q : ℝ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have h1 : Filter.Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ))
      Filter.atTop (nhds ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  have h2 : Filter.Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦ by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma real_tsum_cast_eq_complex {f : ℕ → ℝ} (hf : Summable fun n : ℕ ↦ ‖f n‖) :
    ((∑' n : ℕ, f n : ℝ) : ℂ) = ∑' n : ℕ, (f n : ℂ) :=
  (Complex.ofRealCLM.hasSum hf.of_norm.hasSum).unique
    (Summable.of_norm (by simpa [Complex.norm_real] using hf)).hasSum

private lemma summable_norm_pow_mul_qPochhammerInf (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦
      ‖(k : ℝ) ^ m * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q‖ := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  let C : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖))
  have hqp_bd : ∀ k : ℕ, ‖TauCeti.qPochhammerInf (q ^ (k + 1)) q‖ ≤ C := fun k ↦ by
    have h1 : ‖1 - q ^ (k + 1)‖ ≤ 2 := by
      calc ‖1 - q ^ (k + 1)‖ ≤ ‖(1 : ℝ)‖ + ‖q ^ (k + 1)‖ := norm_sub_le _ _
        _ = 1 + ‖q‖ ^ (k + 1) := by rw [norm_one, norm_pow]
        _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg q) hq_norm.le (n := k + 1)]
        _ = 2 := by norm_num
    have h2 : ‖q‖ * ‖q ^ (k + 1)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) := by
      rw [norm_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq_norm.le))
        (sub_pos.mpr hq_norm).le
    exact (TauCeti.norm_qPochhammerInf_le hq_norm _).trans
      (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))
  refine ((summable_pow_mul_geometric_of_norm_lt_one m hq_norm).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  simp_rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hq0.le]
  calc (k : ℝ) ^ m * q ^ k * ‖TauCeti.qPochhammerInf (q ^ (k + 1)) q‖
      ≤ (k : ℝ) ^ m * q ^ k * C := mul_le_mul_of_nonneg_left (hqp_bd k) (by positivity)
    _ = C * ((k : ℝ) ^ m * q ^ k) := by ring

private lemma uchimuraM_ofReal_eq (m : ℕ) (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((∑' k : ℕ, (k : ℝ) ^ m * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q : ℝ) : ℂ) =
      uchimuraM m 1 (q : ℂ) := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs := summable_norm_pow_mul_qPochhammerInf m hq0 hq1
  rw [hs.of_norm.tsum_eq_zero_add]
  have hm0 : m ≠ 0 := by omega
  simp only [Nat.cast_zero, zero_pow hm0, zero_mul, zero_add]
  rw [real_tsum_cast_eq_complex ((summable_nat_add_iff 1).2 hs), uchimuraM_def]
  refine tsum_congr fun k ↦ ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ofReal_qPochhammerInf hq_norm, one_pow, mul_one]
  rw [show k + 1 + 1 = k + 2 by omega]
  push_cast
  rfl

private lemma summable_norm_sigma_mul_pow (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦ ‖(ArithmeticFunction.sigma m (k + 1) : ℝ) * q ^ (k + 1)‖ := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ (m + 1)) * q ^ (k + 1) := by
    have hbase := summable_pow_mul_geometric_of_norm_lt_one (m + 1) hq_norm
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hsig_le : (ArithmeticFunction.sigma m (k + 1) : ℝ) ≤ (k + 1 : ℝ) ^ (m + 1) := by
    exact_mod_cast (by
      rw [ArithmeticFunction.sigma_apply]
      calc
        ∑ d ∈ (k + 1).divisors, d ^ m
          ≤ ∑ _d ∈ (k + 1).divisors, (k + 1) ^ m := Finset.sum_le_sum fun d hd ↦
            Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)) m
        _ = (k + 1).divisors.card * (k + 1) ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (k + 1) * (k + 1) ^ m := by gcongr; exact Nat.card_divisors_le_self (k + 1)
        _ = (k + 1) ^ (m + 1) := by rw [pow_succ'] :
      ArithmeticFunction.sigma m (k + 1) ≤ (k + 1) ^ (m + 1))
  exact mul_le_mul_of_nonneg_right hsig_le (pow_nonneg hq0.le _)

private lemma divisorK_ofReal_eq (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((∑' k : ℕ, (ArithmeticFunction.sigma m (k + 1) : ℝ) * q ^ (k + 1) : ℝ) : ℂ) =
      divisorK (m + 1) 1 (q : ℂ) := by
  rw [real_tsum_cast_eq_complex (summable_norm_sigma_mul_pow m hq0 hq1), divisorK_def]
  refine tsum_congr fun k ↦ ?_
  simp only [Nat.add_sub_cancel, weightedDivisorSum_one_right, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]

/-- Asymptotic expectation gap for the genuine $G_{n, p}$ reachability mean: for $0 < p < 1$
with $q = 1 - p$,
$$\lim_{n \to \infty} \bigl(n + 1 - \mathbb{E}[\gamma_{n + 1}^*(1)]\bigr) =
\sum_{m = 1}^\infty d(m) q^m.$$ -/
theorem tendsto_sub_dagReachMean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n + 1 : ℝ) - dagReachMean (n + 1) (Nat.succ_pos n) hp0.le hp1.le)
      Filter.atTop
      (nhds (∑' m : ℕ, ((m + 1).divisors.card : ℝ) * (1 - p) ^ (m + 1))) := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hmom := tendsto_sub_dagReachCount_moment 1 hp0 hp1
  have hrew : ∀ n : ℕ,
      (n + 1 : ℝ) - dagReachMean (n + 1) (Nat.succ_pos n) hp0.le hp1.le =
        ∑ h ∈ Finset.Icc 1 (n + 1),
          (((n + 1 : ℝ) - h) ^ 1) *
            (dagReachPMF (n + 1) (Nat.succ_pos n) hp0.le hp1.le h).toReal := by
    intro n
    simp only [pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_toReal_dagReachPMF_eq_one (Nat.succ_pos n) hp0.le hp1.le, mul_one, dagReachMean_def]
  have hlim_eq :
      (∑' k : ℕ, (k : ℝ) ^ 1 * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q) =
        ∑' m : ℕ, ((m + 1).divisors.card : ℝ) * q ^ (m + 1) := by
    apply Complex.ofReal_injective
    rw [uchimuraM_ofReal_eq 1 le_rfl hq0 hq1, uchimuraM_one_one hqC, ← divisorK_ofReal_eq 0 hq0 hq1]
    simp only [ArithmeticFunction.sigma_zero_apply]
  rw [show (∑' m : ℕ, ((m + 1).divisors.card : ℝ) * (1 - p) ^ (m + 1)) =
    ∑' k : ℕ, (k : ℝ) ^ 1 * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q from hlim_eq.symm]
  exact hmom.congr fun n ↦ (hrew n).symm

/-- Asymptotic expectation gap for the Simon--Crippa--Collenberg random acyclic digraph model:
for $0 < q < 1$,
$\lim_{n \to \infty} (n - E(\gamma_n^*(1))) = \sum_{n = 1}^\infty d(n) q^n$. -/
theorem tendsto_sub_dagReach_expectation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) - ∑ h ∈ Finset.Icc 1 n, (h : ℝ) * dagReachProb q n h)
      Filter.atTop
      (nhds (∑' m : ℕ, ((m + 1).divisors.card : ℝ) * q ^ (m + 1))) := by
  have hp0 : 0 < 1 - q := sub_pos.mpr hq1
  have hp1 : 1 - q < 1 := sub_lt_self 1 hq0
  have hmean := tendsto_sub_dagReachMean hp0 hp1
  simp only [sub_sub_cancel] at hmean
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine hmean.congr fun n ↦ ?_
  simp only [dagReachMean_def, dagReachPMF_toReal_eq_dagReachProb, sub_sub_cancel, Nat.cast_add,
    Nat.cast_one]

private lemma dagReachVar_eq_moment_sub_sq (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    dagReachVar n hn hp0 hp1 =
      (∑ h ∈ Finset.Icc 1 n, ((n : ℝ) - h) ^ 2 * (dagReachPMF n hn hp0 hp1 h).toReal) -
        ((n : ℝ) - dagReachMean n hn hp0 hp1) ^ 2 := by
  rw [dagReachVar_def]
  have hsum1 : (∑ h ∈ Finset.Icc 1 n, (dagReachPMF n hn hp0 hp1 h).toReal) = 1 :=
    sum_toReal_dagReachPMF_eq_one hn hp0 hp1
  have hsum_sub :
      (∑ h ∈ Finset.Icc 1 n, ((n : ℝ) - h) * (dagReachPMF n hn hp0 hp1 h).toReal) =
        (n : ℝ) - dagReachMean n hn hp0 hp1 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one, dagReachMean_def]
  set μ := dagReachMean n hn hp0 hp1
  have hsq : ∀ h : ℕ, ((h : ℝ) - μ) ^ 2 * (dagReachPMF n hn hp0 hp1 h).toReal =
      ((n : ℝ) - μ) ^ 2 * (dagReachPMF n hn hp0 hp1 h).toReal -
        2 * ((n : ℝ) - μ) * (((n : ℝ) - h) * (dagReachPMF n hn hp0 hp1 h).toReal) +
        ((n : ℝ) - h) ^ 2 * (dagReachPMF n hn hp0 hp1 h).toReal := fun h ↦ by ring
  rw [Finset.sum_congr rfl fun h _ ↦ hsq h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum1, hsum_sub]
  ring

/-- **Andrews--Crippa--Simon asymptotic variance**: for every $0 < p < 1$ with $q = 1 - p$,
$$\lim_{n \to \infty} \mathrm{Var}(\gamma_{n + 1}^*(1)) = \sum_{m = 1}^\infty \sigma_1(m) q^m.$$
-/
theorem tendsto_dagReachVar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ dagReachVar (n + 1) (Nat.succ_pos n) hp0.le hp1.le)
      Filter.atTop
      (nhds (∑' m : ℕ, (ArithmeticFunction.sigma 1 (m + 1) : ℝ) * (1 - p) ^ (m + 1))) := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hm2 := tendsto_sub_dagReachCount_moment 2 hp0 hp1
  have hm1 := tendsto_sub_dagReachCount_moment 1 hp0 hp1
  have hmean_rew : ∀ n : ℕ,
      (n + 1 : ℝ) - dagReachMean (n + 1) (Nat.succ_pos n) hp0.le hp1.le =
        ∑ h ∈ Finset.Icc 1 (n + 1),
          (((n + 1 : ℝ) - h) ^ 1) *
            (dagReachPMF (n + 1) (Nat.succ_pos n) hp0.le hp1.le h).toReal := by
    intro n
    simp only [pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_toReal_dagReachPMF_eq_one (Nat.succ_pos n) hp0.le hp1.le, mul_one, dagReachMean_def]
  have hvar_lim := hm2.sub (hm1.pow 2)
  have hvar_eq : ∀ n : ℕ,
      dagReachVar (n + 1) (Nat.succ_pos n) hp0.le hp1.le =
        (∑ h ∈ Finset.Icc 1 (n + 1),
            (((n + 1 : ℝ) - h) ^ 2) *
              (dagReachPMF (n + 1) (Nat.succ_pos n) hp0.le hp1.le h).toReal) -
          (∑ h ∈ Finset.Icc 1 (n + 1),
            (((n + 1 : ℝ) - h) ^ 1) *
              (dagReachPMF (n + 1) (Nat.succ_pos n) hp0.le hp1.le h).toReal) ^ 2 := by
    intro n
    rw [dagReachVar_eq_moment_sub_sq (n + 1) (Nat.succ_pos n) hp0.le hp1.le, ← hmean_rew n]
    simp [Nat.cast_add, Nat.cast_one]
  have hlim_eq :
      (∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q) -
          (∑' k : ℕ, (k : ℝ) ^ 1 * q ^ k * TauCeti.qPochhammerInf (q ^ (k + 1)) q) ^ 2 =
        ∑' m : ℕ, (ArithmeticFunction.sigma 1 (m + 1) : ℝ) * q ^ (m + 1) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, Complex.ofReal_pow, uchimuraM_ofReal_eq 2 (by norm_num) hq0 hq1,
      uchimuraM_ofReal_eq 1 le_rfl hq0 hq1, divisorK_ofReal_eq 1 hq0 hq1,
      uchimuraM_one_eq_completeBellPoly (by norm_num) hqC, completeBellPoly_two,
      uchimuraM_one_one hqC]
    ring
  simp_rw [hvar_eq]
  rwa [hlim_eq] at hvar_lim

end MomentsAndLimits

/-! ### Concrete non-vacuity evaluations -/

section NonVacuity

/-- Concrete non-vacuity evaluation on $G_{2, p}$: $\mathrm{Pr}(\gamma_2^*(1) = 1) = 1 - p$. -/
theorem dagReachPMF_two_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (dagReachPMF 2 (by omega) hp0 hp1 1).toReal = 1 - p := by
  rw [dagReachPMF_toReal_eq_dagReachProb (by omega) hp0 hp1 1]
  simp [dagReachProb_def]

/-- Concrete non-vacuity evaluation on $G_{2, p}$: $\mathrm{Pr}(\gamma_2^*(1) = 2) = p$. -/
theorem dagReachPMF_two_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (dagReachPMF 2 (by omega) hp0 hp1 2).toReal = p := by
  rw [dagReachPMF_toReal_eq_dagReachProb (by omega) hp0 hp1 2]
  simp [dagReachProb_def]

/-- Concrete non-vacuity evaluation at $n = 1$: $\mathbb{E}[\gamma_1^*(1)] = 1$. -/
theorem dagReachMean_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachMean 1 (le_refl 1) hp0 hp1 = 1 := by
  rw [dagReachMean_def, Finset.Icc_self, Finset.sum_singleton,
    dagReachPMF_toReal_eq_dagReachProb (le_refl 1) hp0 hp1 1]
  simp [dagReachProb_def]

/-- Concrete non-vacuity evaluation at $n = 1$: $\mathrm{Var}(\gamma_1^*(1)) = 0$. -/
theorem dagReachVar_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dagReachVar 1 (le_refl 1) hp0 hp1 = 0 := by
  rw [dagReachVar_def, Finset.Icc_self, Finset.sum_singleton, dagReachMean_one hp0 hp1]
  simp

end NonVacuity

end Papers.arxiv_2405_01877
