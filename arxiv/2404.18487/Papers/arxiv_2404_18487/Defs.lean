module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang,
   "Exponential synchronization of the Kuramoto model with inertia and frustration under
   locally coupled network", arXiv:2404.18487 (v1), https://arxiv.org/abs/2404.18487.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.WeightedGraph.Covering
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Inertial Frustrated Kuramoto Model on Locally Coupled Networks: Core Definitions

Core network quantities, ODE solution predicates, energy functionals, and parameter
assumptions for the second-order Kuramoto model with inertia $m > 0$ and frustration
$\alpha \in (0, \pi / 2)$ on a symmetric weighted network $A \in \mathbb{R}^{N \times N}$,
formalized from Tingting Zhu and Xiongtao Zhang, *Exponential synchronization of the Kuramoto
model with inertia and frustration under locally coupled network* (`arXiv:2404.18487v1`).

## Main declarations

- **Network edge sets and graph invariants**: `Papers.arxiv_2404_18487.edgeFinset`,
  `Papers.arxiv_2404_18487.complEdgeFinset`, `Papers.arxiv_2404_18487.complEdgeCard`,
  `Papers.arxiv_2404_18487.graphDiam`, `Papers.arxiv_2404_18487.graphLambda`,
  `Papers.arxiv_2404_18487.reachable_loopFreeSupportGraph_iff`,
  `Papers.arxiv_2404_18487.maxWeight`, `Papers.arxiv_2404_18487.minWeight`,
  `Papers.arxiv_2404_18487.edgeFinset_nonempty_of_connected`.
- **Diameters and natural frequency spread**: `Papers.arxiv_2404_18487.pairDiam`,
  `Papers.arxiv_2404_18487.natFreqSpread`.
- **ODE solutions and synchronization**: `Papers.arxiv_2404_18487.IsInertialKuramotoSol`,
  `Papers.arxiv_2404_18487.IsInertialKuramotoInit`, `Papers.arxiv_2404_18487.IsCompleteFreqSync`,
  `Papers.arxiv_2404_18487.IsFreqDynamicsSol`.
- **Energy functionals and parameter regimes**: `Papers.arxiv_2404_18487.phaseEnergy`,
  `Papers.arxiv_2404_18487.freqEnergy`, `Papers.arxiv_2404_18487.phaseBoundConst`,
  `Papers.arxiv_2404_18487.phaseEntryTime`, `Papers.arxiv_2404_18487.PhaseBoundAssumption`,
  `Papers.arxiv_2404_18487.KuramotoSyncAssumption`.

## Source correspondence

- Section 1, Eq. (1.1): `Papers.arxiv_2404_18487.IsInertialKuramotoSol`.
- Section 1, Eq. (1.2): `Papers.arxiv_2404_18487.IsInertialKuramotoInit`.
- Section 2.2, Eq. (2.1): `Papers.arxiv_2404_18487.graphDiam`,
  `Papers.arxiv_2404_18487.complEdgeCard`, `Papers.arxiv_2404_18487.graphLambda`.
- Section 2.3, Eq. (2.2): `Papers.arxiv_2404_18487.phaseEnergy`.
- Section 4, Eq. (4.3): `Papers.arxiv_2404_18487.freqEnergy`.
- Section 4, Eq. (4.1): `Papers.arxiv_2404_18487.IsFreqDynamicsSol`.
- Section 2.3, Assumption $(\mathcal{A})$ Eqs. (2.3)–(2.8):
  `Papers.arxiv_2404_18487.phaseBoundConst`, `Papers.arxiv_2404_18487.PhaseBoundAssumption`,
  `Papers.arxiv_2404_18487.KuramotoSyncAssumption`.
- Section 3.3, finite-time phase contraction threshold: `Papers.arxiv_2404_18487.phaseEntryTime`.
- Section 2.1, Definitions 2.1–2.2 (path reachability and asymptotic frequency synchronization):
  `Papers.arxiv_2404_18487.reachable_loopFreeSupportGraph_iff`,
  `Papers.arxiv_2404_18487.IsCompleteFreqSync`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18487

/-! ### Edge Sets, Graph Diameter, and Weight Bounds -/

/-- The directed edge set $E = \{(i, j) \mid A_{ij} > 0\} \subseteq \mathrm{Fin}\,N \times
\mathrm{Fin}\,N$ of a real interaction matrix $A$. -/
noncomputable def edgeFinset {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Finset (Fin N × Fin N) :=
  @Finset.filter (Fin N × Fin N) (fun p ↦ 0 < A p.1 p.2) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `edgeFinset`. -/
lemma edgeFinset_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    edgeFinset A =
      @Finset.filter (Fin N × Fin N) (fun p ↦ 0 < A p.1 p.2) (Classical.decPred _) Finset.univ :=
  rfl

/-- The complement edge set $E^c = (\mathrm{Fin}\,N \times \mathrm{Fin}\,N) \setminus E$. -/
noncomputable def complEdgeFinset {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Finset (Fin N × Fin N) :=
  Finset.univ \ edgeFinset A

/-- Definitional unfolding of `complEdgeFinset`. -/
lemma complEdgeFinset_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    complEdgeFinset A = Finset.univ \ edgeFinset A :=
  rfl

/-- Membership characterization for `edgeFinset`. -/
@[simp, grind =]
lemma mem_edgeFinset {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {p : Fin N × Fin N} :
    p ∈ edgeFinset A ↔ 0 < A p.1 p.2 := by
  rw [edgeFinset_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Membership characterization for `complEdgeFinset`. -/
@[simp, grind =]
lemma mem_complEdgeFinset {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {p : Fin N × Fin N} :
    p ∈ complEdgeFinset A ↔ ¬ (0 < A p.1 p.2) := by
  rw [complEdgeFinset_def, Finset.mem_sdiff, mem_edgeFinset]
  simp only [Finset.mem_univ, true_and]

/-- The edge set and its complement are disjoint. -/
lemma disjoint_edgeFinset_complEdgeFinset {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Disjoint (edgeFinset A) (complEdgeFinset A) := by
  rw [complEdgeFinset_def]
  exact disjoint_sdiff_self_right

/-- The union of `edgeFinset A` and `complEdgeFinset A` is `Finset.univ`. -/
lemma union_edgeFinset_complEdgeFinset {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    edgeFinset A ∪ complEdgeFinset A = Finset.univ := by
  rw [complEdgeFinset_def]
  exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- The cardinality $|E^c|$ of the complement of the edge set in
$\mathrm{Fin}\,N \times \mathrm{Fin}\,N$. -/
noncomputable def complEdgeCard {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℕ :=
  (complEdgeFinset A).card

/-- Definitional unfolding of `complEdgeCard`. -/
lemma complEdgeCard_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    complEdgeCard A = (complEdgeFinset A).card :=
  rfl

/-- Graph diameter $r = \max_{i,j} r_{ij}$ of the loop-free support graph of $A$. -/
noncomputable def graphDiam {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) : ℕ :=
  (WeightedGraph.loopFreeSupportGraph A hA).diam

/-- Definitional unfolding of `graphDiam`. -/
lemma graphDiam_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) :
    graphDiam A hA = (WeightedGraph.loopFreeSupportGraph A hA).diam :=
  rfl

/-- Graph connectivity comparison constant $\Lambda_1 = (1 + r |E^c|)^{-1}$. -/
noncomputable def graphLambda {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) : ℝ :=
  (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹

/-- Definitional unfolding of `graphLambda`. -/
lemma graphLambda_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) :
    graphLambda A hA = (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ))⁻¹ :=
  rfl

/-- Strict positivity of the denominator $1 + r |E^c|$ appearing in `graphLambda`. -/
lemma one_add_graphDiam_mul_complEdgeCard_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) :
    0 < 1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) := by
  positivity

/-- Strict positivity of the graph comparison constant $\Lambda_1$. -/
lemma graphLambda_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) : 0 < graphLambda A hA := by
  rw [graphLambda_def]
  exact inv_pos.mpr (one_add_graphDiam_mul_complEdgeCard_pos A hA)

/-- Reachability in the loop-free combinatorial support graph is equivalent to the existence
of a finite vertex sequence from $i$ to $j$ whose consecutive pairs lie in `edgeFinset A`. -/
theorem reachable_loopFreeSupportGraph_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) (i j : Fin N) :
    (WeightedGraph.loopFreeSupportGraph A hA).Reachable i j ↔
      ∃ (k : ℕ) (v : Fin (k + 1) → Fin N),
        v 0 = i ∧ v (Fin.last k) = j ∧ ∀ s : Fin k, (v s.castSucc, v s.succ) ∈ edgeFinset A := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.length, fun s ↦ w.getVert s.val, w.getVert_zero, ?_, fun s ↦ ?_⟩
    · simp only [Fin.val_last, SimpleGraph.Walk.getVert_length]
    · have hadj : (WeightedGraph.loopFreeSupportGraph A hA).Adj
          (w.getVert s.val) (w.getVert (s.val + 1)) :=
        w.adj_getVert_succ s.isLt
      have hpos : 0 < A (w.getVert s.val) (w.getVert (s.val + 1)) :=
        ((WeightedGraph.loopFreeSupportGraph_adj A hA _ _).mp hadj).2
      simpa only [mem_edgeFinset, Fin.val_castSucc, Fin.val_succ] using hpos
  · rintro ⟨k, v, hv0, hvk, hstep⟩
    induction k generalizing i with
    | zero =>
      have hlast : (0 : Fin 1) = Fin.last 0 := rfl
      have hij : i = j := by rw [← hv0, hlast, hvk]
      subst hij
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      let i₁ : Fin N := v (0 : Fin (k + 1)).succ
      let v' : Fin (k + 1) → Fin N := fun s ↦ v s.succ
      have hv'0 : v' 0 = i₁ := rfl
      have hv'last : v' (Fin.last k) = j := by
        simpa only [v', Fin.succ_last] using hvk
      have hv'step : ∀ s : Fin k, (v' s.castSucc, v' s.succ) ∈ edgeFinset A := by
        intro s
        have hcs : s.castSucc.succ = s.succ.castSucc :=
          Fin.ext (by simp)
        simpa only [v', hcs] using hstep s.succ
      have hreach_tail : (WeightedGraph.loopFreeSupportGraph A hA).Reachable i₁ j :=
        ih i₁ v' hv'0 hv'last hv'step
      have h0 : (i, i₁) ∈ edgeFinset A := by
        have hcs0 : (0 : Fin (k + 1)).castSucc = 0 :=
          Fin.ext (by simp)
        simpa only [i₁, hv0, hcs0] using hstep 0
      have hpos : 0 < A i i₁ := mem_edgeFinset.mp h0
      have hreach_head : (WeightedGraph.loopFreeSupportGraph A hA).Reachable i i₁ := by
        by_cases heq : i = i₁
        · subst heq
          exact SimpleGraph.Reachable.refl _
        · exact ((WeightedGraph.loopFreeSupportGraph_adj A hA i i₁).mpr ⟨heq, hpos⟩).reachable
      exact hreach_head.trans hreach_tail

/-- Upper bound $a_u = \max_{(i,j) \in E} A_{ij}$ of positive communication weights (0 if $E$
is empty). -/
noncomputable def maxWeight {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  if h : (edgeFinset A).Nonempty then
    (edgeFinset A).sup' h fun p ↦ A p.1 p.2
  else 0

/-- Definitional unfolding of `maxWeight`. -/
lemma maxWeight_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    maxWeight A =
      if h : (edgeFinset A).Nonempty then
        (edgeFinset A).sup' h fun p ↦ A p.1 p.2
      else 0 :=
  rfl

/-- Lower bound $a_l = \min_{(i,j) \in E} A_{ij}$ of positive communication weights (0 if $E$
is empty). -/
noncomputable def minWeight {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  if h : (edgeFinset A).Nonempty then
    (edgeFinset A).inf' h fun p ↦ A p.1 p.2
  else 0

/-- Definitional unfolding of `minWeight`. -/
lemma minWeight_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    minWeight A =
      if h : (edgeFinset A).Nonempty then
        (edgeFinset A).inf' h fun p ↦ A p.1 p.2
      else 0 :=
  rfl

/-- Lower weight bound $a_l$ is always nonnegative. -/
lemma minWeight_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ minWeight A := by
  rw [minWeight_def]
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro p hp
    exact le_of_lt (mem_edgeFinset.mp hp)
  · exact le_rfl

/-- Minimum positive edge weight is at most maximum positive edge weight. -/
lemma minWeight_le_maxWeight {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    minWeight A ≤ maxWeight A := by
  rw [minWeight_def, maxWeight_def]
  split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact le_trans (Finset.inf'_le (fun q : Fin N × Fin N ↦ A q.1 q.2) hp)
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ A q.1 q.2) hp)
  · exact le_rfl

/-- Upper weight bound $a_u$ is always nonnegative. -/
lemma maxWeight_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ maxWeight A :=
  le_trans (minWeight_nonneg A) (minWeight_le_maxWeight A)

/-- For a symmetric nonnegative weight matrix, every entry is bounded above by `maxWeight A`. -/
lemma weight_le_maxWeight {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) (i j : Fin N) : A i j ≤ maxWeight A := by
  by_cases hpos : 0 < A i j
  · have hmem : (i, j) ∈ edgeFinset A := mem_edgeFinset.mpr hpos
    have hne : (edgeFinset A).Nonempty := ⟨(i, j), hmem⟩
    simp only [maxWeight_def, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun p : Fin N × Fin N ↦ A p.1 p.2) hmem
  · have hzero : A i j = 0 := le_antisymm (not_lt.mp hpos) (hA.nonneg i j)
    rw [hzero]
    exact maxWeight_nonneg A

/-- Every strictly positive matrix entry is bounded below by `minWeight A`. -/
lemma minWeight_le_weight {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {i j : Fin N}
    (h : 0 < A i j) : minWeight A ≤ A i j := by
  have hmem : (i, j) ∈ edgeFinset A := mem_edgeFinset.mpr h
  have hne : (edgeFinset A).Nonempty := ⟨(i, j), hmem⟩
  simp only [minWeight_def, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ A p.1 p.2) hmem

/-- When `edgeFinset A` is nonempty, `minWeight A` is strictly positive. -/
lemma minWeight_pos_of_nonempty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hne : (edgeFinset A).Nonempty) : 0 < minWeight A := by
  simp only [minWeight_def, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  intro p hp
  exact mem_edgeFinset.mp hp

/-- When `edgeFinset A` is nonempty, `maxWeight A` is strictly positive. -/
lemma maxWeight_pos_of_nonempty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hne : (edgeFinset A).Nonempty) : 0 < maxWeight A :=
  lt_of_lt_of_le (minWeight_pos_of_nonempty hne) (minWeight_le_maxWeight A)

/-- When `edgeFinset A` is empty, `minWeight A` equals $0$. -/
lemma minWeight_eq_zero_of_not_nonempty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (h : ¬ (edgeFinset A).Nonempty) : minWeight A = 0 := by
  simp only [minWeight_def, h, ↓reduceDIte]

/-- If the loop-free support graph of $A$ is connected on $N \ge 2$ vertices, then
`edgeFinset A` is nonempty. -/
theorem edgeFinset_nonempty_of_connected {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected) (hN : 2 ≤ N) :
    (edgeFinset A).Nonempty := by
  have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨u, v, huv⟩ := exists_pair_ne (Fin N)
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ =>
    have hz : 0 < A u z := ((WeightedGraph.loopFreeSupportGraph_adj A hA u z).mp hadj).2
    exact ⟨(u, z), mem_edgeFinset.mpr hz⟩

/-! ### Pairwise Diameters and Natural Frequency Spread -/

/-- Pairwise diameter $D(x) = \max_{i,j} |x_i - x_j|$ (and $0$ when $N = 0$). -/
noncomputable def pairDiam {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    Finset.univ.sup' h fun p ↦ |x p.1 - x p.2|
  else 0

/-- Definitional unfolding of `pairDiam`. -/
lemma pairDiam_def {N : ℕ} (x : Fin N → ℝ) :
    pairDiam x =
      if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
        Finset.univ.sup' h fun p ↦ |x p.1 - x p.2|
      else 0 :=
  rfl

/-- The pairwise diameter `pairDiam x` is nonnegative. -/
lemma pairDiam_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ pairDiam x := by
  rw [pairDiam_def]
  split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ |x q.1 - x q.2|) hp)
  · exact le_rfl

/-- Every pairwise difference $|x_i - x_j|$ is bounded above by `pairDiam x`. -/
lemma abs_sub_le_pairDiam {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    |x i - x j| ≤ pairDiam x := by
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  simp only [pairDiam_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun q : Fin N × Fin N ↦ |x q.1 - x q.2|) (Finset.mem_univ (i, j))

/-- Characterization of `pairDiam x ≤ C` for `0 ≤ C`. -/
@[simp, grind =]
lemma pairDiam_le_iff {N : ℕ} {x : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    pairDiam x ≤ C ↔ ∀ i j : Fin N, |x i - x j| ≤ C := by
  constructor
  · intro h i j
    exact le_trans (abs_sub_le_pairDiam x i j) h
  · intro h
    rw [pairDiam_def]
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro p _
      exact h p.1 p.2
    · exact hC

/-- Characterization of `pairDiam x < C` for `0 < C`. -/
@[simp, grind =]
lemma pairDiam_lt_iff {N : ℕ} {x : Fin N → ℝ} {C : ℝ} (hC : 0 < C) :
    pairDiam x < C ↔ ∀ i j : Fin N, |x i - x j| < C := by
  constructor
  · intro h i j
    exact lt_of_le_of_lt (abs_sub_le_pairDiam x i j) h
  · intro h
    rw [pairDiam_def]
    split_ifs with hne
    · rw [Finset.sup'_lt_iff]
      intro p _
      exact h p.1 p.2
    · exact hC

/-- On a subsingleton vertex type ($N \le 1$), `pairDiam x = 0`. -/
lemma pairDiam_eq_zero_of_subsingleton {N : ℕ} [Subsingleton (Fin N)] (x : Fin N → ℝ) :
    pairDiam x = 0 := by
  refine le_antisymm ?_ (pairDiam_nonneg x)
  rw [pairDiam_le_iff le_rfl]
  intro i j
  rw [Subsingleton.elim i j, sub_self, abs_zero]

/-- Natural frequency spread $D_\Omega = \sum_{i,j} (\Omega_i - \Omega_j)^2$. -/
def natFreqSpread {N : ℕ} (Ω : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) ^ 2

/-- Definitional unfolding of `natFreqSpread`. -/
lemma natFreqSpread_def {N : ℕ} (Ω : Fin N → ℝ) :
    natFreqSpread Ω = ∑ i : Fin N, ∑ j : Fin N, (Ω i - Ω j) ^ 2 :=
  rfl

/-- Expression of `natFreqSpread` as $\sum_{i,j} |\Omega_i - \Omega_j|^2$. -/
lemma natFreqSpread_eq_sum_abs_sq {N : ℕ} (Ω : Fin N → ℝ) :
    natFreqSpread Ω = ∑ i : Fin N, ∑ j : Fin N, |Ω i - Ω j| ^ 2 := by
  rw [natFreqSpread_def]
  simp only [sq_abs]

/-- Nonnegativity of `natFreqSpread Ω`. -/
lemma natFreqSpread_nonneg {N : ℕ} (Ω : Fin N → ℝ) : 0 ≤ natFreqSpread Ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Second-Order Kuramoto Dynamics and Synchronization Predicates -/

/-- A solution $(\theta, \omega)$ on $[0, \infty)$ to the second-order inertial Kuramoto system
with frustration $\alpha$ and interaction matrix $A$:
$$m \dot{\omega}_i(t) + \omega_i(t) = \Omega_i + \frac{K}{N} \sum_{l=1}^N A_{il}
  \sin(\theta_l(t) - \theta_i(t) + \alpha), \qquad \dot{\theta}_i(t) = \omega_i(t).$$ -/
def IsInertialKuramotoSol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ θ s i) (ω t i) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ ω s i)
      ((Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
        ω t i) / m) (Set.Ici 0) t

/-- Definitional unfolding of `IsInertialKuramotoSol`. -/
lemma isInertialKuramotoSol_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) :
    IsInertialKuramotoSol A m K α Ω θ ω =
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ θ s i) (ω t i) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ω s i)
          ((Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
            ω t i) / m) (Set.Ici 0) t) :=
  rfl

/-- Characterization of `IsInertialKuramotoSol`. -/
@[simp, grind =]
lemma isInertialKuramotoSol_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) :
    IsInertialKuramotoSol A m K α Ω θ ω ↔
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ θ s i) (ω t i) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ω s i)
          ((Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
            ω t i) / m) (Set.Ici 0) t) :=
  Iff.rfl

/-- At any strictly positive time $t > 0$, a solution $(\theta, \omega)$ satisfies the
two-sided phase derivative `HasDerivAt` for $\theta_i$. -/
lemma IsInertialKuramotoSol.hasDerivAt_theta {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α : ℝ} {Ω : Fin N → ℝ} {θ ω : ℝ → Fin N → ℝ}
    (hsol : IsInertialKuramotoSol A m K α Ω θ ω) {t : ℝ} (ht : 0 < t) (i : Fin N) :
    HasDerivAt (fun s ↦ θ s i) (ω t i) t :=
  ((isInertialKuramotoSol_iff A m K α Ω θ ω).mp hsol t ht.le i).1.hasDerivAt
    (Ici_mem_nhds ht)

/-- At any strictly positive time $t > 0$, a solution $(\theta, \omega)$ satisfies the
two-sided frequency derivative `HasDerivAt` for $\omega_i$. -/
lemma IsInertialKuramotoSol.hasDerivAt_omega {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α : ℝ} {Ω : Fin N → ℝ} {θ ω : ℝ → Fin N → ℝ}
    (hsol : IsInertialKuramotoSol A m K α Ω θ ω) {t : ℝ} (ht : 0 < t) (i : Fin N) :
    HasDerivAt (fun s ↦ ω s i)
      ((Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
        ω t i) / m) t :=
  ((isInertialKuramotoSol_iff A m K α Ω θ ω).mp hsol t ht.le i).2.hasDerivAt
    (Ici_mem_nhds ht)

/-- Any pair $(\theta, \omega)$ satisfying the two-sided ODE (`HasDerivAt`) for all $t \ge 0$
satisfies `IsInertialKuramotoSol`. -/
theorem isInertialKuramotoSol_of_hasDerivAt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α : ℝ} {Ω : Fin N → ℝ} {θ ω : ℝ → Fin N → ℝ}
    (h : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivAt (fun s ↦ θ s i) (ω t i) t ∧
      HasDerivAt (fun s ↦ ω s i)
        ((Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
          ω t i) / m) t) :
    IsInertialKuramotoSol A m K α Ω θ ω := by
  rw [isInertialKuramotoSol_iff]
  intro t ht i
  exact ⟨(h t ht i).1.hasDerivWithinAt, (h t ht i).2.hasDerivWithinAt⟩

/-- Equivalence between `IsInertialKuramotoSol` on $[0, \infty)$ and continuity on $[0, \infty)$
together with the two-sided ODE on $(0, \infty)$. -/
theorem isInertialKuramotoSol_iff_continuousOn_and_Ioi {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ) (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) :
    IsInertialKuramotoSol A m K α Ω θ ω ↔
      (∀ i : Fin N, ContinuousOn (fun s ↦ θ s i) (Set.Ici 0) ∧
        ContinuousOn (fun s ↦ ω s i) (Set.Ici 0)) ∧
      ∀ t > 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ θ s i) (ω t i) t ∧
        HasDerivAt (fun s ↦ ω s i)
          ((Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) -
            ω t i) / m) t := by
  constructor
  · intro hsol
    refine ⟨fun i ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
      fun t ht i ↦ ⟨hsol.hasDerivAt_theta ht i, hsol.hasDerivAt_omega ht i⟩⟩
    · exact ((isInertialKuramotoSol_iff A m K α Ω θ ω).mp hsol t ht i).1.continuousWithinAt
    · exact ((isInertialKuramotoSol_iff A m K α Ω θ ω).mp hsol t ht i).2.continuousWithinAt
  · rintro ⟨hc, hd⟩
    rw [isInertialKuramotoSol_iff]
    intro t ht i
    rcases ht.eq_or_lt with rfl | hpos
    · have hdiffθ : DifferentiableOn ℝ (fun s ↦ θ s i) (Set.Ioi 0) :=
        fun x hx ↦ (hd x hx i).1.differentiableAt.differentiableWithinAt
      have hdiffω : DifferentiableOn ℝ (fun s ↦ ω s i) (Set.Ioi 0) :=
        fun x hx ↦ (hd x hx i).2.differentiableAt.differentiableWithinAt
      have hlimθ : ContinuousWithinAt (fun s ↦ θ s i) (Set.Ioi 0) 0 :=
        ((hc i).1 0 le_rfl).mono Set.Ioi_subset_Ici_self
      have hlimω : ContinuousWithinAt (fun s ↦ ω s i) (Set.Ioi 0) 0 :=
        ((hc i).2 0 le_rfl).mono Set.Ioi_subset_Ici_self
      have htendθ : Filter.Tendsto (fun x ↦ deriv (fun s ↦ θ s i) x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (ω 0 i)) := by
        have hcont : Filter.Tendsto (fun x ↦ ω x i)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (ω 0 i)) := hlimω
        refine hcont.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hd x hx i).1.deriv.symm
      let rhs : ℝ → ℝ := fun x ↦
        (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ x l - θ x i + α) -
          ω x i) / m
      have hrhs_cont : ContinuousOn rhs (Set.Ici 0) := by
        refine (((continuousOn_const.add (continuousOn_const.mul ?_)).sub (hc i).2).div_const m)
        refine continuousOn_finsetSum Finset.univ fun l _ ↦ ?_
        refine continuousOn_const.mul (Real.continuous_sin.comp_continuousOn ?_)
        exact (((hc l).1).sub (hc i).1).add continuousOn_const
      have htendω : Filter.Tendsto (fun x ↦ deriv (fun s ↦ ω s i) x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhs 0)) := by
        have hcont : Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhs 0)) :=
          (hrhs_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self
        refine hcont.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hd x hx i).2.deriv.symm
      exact ⟨hasDerivWithinAt_Ici_of_tendsto_deriv hdiffθ hlimθ self_mem_nhdsWithin htendθ,
        hasDerivWithinAt_Ici_of_tendsto_deriv hdiffω hlimω self_mem_nhdsWithin htendω⟩
    · exact ⟨(hd t hpos i).1.hasDerivWithinAt, (hd t hpos i).2.hasDerivWithinAt⟩

/-- Initial data specification $(\theta(0), \omega(0)) = (\theta_0, \omega_0)$. -/
def IsInertialKuramotoInit {N : ℕ} (θ ω : ℝ → Fin N → ℝ) (θ₀ ω₀ : Fin N → ℝ) : Prop :=
  θ 0 = θ₀ ∧ ω 0 = ω₀

/-- Definitional unfolding of `IsInertialKuramotoInit`. -/
lemma isInertialKuramotoInit_def {N : ℕ} (θ ω : ℝ → Fin N → ℝ) (θ₀ ω₀ : Fin N → ℝ) :
    IsInertialKuramotoInit θ ω θ₀ ω₀ = (θ 0 = θ₀ ∧ ω 0 = ω₀) :=
  rfl

/-- Characterization of `IsInertialKuramotoInit`. -/
@[simp, grind =]
lemma isInertialKuramotoInit_iff {N : ℕ} (θ ω : ℝ → Fin N → ℝ) (θ₀ ω₀ : Fin N → ℝ) :
    IsInertialKuramotoInit θ ω θ₀ ω₀ ↔ θ 0 = θ₀ ∧ ω 0 = ω₀ :=
  Iff.rfl

/-- Asymptotic complete-frequency synchronization:
$\lim_{t \to \infty} |\omega_i(t) - \omega_j(t)| = 0$ for all distinct $i \ne j$. -/
def IsCompleteFreqSync {N : ℕ} (ω : ℝ → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Filter.Tendsto (fun t ↦ |ω t i - ω t j|) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsCompleteFreqSync`. -/
lemma isCompleteFreqSync_def {N : ℕ} (ω : ℝ → Fin N → ℝ) :
    IsCompleteFreqSync ω =
      (∀ i j : Fin N, i ≠ j → Filter.Tendsto (fun t ↦ |ω t i - ω t j|) Filter.atTop (nhds 0)) :=
  rfl

/-- Characterization of `IsCompleteFreqSync`. -/
@[simp, grind =]
lemma isCompleteFreqSync_iff {N : ℕ} (ω : ℝ → Fin N → ℝ) :
    IsCompleteFreqSync ω ↔
      ∀ i j : Fin N, i ≠ j → Filter.Tendsto (fun t ↦ |ω t i - ω t j|) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Differentiated frequency-acceleration dynamics on $[t_*, \infty)$ for
$(\theta, \omega, \omega')$:
$$m \dot{\omega}'_i(t) + \omega'_i(t) = \frac{K}{N} \sum_{l=1}^N A_{il}
  \cos(\theta_l(t) - \theta_i(t) + \alpha)(\omega_l(t) - \omega_i(t)).$$ -/
def IsFreqDynamicsSol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α t_star : ℝ)
    (θ ω ω' : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ≥ t_star, ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ θ s i) (ω t i) (Set.Ici t_star) t ∧
    HasDerivWithinAt (fun s ↦ ω s i) (ω' t i) (Set.Ici t_star) t ∧
    HasDerivWithinAt (fun s ↦ ω' s i)
      (((K / (N : ℝ)) * ∑ l : Fin N,
          A i l * Real.cos (θ t l - θ t i + α) * (ω t l - ω t i) - ω' t i) / m)
      (Set.Ici t_star) t

/-- Definitional unfolding of `IsFreqDynamicsSol`. -/
lemma isFreqDynamicsSol_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α t_star : ℝ)
    (θ ω ω' : ℝ → Fin N → ℝ) :
    IsFreqDynamicsSol A m K α t_star θ ω ω' =
      (∀ t ≥ t_star, ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ θ s i) (ω t i) (Set.Ici t_star) t ∧
        HasDerivWithinAt (fun s ↦ ω s i) (ω' t i) (Set.Ici t_star) t ∧
        HasDerivWithinAt (fun s ↦ ω' s i)
          (((K / (N : ℝ)) * ∑ l : Fin N,
              A i l * Real.cos (θ t l - θ t i + α) * (ω t l - ω t i) - ω' t i) / m)
          (Set.Ici t_star) t) :=
  rfl

/-- Characterization of `IsFreqDynamicsSol`. -/
@[simp, grind =]
lemma isFreqDynamicsSol_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α t_star : ℝ)
    (θ ω ω' : ℝ → Fin N → ℝ) :
    IsFreqDynamicsSol A m K α t_star θ ω ω' ↔
      (∀ t ≥ t_star, ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ θ s i) (ω t i) (Set.Ici t_star) t ∧
        HasDerivWithinAt (fun s ↦ ω s i) (ω' t i) (Set.Ici t_star) t ∧
        HasDerivWithinAt (fun s ↦ ω' s i)
          (((K / (N : ℝ)) * ∑ l : Fin N,
              A i l * Real.cos (θ t l - θ t i + α) * (ω t l - ω t i) - ω' t i) / m)
          (Set.Ici t_star) t) :=
  Iff.rfl

/-! ### Energy Functionals and Parameter Regimes -/

/-- Phase energy functional
$$\mathcal{E}_1(\theta, \omega) = 2m \sum_{i,j} (\theta_i - \theta_j)(\omega_i - \omega_j)
  + (1 - m\sqrt{K}) \sum_{i,j} (\theta_i - \theta_j)^2
  + 2m^2 \sum_{i,j} (\omega_i - \omega_j)^2.$$ -/
noncomputable def phaseEnergy {N : ℕ} (m K : ℝ) (θ ω : Fin N → ℝ) : ℝ :=
  2 * m * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) * (ω i - ω j) +
  (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
  2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2

/-- Definitional unfolding of `phaseEnergy`. -/
lemma phaseEnergy_def {N : ℕ} (m K : ℝ) (θ ω : Fin N → ℝ) :
    phaseEnergy m K θ ω =
      2 * m * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) * (ω i - ω j) +
      (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (θ i - θ j) ^ 2 +
      2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 :=
  rfl

/-- Frequency energy functional
$$\mathcal{E}_2(\omega, \omega') = 2m \sum_{i,j} (\omega_i - \omega_j)(\omega'_i - \omega'_j)
  + (1 - m\sqrt{K}) \sum_{i,j} (\omega_i - \omega_j)^2
  + 2m^2 \sum_{i,j} (\omega'_i - \omega'_j)^2.$$ -/
noncomputable def freqEnergy {N : ℕ} (m K : ℝ) (ω ω' : Fin N → ℝ) : ℝ :=
  phaseEnergy m K ω ω'

/-- Definitional unfolding of `freqEnergy`. -/
lemma freqEnergy_def {N : ℕ} (m K : ℝ) (ω ω' : Fin N → ℝ) :
    freqEnergy m K ω ω' =
      2 * m * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) * (ω' i - ω' j) +
      (1 - m * Real.sqrt K) * ∑ i : Fin N, ∑ j : Fin N, (ω i - ω j) ^ 2 +
      2 * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω' i - ω' j) ^ 2 :=
  rfl

/-- Equality relating `freqEnergy` to `phaseEnergy`. -/
lemma freqEnergy_eq_phaseEnergy {N : ℕ} (m K : ℝ) (ω ω' : Fin N → ℝ) :
    freqEnergy m K ω ω' = phaseEnergy m K ω ω' :=
  rfl

/-- Steady-state phase energy bound constant:
$$C_1 = \left[\frac{3(1 + |E^c|r) D_0}{K^{3/2} a_l \cos\alpha \sin D_0}
  + 12\frac{m}{K^{1/2}}\right] D_\Omega
  + 12 N^2 K^{1/2} a_u^2 \sin^2\alpha
    \left[\frac{(1 + |E^c|r) D_0}{a_l \cos\alpha \sin D_0} + 4mK\right].$$ -/
noncomputable def phaseBoundConst {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) (m K α D₀ : ℝ) (Ω : Fin N → ℝ) : ℝ :=
  (3 * (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
      (K ^ ((3 : ℝ) / 2) * minWeight A * Real.cos α * Real.sin D₀) +
    12 * m / K ^ ((1 : ℝ) / 2)) * natFreqSpread Ω +
  12 * (N : ℝ) ^ 2 * K ^ ((1 : ℝ) / 2) * maxWeight A ^ 2 * Real.sin α ^ 2 *
    ((1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
        (minWeight A * Real.cos α * Real.sin D₀) + 4 * m * K)

/-- Definitional unfolding of `phaseBoundConst`. -/
lemma phaseBoundConst_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) (m K α D₀ : ℝ) (Ω : Fin N → ℝ) :
    phaseBoundConst A hA m K α D₀ Ω =
      (3 * (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
          (K ^ ((3 : ℝ) / 2) * minWeight A * Real.cos α * Real.sin D₀) +
        12 * m / K ^ ((1 : ℝ) / 2)) * natFreqSpread Ω +
      12 * (N : ℝ) ^ 2 * K ^ ((1 : ℝ) / 2) * maxWeight A ^ 2 * Real.sin α ^ 2 *
        ((1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
            (minWeight A * Real.cos α * Real.sin D₀) + 4 * m * K) :=
  rfl

/-- Square-root representation of `phaseBoundConst` when $K \ge 0$. -/
theorem phaseBoundConst_eq_sqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) (m : ℝ) {K : ℝ} (hK : 0 ≤ K) (α D₀ : ℝ)
    (Ω : Fin N → ℝ) :
    phaseBoundConst A hA m K α D₀ Ω =
      (3 * (1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
          (K * Real.sqrt K * minWeight A * Real.cos α * Real.sin D₀) +
        12 * m / Real.sqrt K) * natFreqSpread Ω +
      12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * Real.sin α ^ 2 *
        ((1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)) * D₀ /
            (minWeight A * Real.cos α * Real.sin D₀) + 4 * m * K) := by
  have h12 : K ^ ((1 : ℝ) / 2) = Real.sqrt K := (Real.sqrt_eq_rpow K).symm
  have h32 : K ^ ((3 : ℝ) / 2) = K * Real.sqrt K := by
    rcases hK.eq_or_lt with rfl | hpos
    · norm_num
    · rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos,
        Real.rpow_one, h12]
  rw [phaseBoundConst_def, h12, h32]

/-- Explicit finite entry time $t_*$ into the quarter-circle phase diameter regime:
$$t_* = \max\!\left(0,\, \frac{\mathcal{E}_1(\theta_0, \omega_0) - \frac{1}{8}(D^\infty)^2}
  {\frac{1}{16}\sqrt{K}(D^\infty)^2}\right).$$ -/
noncomputable def phaseEntryTime {N : ℕ} (m K D_inf : ℝ) (θ₀ ω₀ : Fin N → ℝ) : ℝ :=
  max 0 ((phaseEnergy m K θ₀ ω₀ - (1 / 8) * D_inf ^ 2) / ((1 / 16) * Real.sqrt K * D_inf ^ 2))

/-- Definitional unfolding of `phaseEntryTime`. -/
lemma phaseEntryTime_def {N : ℕ} (m K D_inf : ℝ) (θ₀ ω₀ : Fin N → ℝ) :
    phaseEntryTime m K D_inf θ₀ ω₀ =
      max 0 ((phaseEnergy m K θ₀ ω₀ - (1 / 8) * D_inf ^ 2) /
        ((1 / 16) * Real.sqrt K * D_inf ^ 2)) :=
  rfl

/-- Nonnegativity of `phaseEntryTime`. -/
lemma phaseEntryTime_nonneg {N : ℕ} (m K D_inf : ℝ) (θ₀ ω₀ : Fin N → ℝ) :
    0 ≤ phaseEntryTime m K D_inf θ₀ ω₀ :=
  le_max_left 0 _

/-- When the initial phase energy already satisfies $\mathcal{E}_1(\theta_0, \omega_0) \le
\frac{1}{8}(D^\infty)^2$, the entry time `phaseEntryTime` is zero. -/
lemma phaseEntryTime_eq_zero_of_le {N : ℕ} {m K D_inf : ℝ} {θ₀ ω₀ : Fin N → ℝ}
    (h : phaseEnergy m K θ₀ ω₀ ≤ (1 / 8) * D_inf ^ 2) :
    phaseEntryTime m K D_inf θ₀ ω₀ = 0 := by
  rw [phaseEntryTime_def]
  have hnum : phaseEnergy m K θ₀ ω₀ - (1 / 8) * D_inf ^ 2 ≤ 0 := sub_nonpos.mpr h
  have hden : 0 ≤ (1 / 16 : ℝ) * Real.sqrt K * D_inf ^ 2 := by positivity
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum hden)

/-- Parameter assumption bundle for uniform phase-diameter boundedness and finite-time
quarter-circle contraction, combining the standing parameter ranges ($m > 0$, $K > 0$,
$\alpha \in (0, \pi / 2)$) with the phase-contraction inequalities. -/
structure PhaseBoundAssumption {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) (m K α D₀ D_inf : ℝ) (Ω θ₀ ω₀ : Fin N → ℝ) : Prop where
  /-- Positive inertia $m > 0$. -/
  hm_pos : 0 < m
  /-- Positive coupling strength $K > 0$. -/
  hK_pos : 0 < K
  /-- Positive frustration $\alpha > 0$. -/
  hα_pos : 0 < α
  /-- Frustration upper bound $\alpha < \pi / 2$. -/
  hα_lt : α < Real.pi / 2
  /-- Initial energy bound $\mathcal{E}_1(0) < \frac{1}{8} D_0^2$. -/
  hE1_init : phaseEnergy m K θ₀ ω₀ < (1 / 8) * D₀ ^ 2
  /-- Positive target phase diameter $D^\infty > 0$. -/
  hDinf_pos : 0 < D_inf
  /-- Quarter-circle target phase diameter $D^\infty < \pi / 2$. -/
  hDinf_lt : D_inf < Real.pi / 2
  /-- Positive initial phase diameter bound $D_0 > 0$. -/
  hD0_pos : 0 < D₀
  /-- Half-circle initial phase diameter bound $D_0 < \pi$. -/
  hD0_lt : D₀ < Real.pi
  /-- Ordering $D^\infty < D_0$. -/
  hDinf_lt_D0 : D_inf < D₀
  /-- Large coupling condition
  $\sqrt{K} > \frac{1 + r|E^c|}{a_l \cos\alpha} \max\{\frac{D_0}{\sin D_0},
  \frac{1}{\cos D^\infty}\}$. -/
  hK_large : ((1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) / (minWeight A * Real.cos α)) *
      max (D₀ / Real.sin D₀) (1 / Real.cos D_inf) < Real.sqrt K
  /-- Small inertia condition $m \sqrt{K} < 1 / 8$. -/
  hm_sqrtK : m * Real.sqrt K < 1 / 8
  /-- Small inertia-coupling product condition
  $m K < \frac{a_l}{a_u^2 (1 + r|E^c|) \cos\alpha} \min\{\frac{\sin D_0}{36 D_0},
  \frac{\cos D^\infty}{24}\}$. -/
  hmK : m * K < (minWeight A /
      (maxWeight A ^ 2 * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.cos α)) *
      min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24)
  /-- Asymptotic phase energy bound $C_1 < \frac{1}{16} (D^\infty)^2$. -/
  hC1 : phaseBoundConst A hA m K α D₀ Ω < (1 / 16) * D_inf ^ 2

/-- Under `PhaseBoundAssumption`, the minimum positive edge weight $a_l$ is strictly positive. -/
theorem PhaseBoundAssumption.minWeight_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hA : WeightedGraph.IsSymmWeight A} {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (h : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀) : 0 < minWeight A := by
  by_contra hnot
  have hzero : minWeight A = 0 := le_antisymm (not_lt.mp hnot) (minWeight_nonneg A)
  have hmK_pos : 0 < m * K := mul_pos h.hm_pos h.hK_pos
  have hmK := h.hmK
  rw [hzero, zero_div, zero_mul] at hmK
  linarith

/-- Under `PhaseBoundAssumption`, the interaction edge set `edgeFinset A` is nonempty. -/
theorem PhaseBoundAssumption.edgeFinset_nonempty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hA : WeightedGraph.IsSymmWeight A} {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (h : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀) : (edgeFinset A).Nonempty := by
  by_contra hne
  have hzero : minWeight A = 0 := minWeight_eq_zero_of_not_nonempty hne
  linarith [h.minWeight_pos]

/-- Under `PhaseBoundAssumption`, the maximum positive edge weight $a_u$ is strictly positive. -/
theorem PhaseBoundAssumption.maxWeight_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hA : WeightedGraph.IsSymmWeight A} {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (h : PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀) : 0 < maxWeight A :=
  maxWeight_pos_of_nonempty h.edgeFinset_nonempty

/-- Full parameter assumption bundle for exponential frequency synchronization, extending
`PhaseBoundAssumption` with small-frustration and sub-unit inertia bounds. -/
structure KuramotoSyncAssumption {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : WeightedGraph.IsSymmWeight A) (m K α D₀ D_inf : ℝ) (Ω θ₀ ω₀ : Fin N → ℝ) : Prop extends
    PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀ where
  /-- Small frustration condition
  $\sin\alpha < \frac{a_l \cos\alpha \cos D^\infty}{12 a_u (1 + r|E^c|) \sin D^\infty}$. -/
  hsinα : Real.sin α < (minWeight A * Real.cos α * Real.cos D_inf) /
      (12 * maxWeight A * (1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ)) * Real.sin D_inf)
  /-- Sub-unit inertia bound $m < 1$. -/
  hm_lt_one : m < 1
  /-- Coupling-frustration product bound $K \sin\alpha < \frac{1}{8 a_u \sin D^\infty}$. -/
  hK_sinα : K * Real.sin α < 1 / (8 * maxWeight A * Real.sin D_inf)

end Papers.arxiv_2404_18487
