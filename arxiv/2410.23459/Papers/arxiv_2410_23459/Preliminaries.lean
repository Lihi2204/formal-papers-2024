module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 9", arXiv:2410.23459 (v1), https://arxiv.org/abs/2410.23459.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Basic
public import PaperLib.Topology.Coarse.AssouadNagataProduct
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.LocalIsomorphism

/-!
# Preliminaries on Digital Images, Digital Continuity, and Digital Metric Spaces

Formalization of Section 2 ("Preliminaries") of Laurence Boxer, *Remarks on Fixed Point Assertions
in Digital Topology, 9*, arXiv:2410.23459v1 (`10-30-24.tex`,
lines 108–415), reusing canonical `PaperLib` carriers:
- `SimpleGraph.AdjOrEq` (`PaperLib.Combinatorics.VertexSpan.Basic`)
- `SimpleGraph.digitalGridGraph` (`PaperLib.Topology.Digital.GridAdjacency`)
- `SimpleGraph.IsDigitalConnected`, `SimpleGraph.DigitalContinuous`,
  `SimpleGraph.DigitalContinuousMap`, `SimpleGraph.digitalNeighborhood`
  (`PaperLib.Topology.Digital.Continuity`)
- `SimpleGraph.IsSimpleClosedCurve`
  (`PaperLib.Topology.Digital.LocalIsomorphism`)
- `Metric.IsUniformlyDiscreteSpace`, `SimpleGraph.Connected.isUniformlyDiscreteSpace_metricSpace`
  (`PaperLib.Topology.Coarse.AssouadNagataProduct`)

## Main declarations

- **Adjacency & paths (`Papers.arxiv_2410_23459`)**: `digitalGridGraph_adj_iff_cuAdj`,
  `IsDigitalIso`, `isDigitalIso_iff_bijective_and_adj_iff`,
  `digitalGridGraph_adjOrEq_iff_le_one`, `digitalGridGraph_one_adj_iff_sum_abs`,
  `digitalGridGraph_self_adj_iff`, `IsDigitalPath`, `exists_isDigitalPath_iff_exists_walk`,
  `isDigitalConnected_induce_iff_exists_isDigitalPath`, `digitalComponent`,
  `isDigitallyConnected_digitalComponent`, `subset_digitalComponent_of_isDigitallyConnected`,
  `digitalComponent_eq_self`, `IsDigitallyContinuousOn`, `digitalContinuousSet`,
  `eq_of_isDigitalConnected_of_adj_eq`.
- **Digital metrics, neighborhoods, uniform discreteness, completeness & diameter**: `toLp`,
  `toEuclidean`, `lpMetricSpace`, `manhattanMetricSpace`, `euclideanMetricSpace`,
  `shortestPathMetricSpace`, `lpDist`, `lpTriangleCounterexampleSet`,
  `not_lpDist_triangle_of_lt_one`, `mem_induce_digitalNeighborhood_iff_exists_isDigitalPath`,
  `mem_induce_digitalNeighborhood_iff_shortestPath_dist_le`,
  `isUniformlyDiscreteSpace_of_finite`, `isUniformlyDiscreteSpace_lpMetricSpace`,
  `isUniformlyDiscreteSpace_euclideanMetricSpace`,
  `isUniformlyDiscreteSpace_shortestPathMetricSpace`, `IsEventuallyConstant`,
  `isEventuallyConstant_of_cauchySeq`, `completeSpace_of_isUniformlyDiscreteSpace`,
  `isGreatest_dist_diam_of_finite`, `exists_mem_dist_eq_diam_of_finite`.

## Source correspondence

- Subsection 2.1, lines 136–158 (`\label{cu-adj-Def}`): `digitalGridGraph_adj_iff_cuAdj`,
  `digitalGridGraph_adj_iff_le_one`, `digitalGridGraph_adjOrEq_iff_le_one`,
  `digitalGridGraph_one_adj_iff`, `digitalGridGraph_one_adj_iff_sum_abs`,
  `digitalGridGraph_self_adj_iff`.
- Subsection 2.1, lines 160–202, 226–250 (`\label{path}`, connectedness, $\kappa$-components,
  Rosenfeld–Boxer continuity characterization, $C(X, \kappa)$): `IsDigitalPath`,
  `exists_isDigitalPath_iff_exists_walk`, `isDigitalConnected_induce_iff_exists_isDigitalPath`,
  `digitalComponent`, `isDigitallyConnected_digitalComponent`,
  `connected_induce_digitalComponent`, `subset_digitalComponent_of_isDigitallyConnected`,
  `digitalComponent_eq_self`, `IsDigitallyContinuousOn`, `digitalContinuousSet`,
  `digitalContinuous_induce_iff_adjOrEq`, `digitalContinuous_induce_iff_image_connected`,
  `eq_of_isDigitalConnected_of_adj_eq`.
- Subsection 2.2, lines 251–292 (`\label{DigMetSp}`, `\label{nbd}`): `toLp`, `toEuclidean`,
  `lpMetricSpace`, `manhattanMetricSpace`, `euclideanMetricSpace`, `shortestPathMetricSpace`,
  `lpDist`, `one_le_lpDist_of_ne`, `one_le_dist_lpMetricSpace_of_ne`,
  `lpDist_eq_one_of_digitalGridGraph_one`, `dist_lpMetricSpace_eq_one_of_digitalGridGraph_one`,
  `dist_euclideanMetricSpace_eq_sqrt_of_digitalGridGraph`,
  `dist_euclideanMetricSpace_le_sqrt_of_digitalGridGraph`,
  `exists_adj_digitalGridGraph_dist_eq_sqrt`, `dist_shortestPathMetricSpace_eq_one_of_adj`,
  `mem_induce_digitalNeighborhood_iff_exists_isDigitalPath`,
  `mem_induce_digitalNeighborhood_iff_shortestPath_dist_le`.
- Subsection 2.2, lines 294–330, 411–415 (`\label{unifDiscrete}`, `\label{eventuallyConst}`,
  diameter): `isUniformlyDiscreteSpace_iff_exists_lt_imp_eq`,
  `isUniformlyDiscreteSpace_of_finite`, `isUniformlyDiscreteSpace_lpMetricSpace`,
  `isUniformlyDiscreteSpace_euclideanMetricSpace`,
  `isUniformlyDiscreteSpace_shortestPathMetricSpace`, `IsEventuallyConstant`,
  `isEventuallyConstant_iff_exists_ge`, `isEventuallyConstant_iff_eventually_eq`,
  `isEventuallyConstant_of_cauchySeq`, `completeSpace_of_isUniformlyDiscreteSpace`,
  `isGreatest_dist_diam_of_finite`, `exists_mem_dist_eq_diam_of_finite`,
  `isGreatest_dist_diam_univ_of_finite`, `exists_dist_eq_diam_univ_of_finite`.

## Formalization notes

- Statement discrepancy in Subsection 2.2 (`10-30-24.tex`,
  lines 261–268, `arXiv:2410.23459v1`): $d(x, y) = \bigl(\sum_{i=1}^n |x_i - y_i|^p\bigr)^{1/p}$
  is stated as defining a metric for every $p > 0$. For $0 < p < 1$ and $n \ge 2$, it violates the
  triangle inequality on `lpTriangleCounterexampleSet` $= \{[0, 0], [1, 0], [1, 1]\}$
  (`not_lpDist_triangle_of_lt_one`); `lpMetricSpace` requires `1 ≤ p`.
-/

public section

namespace Papers.arxiv_2410_23459

open Finset
open scoped ENNReal Topology

/-! ### 1. $c_u$-Adjacency on $\mathbb{Z}^n$ via `SimpleGraph.digitalGridGraph` -/

section CuAdj

private lemma int_abs_sub_ne_one_imp_eq_iff (a b : ℤ) :
    (|a - b| ≠ 1 → a = b) ↔ a = b ∨ |a - b| = 1 := by
  refine ⟨fun h ↦ ?_, fun h hne ↦ h.resolve_right hne⟩
  by_cases h1 : |a - b| = 1 <;> [exact Or.inr h1; exact Or.inl (h h1)]

private lemma int_abs_sub_le_one_iff (a b : ℤ) : |a - b| ≤ 1 ↔ a = b ∨ |a - b| = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun heq ↦ by simp [heq]) le_of_eq⟩
  have h0 : 0 ≤ |a - b| := abs_nonneg _
  rcases eq_or_lt_of_le h with h1 | hlt
  · exact Or.inr h1
  · exact Or.inl (sub_eq_zero.mp (abs_eq_zero.mp (by omega)))

/-- Paper characterization (`\label{cu-adj-Def}`) of `SimpleGraph.digitalGridGraph n u` on
`Fin n → ℤ`: `x ≠ y`, at most `u` indices `i` satisfy `|x i - y i| = 1`, and `x j = y j` whenever
`|x j - y j| ≠ 1`. -/
theorem digitalGridGraph_adj_iff_cuAdj {n u : ℕ} {x y : Fin n → ℤ} :
    (SimpleGraph.digitalGridGraph n u).Adj x y ↔
      x ≠ y ∧ #{i : Fin n | |x i - y i| = 1} ≤ u ∧
        ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j := by
  rw [SimpleGraph.digitalGridGraph_adj_iff_coords]
  refine ⟨fun ⟨hne, hcard, hcoord⟩ ↦ ?_, fun ⟨hne, hcard, hrest⟩ ↦ ?_⟩
  · refine ⟨hne, ?_, fun j hj ↦ (hcoord j).resolve_right hj⟩
    refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hcard
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro heq; simp [heq] at hi
  · have hcoord : ∀ j : Fin n, x j = y j ∨ |x j - y j| = 1 :=
      fun j ↦ (int_abs_sub_ne_one_imp_eq_iff _ _).mp (hrest j)
    refine ⟨hne, ?_, hcoord⟩
    refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hcard
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact (hcoord i).resolve_left hi

/-- Coordinatewise bound characterization `|x j - y j| ≤ 1` of
`(SimpleGraph.digitalGridGraph n u).Adj`. -/
theorem digitalGridGraph_adj_iff_le_one {n u : ℕ} {x y : Fin n → ℤ} :
    (SimpleGraph.digitalGridGraph n u).Adj x y ↔
      x ≠ y ∧ #{i : Fin n | |x i - y i| = 1} ≤ u ∧ ∀ j : Fin n, |x j - y j| ≤ 1 := by
  simp only [digitalGridGraph_adj_iff_cuAdj, int_abs_sub_ne_one_imp_eq_iff, int_abs_sub_le_one_iff]

/-- Reflexive $c_u$-adjacency characterization using `SimpleGraph.AdjOrEq`. -/
theorem digitalGridGraph_adjOrEq_iff_le_one {n u : ℕ} {x y : Fin n → ℤ} :
    (SimpleGraph.digitalGridGraph n u).AdjOrEq x y ↔
      #{i : Fin n | |x i - y i| = 1} ≤ u ∧ ∀ j : Fin n, |x j - y j| ≤ 1 := by
  rw [SimpleGraph.adjOrEq_iff, digitalGridGraph_adj_iff_le_one]
  refine ⟨?_, fun ⟨hcard, hle⟩ ↦ ?_⟩
  · rintro (⟨_, hcard, hle⟩ | rfl) <;> [exact ⟨hcard, hle⟩; exact ⟨by simp, fun _ ↦ by simp⟩]
  · exact (eq_or_ne x y).elim Or.inr fun hne ↦ Or.inl ⟨hne, hcard, hle⟩

/-- Two points in `Fin n → ℤ` are `c_1`-adjacent iff they differ by `±1` in a unique coordinate. -/
theorem digitalGridGraph_one_adj_iff {n : ℕ} {x y : Fin n → ℤ} :
    (SimpleGraph.digitalGridGraph n 1).Adj x y ↔
      ∃ i : Fin n, |x i - y i| = 1 ∧ ∀ j : Fin n, j ≠ i → x j = y j := by
  rw [digitalGridGraph_adj_iff_cuAdj]
  refine ⟨fun ⟨hne, hcard, hrest⟩ ↦ ?_, fun ⟨i, hi1, hother⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hi1 : |x i - y i| = 1 := by_contra fun h1 ↦ hi (hrest i h1)
    refine ⟨i, hi1, fun j hji ↦ hrest j fun hj1 ↦ hji ?_⟩
    exact Finset.card_le_one.mp hcard j (by simp [hj1]) i (by simp [hi1])
  · refine ⟨fun heq ↦ by simp [heq] at hi1, Finset.card_le_one.mpr fun a ha b hb ↦ ?_,
      fun j hj ↦ hother j fun hji ↦ hj (hji ▸ hi1)⟩
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have hai : a = i := by_contra fun hne ↦ by simp [hother a hne] at ha
    have hbi : b = i := by_contra fun hne ↦ by simp [hother b hne] at hb
    exact hai.trans hbi.symm

/-- Two points in `Fin n → ℤ` are `c_1`-adjacent iff `∑ i, |x i - y i| = 1`. -/
theorem digitalGridGraph_one_adj_iff_sum_abs {n : ℕ} {x y : Fin n → ℤ} :
    (SimpleGraph.digitalGridGraph n 1).Adj x y ↔ ∑ i : Fin n, |x i - y i| = 1 := by
  rw [digitalGridGraph_one_adj_iff]
  refine ⟨fun ⟨i, hi1, hother⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · exact (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hother j hji])
      (fun hi ↦ (hi (mem_univ i)).elim)).trans hi1
  · classical
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), |x i - y i| ≠ 0 := by
      by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
    rcases hex with ⟨i, _, hi0⟩
    have hi_ge : 1 ≤ |x i - y i| := Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hi0 (by simp [h]))
    have hsplit : |x i - y i| + ∑ j ∈ Finset.univ.erase i, |x j - y j| = 1 := by
      rwa [Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (mem_univ i)]
    have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrest0 : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by omega
    refine ⟨i, by omega, fun j hji ↦ ?_⟩
    have hj0 : |x j - y j| = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
      hrest0 j (Finset.mem_erase.mpr ⟨hji, mem_univ j⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp hj0)

/-- At `u = n`, `digitalGridGraph n n` adjacency holds iff `x ≠ y` and `∀ j, |x j - y j| ≤ 1`. -/
theorem digitalGridGraph_self_adj_iff {n : ℕ} {x y : Fin n → ℤ} :
    (SimpleGraph.digitalGridGraph n n).Adj x y ↔ x ≠ y ∧ ∀ j : Fin n, |x j - y j| ≤ 1 := by
  rw [digitalGridGraph_adj_iff_le_one]
  exact ⟨fun ⟨hne, _, hle⟩ ↦ ⟨hne, hle⟩,
    fun ⟨hne, hle⟩ ↦ ⟨hne, (Finset.card_le_univ _).trans_eq (Fintype.card_fin n), hle⟩⟩

end CuAdj

/-! ### 2. Digital Paths, Connectedness, Components, and Digital Continuity -/

section PathsConnectednessAndContinuity
variable {α β : Type*} {κ : SimpleGraph α} {lam : SimpleGraph β} {X : Set α} {Y : Set β}

/-- A `κ`-path of length `n` in `X` from `x` to `y` (`\label{path}`): a sequence
`P : Fin (n + 1) → α` in `X` starting at `x`, ending at `y`, with consecutive `κ`-adjacent
terms. -/
@[expose] def IsDigitalPath (κ : SimpleGraph α) (X : Set α) (x y : α) (n : ℕ)
    (P : Fin (n + 1) → α) : Prop :=
  (∀ i, P i ∈ X) ∧ P 0 = x ∧ (∀ i : Fin n, κ.Adj (P i.castSucc) (P i.succ)) ∧ P (Fin.last n) = y

theorem isDigitalPath_def (κ : SimpleGraph α) (X : Set α) (x y : α) (n : ℕ)
    (P : Fin (n + 1) → α) :
    IsDigitalPath κ X x y n P = ((∀ i, P i ∈ X) ∧ P 0 = x ∧
      (∀ i : Fin n, κ.Adj (P i.castSucc) (P i.succ)) ∧ P (Fin.last n) = y) := rfl

@[simp, grind =] theorem isDigitalPath_iff {x y : α} {n : ℕ} {P : Fin (n + 1) → α} :
    IsDigitalPath κ X x y n P ↔ (∀ i, P i ∈ X) ∧ P 0 = x ∧
      (∀ i : Fin n, κ.Adj (P i.castSucc) (P i.succ)) ∧ P (Fin.last n) = y := Iff.rfl

theorem IsDigitalPath.start_mem {x y : α} {n : ℕ} {P : Fin (n + 1) → α}
    (hP : IsDigitalPath κ X x y n P) : x ∈ X := hP.2.1 ▸ hP.1 0

theorem IsDigitalPath.end_mem {x y : α} {n : ℕ} {P : Fin (n + 1) → α}
    (hP : IsDigitalPath κ X x y n P) : y ∈ X := hP.2.2.2 ▸ hP.1 (Fin.last n)

theorem IsDigitalPath.mono_set {X' : Set α} {x y : α} {n : ℕ} {P : Fin (n + 1) → α}
    (hsub : X ⊆ X') (hP : IsDigitalPath κ X x y n P) : IsDigitalPath κ X' x y n P :=
  ⟨fun i ↦ hsub (hP.1 i), hP.2.1, hP.2.2.1, hP.2.2.2⟩

private lemma walk_of_isDigitalPath :
    ∀ {n : ℕ} {x y : α} {P : Fin (n + 1) → α} (hx : x ∈ X) (hy : y ∈ X),
      IsDigitalPath κ X x y n P → ∃ w : (κ.induce X).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.length = n
  | 0, x, y, _, hx, hy, ⟨_, h0, _, hlast⟩ =>
    ⟨SimpleGraph.Walk.nil.copy rfl (Subtype.ext (h0.symm.trans hlast)), by simp⟩
  | n + 1, x, y, P, hx, hy, ⟨hmem, h0, hadj, hlast⟩ => by
    have htail : IsDigitalPath κ X (P 1) y n (fun j : Fin (n + 1) ↦ P j.succ) :=
      ⟨fun j ↦ hmem j.succ, rfl, fun j ↦ by simpa only [Fin.succ_castSucc] using hadj j.succ,
        hlast⟩
    obtain ⟨w', hw'⟩ := walk_of_isDigitalPath (hmem 1) hy htail
    have hadj0 : (κ.induce X).Adj ⟨x, hx⟩ ⟨P 1, hmem 1⟩ := by
      change κ.Adj x (P 1); rw [← h0]; exact hadj 0
    exact ⟨SimpleGraph.Walk.cons hadj0 w', by simp [hw']⟩

/-- Equivalence between `κ`-paths of length `n` in `X` and walks of length `n` in `κ.induce X`. -/
theorem exists_isDigitalPath_iff_exists_walk {x y : α} (hx : x ∈ X) (hy : y ∈ X) {n : ℕ} :
    (∃ P, IsDigitalPath κ X x y n P) ↔
      ∃ w : (κ.induce X).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.length = n := by
  refine ⟨fun ⟨P, hP⟩ ↦ walk_of_isDigitalPath hx hy hP, fun ⟨w, hw⟩ ↦ ?_⟩
  refine ⟨fun i : Fin (n + 1) ↦ (w.getVert i.1).1, fun i ↦ (w.getVert i.1).2,
    congrArg Subtype.val w.getVert_zero, fun i ↦ w.adj_getVert_succ (by rw [hw]; exact i.2), ?_⟩
  dsimp only; rw [Fin.val_last, ← hw]; exact congrArg Subtype.val w.getVert_length

/-- `(κ.induce X).IsDigitalConnected` holds iff any two points in `X` are joined by a `κ`-path
in `X`. -/
theorem isDigitalConnected_induce_iff_exists_isDigitalPath :
    (κ.induce X).IsDigitalConnected ↔ ∀ x ∈ X, ∀ y ∈ X, ∃ n P, IsDigitalPath κ X x y n P := by
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  refine ⟨fun h x hx y hy ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨w⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨w.length, (exists_isDigitalPath_iff_exists_walk hx hy).mpr ⟨w, rfl⟩⟩
  · obtain ⟨n, P, hP⟩ := h u.1 u.2 v.1 v.2
    obtain ⟨w, _⟩ := (exists_isDigitalPath_iff_exists_walk u.2 v.2).mp ⟨P, hP⟩
    exact ⟨w⟩

/-- The `κ`-component of `x` in `X`, using Mathlib's `SimpleGraph.Reachable` on `κ.induce X`. -/
@[expose] def digitalComponent (κ : SimpleGraph α) (X : Set α) (x : α) : Set α :=
  {y ∈ X | ∃ hx : x ∈ X, ∃ hy : y ∈ X, (κ.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

theorem digitalComponent_def (κ : SimpleGraph α) (X : Set α) (x : α) :
    digitalComponent κ X x =
      {y ∈ X | ∃ hx : x ∈ X, ∃ hy : y ∈ X, (κ.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩} := rfl

@[simp, grind =] theorem mem_digitalComponent_iff {x y : α} :
    y ∈ digitalComponent κ X x ↔
      y ∈ X ∧ ∃ hx : x ∈ X, ∃ hy : y ∈ X, (κ.induce X).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

theorem digitalComponent_subset (κ : SimpleGraph α) (X : Set α) (x : α) :
    digitalComponent κ X x ⊆ X := fun _ hy ↦ hy.1

theorem mem_digitalComponent_self {x : α} (hx : x ∈ X) : x ∈ digitalComponent κ X x :=
  ⟨hx, hx, hx, SimpleGraph.Reachable.refl _⟩

theorem mem_digitalComponent_iff_exists_isDigitalPath {x y : α} :
    y ∈ digitalComponent κ X x ↔ y ∈ X ∧ ∃ n P, IsDigitalPath κ X x y n P := by
  refine ⟨fun ⟨hy, hx, _, ⟨w⟩⟩ ↦ ⟨hy, w.length, (exists_isDigitalPath_iff_exists_walk hx hy).mpr
      ⟨w, rfl⟩⟩, fun ⟨hy, n, P, hP⟩ ↦ ?_⟩
  obtain ⟨w, _⟩ := (exists_isDigitalPath_iff_exists_walk hP.start_mem hy).mp ⟨P, hP⟩
  exact ⟨hy, hP.start_mem, hy, ⟨w⟩⟩

/-- Every `κ`-component in `X` is digitally connected. -/
theorem isDigitallyConnected_digitalComponent (κ : SimpleGraph α) (X : Set α) (x : α) :
    (κ.induce (digitalComponent κ X x)).IsDigitalConnected := by
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  have hwalk : ∀ {a b : X}, (κ.induce X).Walk a b →
      ∀ (hx : x ∈ X) (ha : a.1 ∈ digitalComponent κ X x) (hb : b.1 ∈ digitalComponent κ X x),
        (κ.induce (digitalComponent κ X x)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b w
    induction w with
    | nil =>
      intro _ _ _
      exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq w' ih =>
      intro hx hp hr
      have hq : q.1 ∈ digitalComponent κ X x :=
        ⟨q.2, hx, q.2, hp.2.2.2.trans hpq.reachable⟩
      have hadj : (κ.induce (digitalComponent κ X x)).Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩ := hpq
      exact hadj.reachable.trans (ih hx hq hr)
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have ⟨_, hx, _, ⟨wa⟩⟩ := ha
  have ⟨_, _, _, ⟨wb⟩⟩ := hb
  have hax := hwalk wa hx (mem_digitalComponent_self hx) ha
  have hbx := hwalk wb hx (mem_digitalComponent_self hx) hb
  exact hax.symm.trans hbx

/-- For `x ∈ X`, the subgraph induced on `digitalComponent κ X x` is connected. -/
theorem connected_induce_digitalComponent (κ : SimpleGraph α) {x : α} (hx : x ∈ X) :
    (κ.induce (digitalComponent κ X x)).Connected :=
  { preconnected := (SimpleGraph.isDigitalConnected_iff_preconnected _).mp
      (isDigitallyConnected_digitalComponent κ X x)
    nonempty := ⟨⟨x, mem_digitalComponent_self hx⟩⟩ }

/-- Every `κ`-connected subset `X' ⊆ X` containing `x` lies in `digitalComponent κ X x`. -/
theorem subset_digitalComponent_of_isDigitallyConnected {X' : Set α} (hsub : X' ⊆ X)
    (hconn : (κ.induce X').IsDigitalConnected) {x : α} (hx : x ∈ X') :
    X' ⊆ digitalComponent κ X x := fun y hy ↦ by
  obtain ⟨n, P, hP⟩ := isDigitalConnected_induce_iff_exists_isDigitalPath.mp hconn x hx y hy
  exact mem_digitalComponent_iff_exists_isDigitalPath.mpr ⟨hsub hy, n, P, hP.mono_set hsub⟩

/-- If `X` is `κ`-connected and `x ∈ X`, then `digitalComponent κ X x = X`. -/
theorem digitalComponent_eq_self (hconn : (κ.induce X).IsDigitalConnected) {x : α}
    (hx : x ∈ X) : digitalComponent κ X x = X :=
  Set.Subset.antisymm (digitalComponent_subset κ X x)
    (subset_digitalComponent_of_isDigitallyConnected Set.Subset.rfl hconn hx)

/-- Adjacency-or-equality characterization of `DigitalContinuous` between induced subgraphs via
`SimpleGraph.AdjOrEq`. -/
theorem digitalContinuous_induce_iff_adjOrEq {f : X → Y} :
    (κ.induce X).DigitalContinuous (lam.induce Y) f ↔
      ∀ x y : X, κ.Adj x.1 y.1 → lam.AdjOrEq (f x).1 (f y).1 := by
  rw [SimpleGraph.digitalContinuous_iff]
  refine ⟨fun hf x y hxy ↦ ?_, fun hf x y hxy ↦ ?_⟩
  · rcases hf hxy with heq | hadj
    · exact Or.inr (congrArg Subtype.val heq)
    · exact Or.inl hadj
  · rcases SimpleGraph.adjOrEq_iff.mp (hf x y hxy) with hadj | heq
    · exact Or.inr hadj
    · exact Or.inl (Subtype.ext heq)

private lemma reachable_induce_of_reachable_val {γ : Type*} {G : SimpleGraph γ} {Z : Set γ}
    {T : Set Z} {u v : Subtype.val '' T}
    (h : (G.induce (Subtype.val '' T)).Reachable u v) :
    ∀ (au av : T), au.1.1 = u.1 → av.1.1 = v.1 →
      ((G.induce Z).induce T).Reachable au av := by
  obtain ⟨w⟩ := h
  induction w with
  | nil =>
    intro au av hau hav
    have : au = av := Subtype.ext (Subtype.ext (hau.trans hav.symm))
    rw [this]
  | @cons p q r hpq w' ih =>
    intro au av hau hav
    rcases q.2 with ⟨yq, hyq, hq_eq⟩
    have hadj : ((G.induce Z).induce T).Adj au ⟨yq, hyq⟩ := by
      change G.Adj au.1.1 yq.1; rw [hau, hq_eq]; exact hpq
    exact hadj.reachable.trans (ih ⟨yq, hyq⟩ av hq_eq hav)

/-- Rosenfeld–Boxer (`\cite{Bx99}`) subset-connectedness characterization of digital continuity on
induced subgraphs. -/
theorem digitalContinuous_induce_iff_image_connected {f : X → Y} :
    (κ.induce X).DigitalContinuous (lam.induce Y) f ↔
      ∀ S : Set α, (hS : S ⊆ X) → (κ.induce S).IsDigitalConnected →
        (lam.induce (Subtype.val '' (f '' (Subtype.val ⁻¹' S)))).IsDigitalConnected := by
  rw [SimpleGraph.digitalContinuous_iff_image_isDigitalConnected]
  refine ⟨fun hf S hS hconn ↦ ?_, fun hf A hA ↦ ?_⟩
  · let A : Set X := Subtype.val ⁻¹' S
    let φ₁ : κ.induce S →g (κ.induce X).induce A :=
      { toFun := fun s ↦ ⟨⟨s.1, hS s.2⟩, s.2⟩
        map_rel' := fun h ↦ h }
    have hA_pre : ((κ.induce X).induce A).Preconnected := fun u v ↦ by
      obtain ⟨w⟩ := (SimpleGraph.isDigitalConnected_iff_preconnected _).mp hconn
        ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
      exact ⟨w.map φ₁⟩
    have hfA := hf A ((SimpleGraph.isDigitalConnected_iff_preconnected _).mpr hA_pre)
    rw [SimpleGraph.isDigitalConnected_iff_preconnected] at hfA ⊢
    let φ₂ : (lam.induce Y).induce (f '' A) →g lam.induce (Subtype.val '' (f '' A)) :=
      { toFun := fun y ↦ ⟨y.1.1, y.1, y.2, rfl⟩
        map_rel' := fun h ↦ h }
    rintro ⟨_, yu, hyu, rfl⟩ ⟨_, yv, hyv, rfl⟩
    obtain ⟨w⟩ := hfA ⟨yu, hyu⟩ ⟨yv, hyv⟩
    exact ⟨w.map φ₂⟩
  · let S : Set α := Subtype.val '' A
    have hS : S ⊆ X := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2
    have hpre_eq : (Subtype.val ⁻¹' S : Set X) = A := by
      ext a; simp only [Set.mem_preimage, S, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨b, hb, hba, heq⟩ ↦ (Subtype.ext heq : (⟨b, hb⟩ : X) = a) ▸ hba,
        fun ha ↦ ⟨a.1, a.2, ha, rfl⟩⟩
    let ψ₁ : (κ.induce X).induce A →g κ.induce S :=
      { toFun := fun a ↦ ⟨a.1.1, a.1, a.2, rfl⟩
        map_rel' := fun h ↦ h }
    have hS_pre : (κ.induce S).Preconnected := by
      rintro ⟨_, au, hau, rfl⟩ ⟨_, av, hav, rfl⟩
      obtain ⟨w⟩ := (SimpleGraph.isDigitalConnected_iff_preconnected _).mp hA ⟨au, hau⟩ ⟨av, hav⟩
      exact ⟨w.map ψ₁⟩
    have hfS := hf S hS ((SimpleGraph.isDigitalConnected_iff_preconnected _).mpr hS_pre)
    rw [hpre_eq] at hfS
    rw [SimpleGraph.isDigitalConnected_iff_preconnected] at hfS ⊢
    intro u v
    exact reachable_induce_of_reachable_val
      (hfS ⟨u.1.1, u.1, u.2, rfl⟩ ⟨v.1.1, v.1, v.2, rfl⟩) u v rfl rfl

/-- Ambient `κ`-continuity on `X` for an ambient map `f : α → α`: `f` maps `X` into `X` and its
restriction to `X` is `(κ.induce X).DigitalContinuous (κ.induce X)`. -/
@[expose] def IsDigitallyContinuousOn (κ : SimpleGraph α) (X : Set α) (f : α → α) : Prop :=
  ∃ h : Set.MapsTo f X X, (κ.induce X).DigitalContinuous (κ.induce X) (h.restrict f X X)

theorem isDigitallyContinuousOn_def (κ : SimpleGraph α) (X : Set α) (f : α → α) :
    IsDigitallyContinuousOn κ X f =
      (∃ h : Set.MapsTo f X X,
        (κ.induce X).DigitalContinuous (κ.induce X) (h.restrict f X X)) := rfl

@[simp, grind =] theorem isDigitallyContinuousOn_iff {f : α → α} :
    IsDigitallyContinuousOn κ X f ↔
      Set.MapsTo f X X ∧ ∀ x ∈ X, ∀ y ∈ X, κ.Adj x y → κ.AdjOrEq (f x) (f y) := by
  refine ⟨fun ⟨hmaps, hcont⟩ ↦ ⟨hmaps, fun x hx y hy hadj ↦ ?_⟩,
    fun ⟨hmaps, hadj⟩ ↦ ⟨hmaps, ?_⟩⟩
  · exact digitalContinuous_induce_iff_adjOrEq.mp hcont ⟨x, hx⟩ ⟨y, hy⟩ hadj
  · exact digitalContinuous_induce_iff_adjOrEq.mpr fun x y hxy ↦ hadj x.1 x.2 y.1 y.2 hxy

/-- Set $C(X, \kappa)$ of ambient `κ`-continuous self-maps on `(X, κ)`. -/
@[expose] def digitalContinuousSet (κ : SimpleGraph α) (X : Set α) : Set (α → α) :=
  {f | IsDigitallyContinuousOn κ X f}

theorem digitalContinuousSet_def (κ : SimpleGraph α) (X : Set α) :
    digitalContinuousSet κ X = {f | IsDigitallyContinuousOn κ X f} := rfl

@[simp, grind =] theorem mem_digitalContinuousSet_iff {f : α → α} :
    f ∈ digitalContinuousSet κ X ↔ IsDigitallyContinuousOn κ X f := Iff.rfl

/-- On a `κ`-connected graph `G`, any map `f : V → γ` constant across edges is constant. -/
theorem eq_of_isDigitalConnected_of_adj_eq {V γ : Type*} {G : SimpleGraph V} {f : V → γ}
    (hconn : G.IsDigitalConnected) (hstep : ∀ x y : V, G.Adj x y → f x = f y) (x y : V) :
    f x = f y := by
  obtain ⟨w⟩ := (SimpleGraph.isDigitalConnected_iff_preconnected G).mp hconn x y
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

/-- Digital isomorphism between two digital images `(V₁, G)` and `(V₂, H)`: `e : V₁ → V₂` is
digitally continuous and admits a digitally continuous two-sided inverse `g : V₂ → V₁`. -/
@[expose] def IsDigitalIso {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (e : V₁ → V₂) : Prop :=
  G.DigitalContinuous H e ∧ ∃ g : V₂ → V₁,
    Function.LeftInverse g e ∧ Function.RightInverse g e ∧ H.DigitalContinuous G g

theorem isDigitalIso_def {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (e : V₁ → V₂) :
    IsDigitalIso G H e = (G.DigitalContinuous H e ∧ ∃ g : V₂ → V₁,
      Function.LeftInverse g e ∧ Function.RightInverse g e ∧ H.DigitalContinuous G g) := rfl

@[simp, grind =] theorem isDigitalIso_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} {e : V₁ → V₂} :
    IsDigitalIso G H e ↔ G.DigitalContinuous H e ∧ ∃ g : V₂ → V₁,
      Function.LeftInverse g e ∧ Function.RightInverse g e ∧ H.DigitalContinuous G g := Iff.rfl

/-- Characterization of `IsDigitalIso` as a bijective graph isomorphism. -/
theorem isDigitalIso_iff_bijective_and_adj_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} {e : V₁ → V₂} :
    IsDigitalIso G H e ↔
      Function.Bijective e ∧ ∀ u v : V₁, H.Adj (e u) (e v) ↔ G.Adj u v := by
  refine ⟨fun ⟨he, g, hleft, hright, hg⟩ ↦ ?_, fun ⟨hbij, hadj⟩ ↦ ?_⟩
  · refine ⟨⟨hleft.injective, hright.surjective⟩, fun u v ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩⟩
    · have hguv := (SimpleGraph.digitalContinuous_iff.mp hg) huv
      rw [hleft u, hleft v] at hguv
      exact hguv.resolve_left fun heq ↦ H.ne_of_adj huv (congrArg e heq)
    · exact ((SimpleGraph.digitalContinuous_iff.mp he) huv).resolve_left
        fun heq ↦ G.ne_of_adj huv (hleft.injective heq)
  · let eqv := Equiv.ofBijective e hbij
    refine ⟨?_, eqv.symm, fun x ↦ eqv.symm_apply_apply x,
      fun y ↦ eqv.apply_symm_apply y, ?_⟩
    · rw [SimpleGraph.digitalContinuous_iff]
      intro u v huv
      exact Or.inr ((hadj u v).mpr huv)
    · rw [SimpleGraph.digitalContinuous_iff]
      intro a b hab
      have ha : e (eqv.symm a) = a := eqv.apply_symm_apply a
      have hb : e (eqv.symm b) = b := eqv.apply_symm_apply b
      rw [← ha, ← hb] at hab
      exact Or.inr ((hadj (eqv.symm a) (eqv.symm b)).mp hab)

end PathsConnectednessAndContinuity

/-! ### 3. Digital Metric Spaces, $\ell_p$ and Shortest-Path Metrics, and $p < 1$ Counterexample -/

section DigitalMetrics

/-- Canonical embedding of `Fin n → ℤ` into `PiLp p (fun _ : Fin n ↦ ℝ)`. -/
@[expose] def toLp {n : ℕ} (p : ℝ≥0∞) (x : Fin n → ℤ) : PiLp p (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp p (fun i ↦ (x i : ℝ))

theorem toLp_def {n : ℕ} (p : ℝ≥0∞) (x : Fin n → ℤ) :
    toLp p x = WithLp.toLp p (fun i ↦ (x i : ℝ)) := rfl

@[simp, grind =] theorem toLp_apply {n : ℕ} (p : ℝ≥0∞) (x : Fin n → ℤ) (i : Fin n) :
    toLp p x i = (x i : ℝ) := rfl

/-- Injectivity of the lattice embedding `toLp p`. -/
theorem toLp_injective (n : ℕ) (p : ℝ≥0∞) : Function.Injective (toLp (n := n) p) :=
  fun _ _ h ↦ funext fun i ↦
    Int.cast_injective (congrArg (fun z : PiLp p (fun _ : Fin n ↦ ℝ) ↦ z i) h)

@[simp, grind =] theorem toLp_inj {n : ℕ} {p : ℝ≥0∞} {x y : Fin n → ℤ} :
    toLp p x = toLp p y ↔ x = y := (toLp_injective n p).eq_iff

/-- Canonical embedding of `Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def toEuclidean {n : ℕ} (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := toLp 2 x

theorem toEuclidean_def {n : ℕ} (x : Fin n → ℤ) : toEuclidean x = toLp 2 x := rfl

@[simp, grind =] theorem toEuclidean_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    toEuclidean x i = (x i : ℝ) := rfl

/-- Injectivity of the Euclidean lattice embedding `toEuclidean`. -/
theorem toEuclidean_injective (n : ℕ) : Function.Injective (toEuclidean (n := n)) :=
  toLp_injective n 2

@[simp, grind =] theorem toEuclidean_inj {n : ℕ} {x y : Fin n → ℤ} :
    toEuclidean x = toEuclidean y ↔ x = y := (toEuclidean_injective n).eq_iff

/-- The $\ell_p$ `MetricSpace` structure (`1 ≤ p`) on a digital image `X : Set (Fin n → ℤ)`. -/
@[expose, instance_reducible]
noncomputable def lpMetricSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) : MetricSpace X :=
  MetricSpace.induced (fun x : X ↦ toLp p x.1)
    ((toLp_injective n p).comp Subtype.val_injective) inferInstance

theorem lpMetricSpace_def {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Set (Fin n → ℤ)) :
    lpMetricSpace p X = MetricSpace.induced (fun x : X ↦ toLp p x.1)
      ((toLp_injective n p).comp Subtype.val_injective) inferInstance := rfl

theorem lpMetricSpace_dist_eq {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (lpMetricSpace p X).toDist a b = dist (toLp p a.1) (toLp p b.1) := rfl

/-- The Manhattan ($\ell_1$) `MetricSpace` structure on a digital image `X : Set (Fin n → ℤ)`. -/
@[expose, instance_reducible]
noncomputable def manhattanMetricSpace {n : ℕ} (X : Set (Fin n → ℤ)) : MetricSpace X :=
  lpMetricSpace 1 X

theorem manhattanMetricSpace_def {n : ℕ} (X : Set (Fin n → ℤ)) :
    manhattanMetricSpace X = lpMetricSpace 1 X := rfl

/-- The Euclidean ($\ell_2$) `MetricSpace` structure on a digital image `X : Set (Fin n → ℤ)`. -/
@[expose, instance_reducible]
noncomputable def euclideanMetricSpace {n : ℕ} (X : Set (Fin n → ℤ)) : MetricSpace X :=
  lpMetricSpace 2 X

theorem euclideanMetricSpace_def {n : ℕ} (X : Set (Fin n → ℤ)) :
    euclideanMetricSpace X = lpMetricSpace 2 X := rfl

/-- The shortest-path `MetricSpace` structure on a connected digital image `(X, κ)`. -/
@[expose, instance_reducible]
noncomputable def shortestPathMetricSpace {α : Type*} {κ : SimpleGraph α} {X : Set α}
    (hconn : (κ.induce X).Connected) : MetricSpace X := hconn.metricSpace

theorem shortestPathMetricSpace_def {α : Type*} {κ : SimpleGraph α} {X : Set α}
    (hconn : (κ.induce X).Connected) : shortestPathMetricSpace hconn = hconn.metricSpace := rfl

theorem shortestPathMetricSpace_dist_eq {α : Type*} {κ : SimpleGraph α} {X : Set α}
    (hconn : (κ.induce X).Connected) (a b : X) :
    @Dist.dist X (shortestPathMetricSpace hconn).toDist a b = ((κ.induce X).dist a b : ℝ) :=
  hconn.metricSpace_dist_eq a b

/-- Raw real-exponent $\ell_p$ expression `((∑ i, |x i - y i| ^ p) ^ (1 / p))` on `Fin n → ℤ`. -/
@[expose] noncomputable def lpDist {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : ℝ :=
  (∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p) ^ (1 / p)

theorem lpDist_def {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) :
    lpDist p x y = (∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p) ^ (1 / p) := rfl

/-- For finite `p ≥ 1`, distance in `lpMetricSpace p X` agrees with `lpDist p.toReal`. -/
theorem lpMetricSpace_dist_eq_lpDist {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (lpMetricSpace p X).toDist a b = lpDist p.toReal a.1 b.1 := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lpMetricSpace_dist_eq, PiLp.dist_eq_sum hp0]; simp only [toLp_apply, Real.dist_eq, lpDist]

/-- Compatibility of `lpMetricSpace (ENNReal.ofReal p) X` with `lpDist p` when `1 ≤ p`. -/
theorem lpMetricSpace_ofReal_dist_eq {n : ℕ} (p : ℝ)
    [h : Fact (1 ≤ ENNReal.ofReal p)] {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (lpMetricSpace (ENNReal.ofReal p) X).toDist a b = lpDist p a.1 b.1 := by
  rw [lpMetricSpace_dist_eq_lpDist (ENNReal.ofReal p) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (zero_le_one.trans (ENNReal.one_le_ofReal.mp h.out))]

/-- Distance in `manhattanMetricSpace X` equals the coordinatewise absolute-difference sum. -/
theorem manhattanMetricSpace_dist_eq {n : ℕ} {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (manhattanMetricSpace X).toDist a b =
      ∑ i : Fin n, |(a.1 i : ℝ) - (b.1 i : ℝ)| := by
  rw [manhattanMetricSpace_def, lpMetricSpace_dist_eq, PiLp.dist_eq_of_L1]
  simp only [toLp_apply, Real.dist_eq]

/-- Distance in `euclideanMetricSpace X` equals `Real.sqrt` of the sum of squared differences. -/
theorem euclideanMetricSpace_dist_eq {n : ℕ} {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (euclideanMetricSpace X).toDist a b =
      Real.sqrt (∑ i : Fin n, ((a.1 i : ℝ) - (b.1 i : ℝ)) ^ 2) := by
  rw [euclideanMetricSpace_def, lpMetricSpace_dist_eq, PiLp.dist_eq_of_L2]
  simp only [toLp_apply, Real.dist_eq, sq_abs]

/-- Distance in `euclideanMetricSpace X` equals `dist (toEuclidean a.1) (toEuclidean b.1)`. -/
theorem euclideanMetricSpace_dist_toEuclidean {n : ℕ} {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (euclideanMetricSpace X).toDist a b =
      dist (toEuclidean a.1) (toEuclidean b.1) := by
  rw [euclideanMetricSpace_def, lpMetricSpace_dist_eq, ← toEuclidean_def, ← toEuclidean_def]

/-- Compatibility of `euclideanMetricSpace X` with `lpDist 2`. -/
theorem euclideanMetricSpace_dist_eq_lpDist {n : ℕ} {X : Set (Fin n → ℤ)} (a b : X) :
    @Dist.dist X (euclideanMetricSpace X).toDist a b = lpDist 2 a.1 b.1 := by
  simpa using lpMetricSpace_dist_eq_lpDist 2 ENNReal.ofNat_ne_top a b

/-- Distinct integer-lattice points have `lpDist p x y ≥ 1` for every `p > 0`. -/
theorem one_le_lpDist_of_ne {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ}
    (hne : x ≠ y) : 1 ≤ lpDist p x y := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ) - (y i₀ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi₀)
  have hsum : (1 : ℝ) ≤ ∑ i : Fin n, |(x i : ℝ) - (y i : ℝ)| ^ p :=
    (Real.one_le_rpow h1 hp.le).trans
      (Finset.single_le_sum (f := fun i : Fin n ↦ |(x i : ℝ) - (y i : ℝ)| ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (mem_univ i₀))
  exact Real.one_le_rpow hsum (one_div_nonneg.mpr hp.le)

/-- Distinct points in `lpMetricSpace p X` lie at distance at least `1`. -/
theorem one_le_dist_lpMetricSpace_of_ne {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Set (Fin n → ℤ)} {a b : X} (hne : a ≠ b) :
    1 ≤ @Dist.dist X (lpMetricSpace p X).toDist a b := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Subtype.val_injective.ne hne)
  have h1 : (1 : ℝ) ≤ dist (toLp p a.1 i₀) (toLp p b.1 i₀) := by
    rw [toLp_apply, toLp_apply, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi₀)
  exact h1.trans (PiLp.dist_apply_le (toLp p a.1) (toLp p b.1) i₀)

/-- Any two `c_1`-adjacent lattice points satisfy `lpDist p x y = 1` for every `p > 0`. -/
theorem lpDist_eq_one_of_digitalGridGraph_one {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ}
    (hadj : (SimpleGraph.digitalGridGraph n 1).Adj x y) : lpDist p x y = 1 := by
  obtain ⟨i₀, hi₀, hother⟩ := digitalGridGraph_one_adj_iff.mp hadj
  rw [lpDist, Finset.sum_eq_single i₀]
  · have habs : |(x i₀ : ℝ) - (y i₀ : ℝ)| = 1 := by
      rw [← Int.cast_sub, ← Int.cast_abs, hi₀, Int.cast_one]
    rw [habs, Real.one_rpow, Real.one_rpow]
  · intro j _ hji; rw [hother j hji, sub_self, abs_zero, Real.zero_rpow hp.ne']
  · intro h; exact (h (mem_univ i₀)).elim

/-- Any two `c_1`-adjacent points in `lpMetricSpace p X` lie at distance `1`. -/
theorem dist_lpMetricSpace_eq_one_of_digitalGridGraph_one {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Set (Fin n → ℤ)} {a b : X} (hadj : (SimpleGraph.digitalGridGraph n 1).Adj a.1 b.1) :
    @Dist.dist X (lpMetricSpace p X).toDist a b = 1 := by
  classical
  obtain ⟨i₀, hi₀, hother⟩ := digitalGridGraph_one_adj_iff.mp hadj
  rw [lpMetricSpace_dist_eq, dist_eq_norm]
  have hsingle : toLp p a.1 - toLp p b.1 = PiLp.single p i₀ ((a.1 i₀ : ℝ) - (b.1 i₀ : ℝ)) := by
    ext j; rw [PiLp.sub_apply, toLp_apply, toLp_apply, PiLp.single_apply]
    by_cases hji : j = i₀ <;> simp [hji, hother]
  rw [hsingle, PiLp.norm_single, Real.norm_eq_abs, ← Int.cast_sub, ← Int.cast_abs, hi₀,
    Int.cast_one]

/-- For `c_u`-adjacent points in `X`, Euclidean distance equals `√#{i | |a i - b i| = 1}`. -/
theorem dist_euclideanMetricSpace_eq_sqrt_of_digitalGridGraph {n u : ℕ}
    {X : Set (Fin n → ℤ)} {a b : X} (hadj : (SimpleGraph.digitalGridGraph n u).Adj a.1 b.1) :
    @Dist.dist X (euclideanMetricSpace X).toDist a b =
      Real.sqrt (#{i : Fin n | |a.1 i - b.1 i| = 1} : ℝ) := by
  rw [euclideanMetricSpace_dist_eq]; congr 1
  have hadj' := digitalGridGraph_adj_iff_cuAdj.mp hadj
  have hterm : ∀ i : Fin n,
      ((a.1 i : ℝ) - (b.1 i : ℝ)) ^ 2 = if |a.1 i - b.1 i| = 1 then 1 else 0 := fun i ↦ by
    split_ifs with hi
    · have habs : |(a.1 i : ℝ) - (b.1 i : ℝ)| = 1 := by
        rw [← Int.cast_sub, ← Int.cast_abs, hi, Int.cast_one]
      rw [← sq_abs, habs, one_pow]
    · rw [hadj'.2.2 i hi, sub_self, zero_pow two_ne_zero]
  simp only [hterm, Finset.sum_boole]

/-- Any two `c_u`-adjacent points in `X` have Euclidean distance at most `Real.sqrt u`. -/
theorem dist_euclideanMetricSpace_le_sqrt_of_digitalGridGraph {n u : ℕ}
    {X : Set (Fin n → ℤ)} {a b : X} (hadj : (SimpleGraph.digitalGridGraph n u).Adj a.1 b.1) :
    @Dist.dist X (euclideanMetricSpace X).toDist a b ≤ Real.sqrt u := by
  rw [dist_euclideanMetricSpace_eq_sqrt_of_digitalGridGraph hadj]
  exact Real.sqrt_le_sqrt (by exact_mod_cast (digitalGridGraph_adj_iff_cuAdj.mp hadj).2.1)

/-- For `1 ≤ u ≤ n`, `Real.sqrt u` is achieved as the exact maximum Euclidean distance among
`c_u`-adjacent pairs in `Fin n → ℤ`. -/
theorem exists_adj_digitalGridGraph_dist_eq_sqrt {n u : ℕ} (hu1 : 1 ≤ u) (hun : u ≤ n) :
    ∃ x y : Fin n → ℤ, (SimpleGraph.digitalGridGraph n u).Adj x y ∧
      dist (toEuclidean x) (toEuclidean y) = Real.sqrt u ∧
      ∀ a b : Fin n → ℤ, (SimpleGraph.digitalGridGraph n u).Adj a b →
        dist (toEuclidean a) (toEuclidean b) ≤ Real.sqrt u := by
  let x : Fin n → ℤ := 0
  let y : Fin n → ℤ := fun i ↦ if i.1 < u then 1 else 0
  have hadj : (SimpleGraph.digitalGridGraph n u).Adj x y := by
    rw [digitalGridGraph_adj_iff_cuAdj]
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · intro hxy; have := congrFun hxy ⟨0, by omega⟩
      simp only [x, y, Pi.zero_apply, show (0 : ℕ) < u by omega, ↓reduceIte] at this
      omega
    · have hflt : (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1) =
          Finset.univ.filter fun i : Fin n ↦ i.1 < u := by
        ext i; simp only [mem_filter, mem_univ, true_and, x, y, Pi.zero_apply]
        split_ifs with hi <;> norm_num [hi]
      rw [hflt]
      have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < u).card ≤ u := by
        let f : {i : Fin n // i.1 < u} → Fin u := fun i ↦ ⟨i.1.1, i.2⟩
        have hf : Function.Injective f := fun a b hab ↦
          Subtype.ext (Fin.ext (congrArg (Fin.val (n := u)) hab))
        simpa [← Fintype.card_coe] using Fintype.card_le_of_injective f hf
      exact hsub
    · dsimp only [x, y] at hj ⊢
      by_cases hju : j.1 < u
      · exfalso; simp [hju] at hj
      · simp [hju]
  have heq : dist (toEuclidean x) (toEuclidean y) = Real.sqrt u := by
    rw [toEuclidean_def, toEuclidean_def, PiLp.dist_eq_of_L2]
    have hflt : ∑ i : Fin n, dist ((toLp 2 x) i) ((toLp 2 y) i) ^ 2 = (u : ℝ) := by
      have hterm : ∀ i : Fin n,
          dist ((toLp 2 x) i) ((toLp 2 y) i) ^ 2 = if i.1 < u then (1 : ℝ) else 0 := fun i ↦ by
        simp only [toLp_apply, Real.dist_eq, x, y, Pi.zero_apply]
        split_ifs <;> norm_num
      simp only [hterm, Finset.sum_boole]
      have hinj : Function.Injective (fun i : Fin u ↦ (⟨i.1, by omega⟩ : Fin n)) :=
        fun a b hab ↦ Fin.ext (congrArg (Fin.val (n := n)) hab)
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < u).card = u := by
        have himg : (Finset.univ.filter fun i : Fin n ↦ i.1 < u) =
            Finset.univ.image (fun i : Fin u ↦ (⟨i.1, by omega⟩ : Fin n)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
        rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      rw [hcard]
    rw [hflt]
  refine ⟨x, y, hadj, heq, fun a b hab ↦ ?_⟩
  have hle := dist_euclideanMetricSpace_le_sqrt_of_digitalGridGraph (X := Set.univ)
    (a := ⟨a, trivial⟩) (b := ⟨b, trivial⟩) hab
  rwa [euclideanMetricSpace_dist_toEuclidean] at hle

/-- Adjacent vertices in a connected digital image lie at shortest-path distance `1`. -/
theorem dist_shortestPathMetricSpace_eq_one_of_adj {α : Type*} {κ : SimpleGraph α} {X : Set α}
    (hconn : (κ.induce X).Connected) {a b : X} (hadj : κ.Adj a.1 b.1) :
    @Dist.dist X (shortestPathMetricSpace hconn).toDist a b = 1 := by
  rw [shortestPathMetricSpace_dist_eq]
  exact_mod_cast (κ.induce X).dist_eq_one_iff_adj.mpr hadj

/-- Three-point L-shaped planar digital image witnessing failure of the $\ell_p$ triangle
inequality when `0 < p < 1`. -/
@[expose] def lpTriangleCounterexampleSet : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1]}

theorem lpTriangleCounterexampleSet_def :
    lpTriangleCounterexampleSet = {![0, 0], ![1, 0], ![1, 1]} := rfl

/-- The counterexample digital image `lpTriangleCounterexampleSet` is finite. -/
theorem finite_lpTriangleCounterexampleSet : lpTriangleCounterexampleSet.Finite :=
  ((Set.finite_singleton ![1, 1]).insert ![1, 0]).insert ![0, 0]

/-- The counterexample digital image `lpTriangleCounterexampleSet` is `c_1`-connected. -/
theorem isDigitalConnected_lpTriangleCounterexampleSet :
    ((SimpleGraph.digitalGridGraph 2 1).induce lpTriangleCounterexampleSet).IsDigitalConnected := by
  have hadj01 : (SimpleGraph.digitalGridGraph 2 1).Adj ![0, 0] ![1, 0] := by
    rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  have hadj12 : (SimpleGraph.digitalGridGraph 2 1).Adj ![1, 0] ![1, 1] := by
    rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  let mid : lpTriangleCounterexampleSet := ⟨![1, 0], Or.inr (Or.inl rfl)⟩
  have hreach_mid : ∀ u : lpTriangleCounterexampleSet,
      ((SimpleGraph.digitalGridGraph 2 1).induce lpTriangleCounterexampleSet).Reachable u mid := by
    rintro ⟨v, rfl | rfl | rfl⟩
    · exact SimpleGraph.Adj.reachable hadj01
    · exact SimpleGraph.Reachable.refl mid
    · exact SimpleGraph.Adj.reachable hadj12.symm
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  exact fun u v ↦ (hreach_mid u).trans (hreach_mid v).symm

/-- For `0 < p < 1`, `lpDist p` fails the triangle inequality on `lpTriangleCounterexampleSet`. -/
theorem not_lpDist_triangle_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    lpDist p ![0, 0] ![1, 0] + lpDist p ![1, 0] ![1, 1] < lpDist p ![0, 0] ![1, 1] := by
  have hadj01 : (SimpleGraph.digitalGridGraph 2 1).Adj ![0, 0] ![1, 0] := by
    rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  have hadj12 : (SimpleGraph.digitalGridGraph 2 1).Adj ![1, 0] ![1, 1] := by
    rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_two]; decide
  rw [lpDist_eq_one_of_digitalGridGraph_one hp0 hadj01,
    lpDist_eq_one_of_digitalGridGraph_one hp0 hadj12]
  have hdiag : lpDist p ![0, 0] ![1, 1] = (2 : ℝ) ^ (1 / p) := by
    rw [lpDist, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
      Int.cast_one, zero_sub, abs_neg, abs_one, Real.one_rpow]; norm_num
  rw [hdiag]
  simpa only [Real.rpow_one, one_add_one_eq_two] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (one_lt_one_div hp0 hp1)

end DigitalMetrics

/-! ### 4. Digital Neighborhoods (`SimpleGraph.digitalNeighborhood`) -/

section Neighborhoods
variable {α : Type*} {κ : SimpleGraph α} {X : Set α}

/-- Characterization of `(κ.induce X).digitalNeighborhood ⟨x, hx⟩ r` via `κ`-paths in `X` of
length `≤ r`. -/
theorem mem_induce_digitalNeighborhood_iff_exists_isDigitalPath {x y : α} (hx : x ∈ X)
    (hy : y ∈ X) {r : ℕ} :
    (⟨y, hy⟩ : X) ∈ (κ.induce X).digitalNeighborhood ⟨x, hx⟩ r ↔
      ∃ n ≤ r, ∃ P, IsDigitalPath κ X x y n P := by
  rw [SimpleGraph.digitalNeighborhood_eq_metricBall, SimpleGraph.mem_metricBall_iff_exists_walk]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.length, hw, (exists_isDigitalPath_iff_exists_walk hx hy).mpr ⟨w, rfl⟩⟩,
    fun ⟨n, hnr, P, hP⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := (exists_isDigitalPath_iff_exists_walk hx hy).mp ⟨P, hP⟩
  exact ⟨w, hw.symm ▸ hnr⟩

/-- Ambient image of `(κ.induce X).digitalNeighborhood ⟨x, hx⟩ r` matches shortest-path balls in
`digitalComponent κ X x` (`\label{nbd}`). -/
theorem mem_induce_digitalNeighborhood_iff_shortestPath_dist_le {x y : α} (hx : x ∈ X) {r : ℕ} :
    y ∈ Subtype.val '' (κ.induce X).digitalNeighborhood ⟨x, hx⟩ r ↔
      ∃ hy : y ∈ digitalComponent κ X x,
        @Dist.dist (digitalComponent κ X x)
          (shortestPathMetricSpace (connected_induce_digitalComponent κ hx)).toDist
          ⟨x, mem_digitalComponent_self hx⟩ ⟨y, hy⟩ ≤ r := by
  let hconn := connected_induce_digitalComponent κ hx
  have hxC : x ∈ digitalComponent κ X x := mem_digitalComponent_self hx
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y', hy'⟩, hnbd, rfl⟩
    obtain ⟨n, hnr, P, hP⟩ :=
      (mem_induce_digitalNeighborhood_iff_exists_isDigitalPath hx hy').mp hnbd
    obtain ⟨w, hw⟩ := (exists_isDigitalPath_iff_exists_walk hx hy').mp ⟨P, hP⟩
    have hyC : y' ∈ digitalComponent κ X x := ⟨hy', hx, hy', ⟨w⟩⟩
    refine ⟨hyC, ?_⟩
    rw [shortestPathMetricSpace_dist_eq]
    have hP_comp : IsDigitalPath κ (digitalComponent κ X x) x y' n P := by
      refine ⟨fun i ↦ ?_, hP.2.1, hP.2.2.1, hP.2.2.2⟩
      obtain ⟨wpre, _⟩ := (exists_isDigitalPath_iff_exists_walk hx (hP.1 i)).mp
        ⟨fun j : Fin (i.1 + 1) ↦ P ⟨j.1, by omega⟩, fun j ↦ hP.1 ⟨j.1, by omega⟩, hP.2.1,
          fun j ↦ hP.2.2.1 ⟨j.1, by omega⟩, rfl⟩
      exact ⟨hP.1 i, hx, hP.1 i, ⟨wpre⟩⟩
    obtain ⟨wc, hwc⟩ := (exists_isDigitalPath_iff_exists_walk hxC hyC).mp ⟨P, hP_comp⟩
    exact_mod_cast (SimpleGraph.dist_le wc).trans (hwc ▸ hnr)
  · rintro ⟨hyC, hdist⟩
    rw [shortestPathMetricSpace_dist_eq] at hdist
    let wc := hconn.geodesicWalk ⟨x, hxC⟩ ⟨y, hyC⟩
    have hwc_len : wc.length ≤ r :=
      (hconn.geodesicWalk_length _ _).trans_le (by exact_mod_cast hdist)
    obtain ⟨P, hP⟩ := (exists_isDigitalPath_iff_exists_walk hxC hyC).mpr ⟨wc, rfl⟩
    refine ⟨⟨y, hyC.1⟩, ?_, rfl⟩
    exact (mem_induce_digitalNeighborhood_iff_exists_isDigitalPath hx hyC.1).mpr
      ⟨wc.length, hwc_len, P, hP.mono_set (digitalComponent_subset κ X x)⟩

/-- Radius-`1` neighborhood characterization inside `X`: `y` lies in the ambient image of
`(κ.induce X).digitalNeighborhood ⟨x, hx⟩ 1` iff `y = x ∨ (y ∈ X ∧ κ.Adj x y)`. -/
theorem mem_image_induce_digitalNeighborhood_one {x y : α} (hx : x ∈ X) :
    y ∈ Subtype.val '' (κ.induce X).digitalNeighborhood ⟨x, hx⟩ 1 ↔
      y = x ∨ y ∈ X ∧ κ.Adj x y := by
  rw [SimpleGraph.digitalNeighborhood_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz⟩, (hzeq | hadj), rfl⟩
    · exact Or.inl (congrArg Subtype.val hzeq)
    · exact Or.inr ⟨hz, hadj⟩
  · rintro (rfl | ⟨hyX, hadj⟩)
    · exact ⟨⟨y, hx⟩, Set.mem_insert _ _, rfl⟩
    · exact ⟨⟨y, hyX⟩, Set.mem_insert_of_mem _ hadj, rfl⟩

end Neighborhoods

/-! ### 5. Uniform Discreteness, Eventually Constant Cauchy Sequences, Completeness, and Diameter -/

section UniformDiscretenessAndDiameter

/-- Small-distance characterization of `Metric.IsUniformlyDiscreteSpace`. -/
theorem isUniformlyDiscreteSpace_iff_exists_lt_imp_eq {X : Type*} [PseudoMetricSpace X] :
    Metric.IsUniformlyDiscreteSpace X ↔ ∃ ε > 0, ∀ x y : X, dist x y < ε → x = y := by
  rw [Metric.isUniformlyDiscreteSpace_iff]
  exact ⟨fun ⟨δ, hδ, hsep⟩ ↦ ⟨δ, hδ, fun x y hlt ↦ by_contra fun hne ↦ hlt.not_ge (hsep x y hne)⟩,
    fun ⟨ε, hε, himp⟩ ↦ ⟨ε, hε, fun x y hne ↦ le_of_not_gt fun hlt ↦ hne (himp x y hlt)⟩⟩

/-- Every finite metric space is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_of_finite {X : Type*} [MetricSpace X] [Finite X] :
    Metric.IsUniformlyDiscreteSpace X := by
  cases nonempty_fintype X; classical
  let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
  rw [Metric.isUniformlyDiscreteSpace_iff]
  by_cases hS : S.Nonempty
  · let D : Finset ℝ := S.image fun p : X × X ↦ dist p.1 p.2
    have hD : D.Nonempty := hS.image _
    obtain ⟨p₀, hp₀S, hmin_eq⟩ := Finset.mem_image.mp (D.min'_mem hD)
    refine ⟨D.min' hD, hmin_eq ▸ dist_pos.mpr (Finset.mem_filter.mp hp₀S).2, fun x y hxy ↦ ?_⟩
    exact D.min'_le (dist x y)
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun x y hxy ↦ ?_⟩
    have hmem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, hxy⟩
    rw [hS] at hmem; exact (Finset.notMem_empty _ hmem).elim

/-- Every digital image `X` equipped with `lpMetricSpace p X` is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_lpMetricSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) :
    @Metric.IsUniformlyDiscreteSpace X (lpMetricSpace p X).toPseudoMetricSpace :=
  (@Metric.isUniformlyDiscreteSpace_iff X (lpMetricSpace p X).toPseudoMetricSpace).mpr
    ⟨1, zero_lt_one, fun _ _ hne ↦ one_le_dist_lpMetricSpace_of_ne p hne⟩

/-- Every digital image equipped with `euclideanMetricSpace` is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_euclideanMetricSpace {n : ℕ} (X : Set (Fin n → ℤ)) :
    @Metric.IsUniformlyDiscreteSpace X (euclideanMetricSpace X).toPseudoMetricSpace :=
  isUniformlyDiscreteSpace_lpMetricSpace 2 X

/-- Every connected digital image equipped with `shortestPathMetricSpace` is uniformly discrete. -/
theorem isUniformlyDiscreteSpace_shortestPathMetricSpace {α : Type*} {κ : SimpleGraph α}
    {X : Set α} (hconn : (κ.induce X).Connected) :
    @Metric.IsUniformlyDiscreteSpace X (shortestPathMetricSpace hconn).toPseudoMetricSpace :=
  hconn.isUniformlyDiscreteSpace_metricSpace

/-- A sequence `u : ℕ → α` is eventually constant if `∃ m > 0, ∀ n > m, u n = u m`. -/
@[expose] def IsEventuallyConstant {α : Type*} (u : ℕ → α) : Prop :=
  ∃ m > 0, ∀ n > m, u n = u m

theorem isEventuallyConstant_def {α : Type*} (u : ℕ → α) :
    IsEventuallyConstant u = (∃ m > 0, ∀ n > m, u n = u m) := rfl

@[simp, grind =] theorem isEventuallyConstant_iff {α : Type*} {u : ℕ → α} :
    IsEventuallyConstant u ↔ ∃ m > 0, ∀ n > m, u n = u m := Iff.rfl

/-- Equivalence of `IsEventuallyConstant` with `∃ m : ℕ, ∀ n ≥ m, u n = u m`. -/
theorem isEventuallyConstant_iff_exists_ge {α : Type*} {u : ℕ → α} :
    IsEventuallyConstant u ↔ ∃ m : ℕ, ∀ n ≥ m, u n = u m := by
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, fun n hnm ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, Nat.succ_pos m, ?_⟩⟩
  · rcases eq_or_lt_of_le hnm with rfl | hgt <;> [rfl; exact hm n hgt]
  · exact fun n hn ↦ (hm n (by omega)).trans (hm (m + 1) (Nat.le_succ m)).symm

/-- Filter characterization of `IsEventuallyConstant` via `Filter.atTop`. -/
theorem isEventuallyConstant_iff_eventually_eq {α : Type*} {u : ℕ → α} :
    IsEventuallyConstant u ↔ ∃ a : α, ∀ᶠ n in Filter.atTop, u n = a := by
  rw [isEventuallyConstant_iff_exists_ge]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨u m, Filter.eventually_atTop.mpr ⟨m, hm⟩⟩, fun ⟨_, ha⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ha
  exact ⟨m, fun n hnm ↦ (hm n hnm).trans (hm m le_rfl).symm⟩

/-- In a uniformly discrete metric space, every Cauchy sequence is eventually constant. -/
theorem isEventuallyConstant_of_cauchySeq {X : Type*} [MetricSpace X]
    (hX : Metric.IsUniformlyDiscreteSpace X) {u : ℕ → X} (hu : CauchySeq u) :
    IsEventuallyConstant u := by
  obtain ⟨ε, hε, hsep⟩ := isUniformlyDiscreteSpace_iff_exists_lt_imp_eq.mp hX
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  exact isEventuallyConstant_iff_exists_ge.mpr
    ⟨N, fun n hn ↦ hsep (u n) (u N) (hN n hn N le_rfl)⟩

/-- Every uniformly discrete metric space is complete. -/
theorem completeSpace_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    (hX : Metric.IsUniformlyDiscreteSpace X) : CompleteSpace X :=
  Metric.complete_of_cauchySeq_tendsto fun _ hu ↦ by
    obtain ⟨a, ha⟩ :=
      isEventuallyConstant_iff_eventually_eq.mp (isEventuallyConstant_of_cauchySeq hX hu)
    exact ⟨a, tendsto_const_nhds.congr' (ha.mono fun _ hn ↦ hn.symm)⟩

/-- For finite nonempty `S : Set X`, `Metric.diam S` is the greatest pairwise distance in `S`. -/
theorem isGreatest_dist_diam_of_finite {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hfin : S.Finite) (hne : S.Nonempty) :
    IsGreatest ((fun p : X × X ↦ dist p.1 p.2) '' (S ×ˢ S)) (Metric.diam S) := by
  have himg_fin : ((fun p : X × X ↦ dist p.1 p.2) '' (S ×ˢ S)).Finite := (hfin.prod hfin).image _
  let F : Finset ℝ := himg_fin.toFinset
  have hF_ne : F.Nonempty := himg_fin.toFinset_nonempty.mpr ((hne.prod hne).image _)
  let M : ℝ := F.max' hF_ne
  have hM_mem : M ∈ (fun p : X × X ↦ dist p.1 p.2) '' (S ×ˢ S) :=
    himg_fin.mem_toFinset.mp (Finset.max'_mem F hF_ne)
  have ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hxy₀⟩ := hM_mem
  have hdiam_le : Metric.diam S ≤ M :=
    Metric.diam_le_of_forall_dist_le (hxy₀ ▸ dist_nonneg) fun x hx y hy ↦
      Finset.le_max' F (dist x y) (himg_fin.mem_toFinset.mpr ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
  have hdiam_eq : Metric.diam S = M := le_antisymm hdiam_le
    (hxy₀ ▸ Metric.dist_le_diam_of_mem hfin.isCompact.isBounded hx₀ hy₀)
  refine ⟨hdiam_eq ▸ hM_mem, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact Metric.dist_le_diam_of_mem hfin.isCompact.isBounded hx hy

/-- Every finite nonempty `S : Set X` attains `Metric.diam S` at a pair of points in `S`. -/
theorem exists_mem_dist_eq_diam_of_finite {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hfin : S.Finite) (hne : S.Nonempty) : ∃ x ∈ S, ∃ y ∈ S, Metric.diam S = dist x y := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := (isGreatest_dist_diam_of_finite hfin hne).1
  exact ⟨x, hx, y, hy, hxy.symm⟩

/-- On a finite nonempty pseudometric space `X`, `Metric.diam Set.univ` is the greatest distance. -/
theorem isGreatest_dist_diam_univ_of_finite {X : Type*} [PseudoMetricSpace X] [Finite X]
    [Nonempty X] :
    IsGreatest (Set.range fun p : X × X ↦ dist p.1 p.2) (Metric.diam (Set.univ : Set X)) := by
  have h := isGreatest_dist_diam_of_finite (Set.finite_univ (α := X)) Set.univ_nonempty
  rwa [Set.univ_prod_univ, Set.image_univ] at h

/-- Every finite nonempty pseudometric space `X` attains `Metric.diam Set.univ` at a pair in `X`. -/
theorem exists_dist_eq_diam_univ_of_finite {X : Type*} [PseudoMetricSpace X] [Finite X]
    [Nonempty X] : ∃ x y : X, Metric.diam (Set.univ : Set X) = dist x y := by
  obtain ⟨x, -, y, -, hxy⟩ :=
    exists_mem_dist_eq_diam_of_finite (Set.finite_univ (α := X)) Set.univ_nonempty
  exact ⟨x, y, hxy⟩

end UniformDiscretenessAndDiameter

end Papers.arxiv_2410_23459
