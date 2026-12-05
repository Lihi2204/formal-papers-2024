module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Polygonal
   equalities and $p$-negative type", arXiv:2404.06658, https://arxiv.org/abs/2404.06658, DOI:
   https://doi.org/10.1090/bproc/263. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.NegativeType.Basic

/-!
# Signed Simplices, $p$-Simplex Gaps, and Nontrivial $p$-Polygonal Equalities

This module formalizes the signed-simplex calculus and the quadratic-form characterization of
nontrivial $p$-polygonal equalities in pseudometric and metric spaces:

1. **Signed $(s, t)$-simplices (`Metric.SignedSimplex`)**: balanced tuples with `map`,
   `supportFinset`, and `netWeight`.
2. **$p$-simplex gap and $p$-polygonal equality (`SignedSimplex.gap`,
   `SignedSimplex.IsPolygonalEquality`)**: the gap $\gamma_p(Q)$, polygonal equality, and
   isometry invariance.
3. **Completely refined simplices and quadratic-form link (`SignedSimplex.IsCompletelyRefined`,
   `SignedSimplex.toZeroSumVec`, `SignedSimplex.toFintypeZeroSumVec`)**: the identity
   $\langle D_p \xi_Q, \xi_Q \rangle = -2 \gamma_p(Q)$ for every signed simplex $Q$ and
   $p \in \mathbb{R}$.
4. **Algorithmic reduction and dichotomy (`SignedSimplex.ofFinsetWeight`, `SignedSimplex.reduce`,
   `SignedSimplex.IsAllZeroWeights`, `SignedSimplex.IsDegenerate`, `SignedSimplex.IsNondegenerate`,
   `SignedSimplex.ofZeroSumVec`)**: canonical reduction to all-zero-weight or completely refined
   form preserving net weights and gaps, plus the converse from nonzero vectors in $F_0(X)$.
5. **Nontrivial $p$-polygonal equalities and $P_X$ (`Metric.AdmitsNontrivialPolygonalEquality`,
   `Metric.polygonalEqualitySet`)**: equivalence with nonzero $\xi \in F_0$ satisfying
   $\langle D_p \xi, \xi \rangle = 0$ on finite and general pseudometric spaces, isometric
   pushforward/invariance, and nonexistence at $p = 0$ on metric spaces.

## Main declarations

* `Metric.SignedSimplex`, `Metric.SignedSimplex.empty`, `Metric.SignedSimplex.map`,
  `Metric.SignedSimplex.supportFinset`, `Metric.SignedSimplex.netWeight`.
* `Metric.SignedSimplex.gap`, `Metric.SignedSimplex.IsPolygonalEquality`,
  `Metric.SignedSimplex.isPolygonalEquality_iff_gap_eq_zero`, `Metric.SignedSimplex.gap_map`.
* `Metric.SignedSimplex.IsCompletelyRefined`, `Metric.SignedSimplex.IsAllZeroWeights`,
  `Metric.SignedSimplex.IsCompletelyRefined.pos_s_iff_pos_t`.
* `Metric.SignedSimplex.toZeroSumVec`, `Metric.SignedSimplex.toFintypeZeroSumVec`,
  `Metric.SignedSimplex.inner_pDistLin_toZeroSumVec`,
  `Metric.SignedSimplex.inner_pDistLin_toFintypeZeroSumVec`.
* `Metric.SignedSimplex.ofFinsetWeight`, `Metric.SignedSimplex.reduce`,
  `Metric.SignedSimplex.IsDegenerate`, `Metric.SignedSimplex.IsNondegenerate`,
  `Metric.SignedSimplex.reduce_dichotomy`, `Metric.SignedSimplex.ofZeroSumVec`.
* `Metric.AdmitsNontrivialPolygonalEquality`, `Metric.polygonalEqualitySet`,
  `Metric.admitsNontrivialPolygonalEquality_iff_exists_zeroSumVec`,
  `Metric.admitsNontrivialPolygonalEquality_iff_exists_finset`,
  `Metric.admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec`,
  `Isometry.admitsNontrivialPolygonalEquality`, `Isometry.polygonalEqualitySet_subset`.

## Source correspondence

Corresponds to `main.tex` Sections 1–2:
* `\label{p-poly}`: `Metric.SignedSimplex`, `Metric.SignedSimplex.IsPolygonalEquality`,
  `Metric.SignedSimplex.gap`, `Metric.SignedSimplex.isPolygonalEquality_iff_gap_eq_zero`.
* `\label{link}`: `Metric.SignedSimplex.IsCompletelyRefined`,
  `Metric.SignedSimplex.inner_pDistLin_toZeroSumVec`,
  `Metric.SignedSimplex.inner_pDistLin_toFintypeZeroSumVec`,
  `Metric.SignedSimplex.ofZeroSumVec`, `Metric.SignedSimplex.inner_pDistLin_ofZeroSumVec`.
* Reduction dichotomy (lines 311–323): `Metric.SignedSimplex.reduce`,
  `Metric.SignedSimplex.reduce_gap`, `Metric.SignedSimplex.reduce_dichotomy`,
  `Metric.SignedSimplex.IsDegenerate`, `Metric.SignedSimplex.IsNondegenerate`,
  `Metric.AdmitsNontrivialPolygonalEquality`, `Metric.polygonalEqualitySet`.
* `\label{equiv-form}`: `Metric.admitsNontrivialPolygonalEquality_iff_exists_zeroSumVec`,
  `Metric.admitsNontrivialPolygonalEquality_iff_exists_finset`,
  `Metric.admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec`.

-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_06658

namespace Metric

open _root_.Metric

/-! ### Signed $(s, t)$-Simplices -/

/-- A signed $(s, t)$-simplex in a type $X$: two finite tuples of points
$x : \mathrm{Fin}\,s \to X$ and $y : \mathrm{Fin}\,t \to X$ with real weights
$m : \mathrm{Fin}\,s \to \mathbb{R}$ and $n : \mathrm{Fin}\,t \to \mathbb{R}$ satisfying the
balance condition $\sum_i m_i = \sum_j n_j$. -/
@[ext]
structure SignedSimplex (X : Type*) where
  /-- Number of points in the first tuple. -/ s : ℕ
  /-- Number of points in the second tuple. -/ t : ℕ
  /-- First tuple of points $x_1, \dots, x_s \in X$. -/ x : Fin s → X
  /-- Second tuple of points $y_1, \dots, y_t \in X$. -/ y : Fin t → X
  /-- Real weights $m_1, \dots, m_s$ attached to the first tuple. -/ m : Fin s → ℝ
  /-- Real weights $n_1, \dots, n_t$ attached to the second tuple. -/ n : Fin t → ℝ
  /-- Balance condition $\sum_i m_i = \sum_j n_j$. -/ sum_eq : ∑ i, m i = ∑ j, n j

namespace SignedSimplex

section Basic

/-- The empty signed $(0, 0)$-simplex in $X$. -/
@[expose] def empty (X : Type*) : SignedSimplex X :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩

/-- Definitional unfolding of `Metric.SignedSimplex.empty`. -/
theorem empty_def (X : Type*) :
    empty X = ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩ := by rfl

@[simp, grind =] theorem empty_s (X : Type*) : (empty X).s = 0 := by rfl
@[simp, grind =] theorem empty_t (X : Type*) : (empty X).t = 0 := by rfl

/-- Pushforward of a signed simplex along a map $f : X \to Y$, preserving sizes and weights. -/
@[expose] def map {X Y : Type*} (Q : SignedSimplex X) (f : X → Y) : SignedSimplex Y :=
  ⟨Q.s, Q.t, f ∘ Q.x, f ∘ Q.y, Q.m, Q.n, Q.sum_eq⟩

/-- Definitional unfolding of `Metric.SignedSimplex.map`. -/
theorem map_def {X Y : Type*} (Q : SignedSimplex X) (f : X → Y) :
    Q.map f = ⟨Q.s, Q.t, f ∘ Q.x, f ∘ Q.y, Q.m, Q.n, Q.sum_eq⟩ := by rfl

section MapLemmas
variable {X Y : Type*} (Q : SignedSimplex X) (f : X → Y)

@[simp, grind =] theorem map_s : (Q.map f).s = Q.s := by rfl
@[simp, grind =] theorem map_t : (Q.map f).t = Q.t := by rfl
@[simp, grind =] theorem map_x : (Q.map f).x = f ∘ Q.x := by rfl
@[simp, grind =] theorem map_y : (Q.map f).y = f ∘ Q.y := by rfl
@[simp, grind =] theorem map_m : (Q.map f).m = Q.m := by rfl
@[simp, grind =] theorem map_n : (Q.map f).n = Q.n := by rfl
@[simp, grind =] theorem map_id : Q.map id = Q := by rfl
@[simp, grind =] theorem map_comp {Z : Type*} (g : Y → Z) :
    (Q.map f).map g = Q.map (g ∘ f) := by rfl

end MapLemmas

/-- The finite set of all points appearing in either tuple of a signed simplex $Q$, constructed
classically without requiring `[DecidableEq X]`. -/
noncomputable def supportFinset {X : Type*} (Q : SignedSimplex X) : Finset X := by
  classical exact Finset.univ.image Q.x ∪ Finset.univ.image Q.y

@[simp, grind =] theorem mem_supportFinset_iff {X : Type*} {Q : SignedSimplex X} {z : X} :
    z ∈ Q.supportFinset ↔ (∃ i, Q.x i = z) ∨ (∃ j, Q.y j = z) := by
  unfold supportFinset; classical simp

/-- Every point in the first tuple of $Q$ lies in `Q.supportFinset`. -/
theorem x_mem_supportFinset {X : Type*} (Q : SignedSimplex X) (i : Fin Q.s) :
    Q.x i ∈ Q.supportFinset := mem_supportFinset_iff.mpr (Or.inl ⟨i, rfl⟩)

/-- Every point in the second tuple of $Q$ lies in `Q.supportFinset`. -/
theorem y_mem_supportFinset {X : Type*} (Q : SignedSimplex X) (j : Fin Q.t) :
    Q.y j ∈ Q.supportFinset := mem_supportFinset_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- The net weight of a signed simplex $Q$ at a point $z \in X$, defined as
$\sum_{x_i = z} m_i - \sum_{y_j = z} n_j$ without requiring `[DecidableEq X]`. -/
noncomputable def netWeight {X : Type*} (Q : SignedSimplex X) (z : X) : ℝ := by
  classical
  exact (∑ i ∈ Finset.univ.filter (fun i ↦ Q.x i = z), Q.m i) -
    (∑ j ∈ Finset.univ.filter (fun j ↦ Q.y j = z), Q.n j)

/-- Explicit formula for `Metric.SignedSimplex.netWeight` given `[DecidableEq X]`. -/
theorem netWeight_eq {X : Type*} [DecidableEq X] (Q : SignedSimplex X) (z : X) :
    Q.netWeight z =
      (∑ i ∈ Finset.univ.filter (fun i ↦ Q.x i = z), Q.m i) -
        (∑ j ∈ Finset.univ.filter (fun j ↦ Q.y j = z), Q.n j) := by
  unfold netWeight; classical
  congr 1 <;> exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

@[simp, grind =] theorem netWeight_empty {X : Type*} (z : X) : (empty X).netWeight z = 0 := by
  classical simp [netWeight_eq]

/-- The net weight of $Q$ vanishes outside `Q.supportFinset`. -/
theorem netWeight_eq_zero_of_notMem_supportFinset {X : Type*} {Q : SignedSimplex X} {z : X}
    (hz : z ∉ Q.supportFinset) : Q.netWeight z = 0 := by
  classical
  rw [mem_supportFinset_iff, not_or] at hz; push Not at hz; rw [netWeight_eq]
  have hx : Finset.univ.filter (fun i ↦ Q.x i = z) = ∅ := by ext i; simp [hz.1 i]
  have hy : Finset.univ.filter (fun j ↦ Q.y j = z) = ∅ := by ext j; simp [hz.2 j]
  simp [hx, hy]

/-- The net weights of $Q$ sum to zero over any finite subset containing `Q.supportFinset`. -/
theorem sum_netWeight_eq_zero {X : Type*} {Q : SignedSimplex X} {s : Finset X}
    (hs : Q.supportFinset ⊆ s) : ∑ z ∈ s, Q.netWeight z = 0 := by
  classical
  simp_rw [netWeight_eq, Finset.sum_sub_distrib]
  have hx : (∑ z ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ Q.x i = z), Q.m i) = ∑ i, Q.m i :=
    Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hs (Q.x_mem_supportFinset i)) Q.m
  have hy : (∑ z ∈ s, ∑ j ∈ Finset.univ.filter (fun j ↦ Q.y j = z), Q.n j) = ∑ j, Q.n j :=
    Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hs (Q.y_mem_supportFinset j)) Q.n
  rw [hx, hy, Q.sum_eq, sub_self]

/-- On a finite type $X$, the net weights of $Q$ sum to zero over all of $X$. -/
theorem sum_netWeight_fintype_eq_zero {X : Type*} [Fintype X] (Q : SignedSimplex X) :
    ∑ z : X, Q.netWeight z = 0 := sum_netWeight_eq_zero (Finset.subset_univ Q.supportFinset)

/-- Pushforward along an injective map preserves net weights on the image. -/
theorem netWeight_map_of_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    (Q : SignedSimplex X) (z : X) : (Q.map f).netWeight (f z) = Q.netWeight z := by
  classical rw [map_def, netWeight_eq, netWeight_eq]; simp only [Function.comp_apply, hf.eq_iff]

/-- Pushforward along a map has zero net weight outside its range. -/
theorem netWeight_map_of_notMem_range {X Y : Type*} (f : X → Y) (Q : SignedSimplex X) {w : Y}
    (hw : w ∉ Set.range f) : (Q.map f).netWeight w = 0 :=
  netWeight_eq_zero_of_notMem_supportFinset fun hmem ↦ by
    rcases mem_supportFinset_iff.mp hmem with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact hw ⟨Q.x i, hi⟩
    · exact hw ⟨Q.y j, hj⟩

end Basic

/-! ### $p$-Simplex Gap and $p$-Polygonal Equality -/

section GapAndPolygonalEquality

variable {X : Type*} [PseudoMetricSpace X]

/-- The $p$-simplex gap $\gamma_p(Q)$ of a signed simplex $Q$ in a pseudometric space $X$:
$\gamma_p(Q) = \sum_{i, j} m_i n_j d(x_i, y_j)^p
- \sum_{i_1 < i_2} m_{i_1} m_{i_2} d(x_{i_1}, x_{i_2})^p
- \sum_{j_1 < j_2} n_{j_1} n_{j_2} d(y_{j_1}, y_{j_2})^p$. -/
noncomputable def gap (Q : SignedSimplex X) (p : ℝ) : ℝ :=
  (∑ i : Fin Q.s, ∑ j : Fin Q.t, Q.m i * Q.n j * distPow p (Q.x i) (Q.y j)) -
    (∑ i₁ : Fin Q.s, ∑ i₂ with i₁ < i₂, Q.m i₁ * Q.m i₂ * distPow p (Q.x i₁) (Q.x i₂)) -
    (∑ j₁ : Fin Q.t, ∑ j₂ with j₁ < j₂, Q.n j₁ * Q.n j₂ * distPow p (Q.y j₁) (Q.y j₂))

/-- Definitional unfolding of `Metric.SignedSimplex.gap`. -/
theorem gap_def (Q : SignedSimplex X) (p : ℝ) : Q.gap p =
    (∑ i : Fin Q.s, ∑ j : Fin Q.t, Q.m i * Q.n j * distPow p (Q.x i) (Q.y j)) -
      (∑ i₁ : Fin Q.s, ∑ i₂ with i₁ < i₂, Q.m i₁ * Q.m i₂ * distPow p (Q.x i₁) (Q.x i₂)) -
      (∑ j₁ : Fin Q.t, ∑ j₂ with j₁ < j₂, Q.n j₁ * Q.n j₂ * distPow p (Q.y j₁) (Q.y j₂)) := by rfl

/-- A signed simplex $Q$ in a pseudometric space $X$ satisfies a $p$-polygonal equality if
$\sum_{i, j} m_i n_j d(x_i, y_j)^p
= \sum_{i_1 < i_2} m_{i_1} m_{i_2} d(x_{i_1}, x_{i_2})^p
+ \sum_{j_1 < j_2} n_{j_1} n_{j_2} d(y_{j_1}, y_{j_2})^p$. -/
def IsPolygonalEquality (Q : SignedSimplex X) (p : ℝ) : Prop :=
  (∑ i : Fin Q.s, ∑ j : Fin Q.t, Q.m i * Q.n j * distPow p (Q.x i) (Q.y j)) =
    (∑ i₁ : Fin Q.s, ∑ i₂ with i₁ < i₂, Q.m i₁ * Q.m i₂ * distPow p (Q.x i₁) (Q.x i₂)) +
      (∑ j₁ : Fin Q.t, ∑ j₂ with j₁ < j₂, Q.n j₁ * Q.n j₂ * distPow p (Q.y j₁) (Q.y j₂))

/-- Definitional unfolding of `Metric.SignedSimplex.IsPolygonalEquality`. -/
theorem isPolygonalEquality_def (Q : SignedSimplex X) (p : ℝ) : Q.IsPolygonalEquality p =
    ((∑ i : Fin Q.s, ∑ j : Fin Q.t, Q.m i * Q.n j * distPow p (Q.x i) (Q.y j)) =
      (∑ i₁ : Fin Q.s, ∑ i₂ with i₁ < i₂, Q.m i₁ * Q.m i₂ * distPow p (Q.x i₁) (Q.x i₂)) +
        (∑ j₁ : Fin Q.t, ∑ j₂ with j₁ < j₂, Q.n j₁ * Q.n j₂ * distPow p (Q.y j₁) (Q.y j₂))) := by
  rfl

@[simp, grind =] theorem isPolygonalEquality_iff_gap_eq_zero (Q : SignedSimplex X) (p : ℝ) :
    Q.IsPolygonalEquality p ↔ Q.gap p = 0 := by
  rw [isPolygonalEquality_def, gap_def]; constructor <;> intro h <;> linarith

@[simp, grind =] theorem gap_empty (p : ℝ) : (empty X).gap p = 0 := by simp [gap_def]

/-- Isometries preserve the $p$-simplex gap of any signed simplex. -/
theorem gap_map {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (Q : SignedSimplex X) (p : ℝ) : (Q.map f).gap p = Q.gap p := by
  rw [map_def, gap_def, gap_def]; simp only [Function.comp_apply, hf.distPow_comp]

end GapAndPolygonalEquality

/-! ### Completely Refined and All-Zero-Weight Simplices -/

section Refined

variable {X : Type*}

/-- A signed simplex $Q$ is **completely refined** if both tuples are nonempty, all $s + t$ points
$x_1, \dots, x_s, y_1, \dots, y_t$ are pairwise distinct, and all weights $m_i, n_j$ are strictly
positive. -/
def IsCompletelyRefined (Q : SignedSimplex X) : Prop :=
  0 < Q.s ∧ 0 < Q.t ∧ Function.Injective (Sum.elim Q.x Q.y) ∧
    (∀ i, 0 < Q.m i) ∧ (∀ j, 0 < Q.n j)

/-- Definitional unfolding of `Metric.SignedSimplex.IsCompletelyRefined`. -/
theorem isCompletelyRefined_def (Q : SignedSimplex X) :
    Q.IsCompletelyRefined = (0 < Q.s ∧ 0 < Q.t ∧ Function.Injective (Sum.elim Q.x Q.y) ∧
      (∀ i, 0 < Q.m i) ∧ (∀ j, 0 < Q.n j)) := by rfl

@[simp, grind =] theorem isCompletelyRefined_iff (Q : SignedSimplex X) :
    Q.IsCompletelyRefined ↔ 0 < Q.s ∧ 0 < Q.t ∧ Function.Injective (Sum.elim Q.x Q.y) ∧
      (∀ i, 0 < Q.m i) ∧ (∀ j, 0 < Q.n j) := by rfl

/-- A signed simplex $Q$ has **all zero weights** if $m_i = 0$ and $n_j = 0$ for all $i, j$. -/
def IsAllZeroWeights (Q : SignedSimplex X) : Prop := (∀ i, Q.m i = 0) ∧ (∀ j, Q.n j = 0)

/-- Definitional unfolding of `Metric.SignedSimplex.IsAllZeroWeights`. -/
theorem isAllZeroWeights_def (Q : SignedSimplex X) :
    Q.IsAllZeroWeights = ((∀ i, Q.m i = 0) ∧ (∀ j, Q.n j = 0)) := by rfl

@[simp, grind =] theorem isAllZeroWeights_iff (Q : SignedSimplex X) :
    Q.IsAllZeroWeights ↔ (∀ i, Q.m i = 0) ∧ (∀ j, Q.n j = 0) := by rfl

/-- The empty signed simplex has all zero weights. -/
theorem isAllZeroWeights_empty : (empty X).IsAllZeroWeights :=
  ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩

/-- A signed simplex with all zero weights has identically zero net weight. -/
theorem IsAllZeroWeights.netWeight_eq_zero {Q : SignedSimplex X} (hQ : Q.IsAllZeroWeights)
    (z : X) : Q.netWeight z = 0 := by
  classical rw [netWeight_eq]; simp [hQ.1, hQ.2]

/-- For a signed simplex with strictly positive weights, $0 < Q.s \iff 0 < Q.t$. -/
theorem IsCompletelyRefined.pos_s_iff_pos_t (Q : SignedSimplex X) (hm : ∀ i, 0 < Q.m i)
    (hn : ∀ j, 0 < Q.n j) : 0 < Q.s ↔ 0 < Q.t := by
  constructor
  · intro hs; by_contra ht
    have hpos : 0 < ∑ i : Fin Q.s, Q.m i :=
      Finset.sum_pos (fun i _ ↦ hm i) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    have : IsEmpty (Fin Q.t) := Nat.eq_zero_of_not_pos ht ▸ Fin.isEmpty
    linarith [Q.sum_eq, Fintype.sum_empty Q.n]
  · intro ht; by_contra hs
    have hpos : 0 < ∑ j : Fin Q.t, Q.n j :=
      Finset.sum_pos (fun j _ ↦ hn j) ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    have : IsEmpty (Fin Q.s) := Nat.eq_zero_of_not_pos hs ▸ Fin.isEmpty
    linarith [Q.sum_eq, Fintype.sum_empty Q.m]

/-- For a signed simplex with pairwise distinct points across both tuples, the net weight at $x_i$
equals $m_i$. -/
theorem netWeight_x_of_injective {Q : SignedSimplex X}
    (hinj : Function.Injective (Sum.elim Q.x Q.y)) (i : Fin Q.s) :
    Q.netWeight (Q.x i) = Q.m i := by
  classical
  rw [netWeight_eq]
  have hx : Finset.univ.filter (fun i' ↦ Q.x i' = Q.x i) = {i} := by
    ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Sum.inl.inj (hinj h), fun h ↦ h ▸ rfl⟩
  have hy : Finset.univ.filter (fun j ↦ Q.y j = Q.x i) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h ↦ Sum.inr_ne_inl (hinj h)
  simp [hx, hy]

/-- For a signed simplex with pairwise distinct points across both tuples, the net weight at $y_j$
equals $-n_j$. -/
theorem netWeight_y_of_injective {Q : SignedSimplex X}
    (hinj : Function.Injective (Sum.elim Q.x Q.y)) (j : Fin Q.t) :
    Q.netWeight (Q.y j) = -Q.n j := by
  classical
  rw [netWeight_eq]
  have hx : Finset.univ.filter (fun i ↦ Q.x i = Q.y j) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h ↦ Sum.inl_ne_inr (hinj h)
  have hy : Finset.univ.filter (fun j' ↦ Q.y j' = Q.y j) = {j} := by
    ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Sum.inr.inj (hinj h), fun h ↦ h ▸ rfl⟩
  simp [hx, hy]

/-- Every completely refined simplex has at least one point with nonzero net weight. -/
theorem IsCompletelyRefined.exists_netWeight_ne_zero {Q : SignedSimplex X}
    (hQ : Q.IsCompletelyRefined) : ∃ z : X, Q.netWeight z ≠ 0 := by
  rcases hQ with ⟨hs, _, hinj, hm, _⟩
  exact ⟨Q.x ⟨0, hs⟩, by rw [netWeight_x_of_injective hinj]; exact (hm ⟨0, hs⟩).ne'⟩

/-- Pushforward along an injective map preserves complete refinement. -/
theorem IsCompletelyRefined.map {Y : Type*} {Q : SignedSimplex X} (hQ : Q.IsCompletelyRefined)
    {f : X → Y} (hf : Function.Injective f) : (Q.map f).IsCompletelyRefined := by
  rcases hQ with ⟨hs, ht, hinj, hm, hn⟩
  refine ⟨hs, ht, ?_, hm, hn⟩
  have hcomp : Sum.elim (Q.map f).x (Q.map f).y = f ∘ Sum.elim Q.x Q.y := by
    ext u; cases u <;> rfl
  rw [hcomp]; exact hf.comp hinj

end Refined

/-! ### Associated Zero-Sum Vectors and Quadratic-Form Link -/

section QuadraticLink

/-- The Euclidean vector on a finite subset $s \subseteq X$ whose coordinate at $u \in s$ is the
net weight of $Q$ at $u$. -/
noncomputable def toZeroSumVec {X : Type*} (Q : SignedSimplex X) (s : Finset X) :
    EuclideanSpace ℝ s :=
  WithLp.toLp 2 fun u : s ↦ Q.netWeight u.1

/-- Definitional unfolding of `Metric.SignedSimplex.toZeroSumVec`. -/
theorem toZeroSumVec_def {X : Type*} (Q : SignedSimplex X) (s : Finset X) :
    Q.toZeroSumVec s = WithLp.toLp 2 fun u : s ↦ Q.netWeight u.1 := by rfl

@[simp, grind =] theorem ofLp_toZeroSumVec {X : Type*} (Q : SignedSimplex X) (s : Finset X)
    (u : s) : (Q.toZeroSumVec s).ofLp u = Q.netWeight u.1 := by rfl

/-- When $Q.\mathrm{supportFinset} \subseteq s$, `Q.toZeroSumVec s` lies in the zero-sum
hyperplane $F_0(s)$. -/
theorem toZeroSumVec_mem_zeroSumSubmodule {X : Type*} {Q : SignedSimplex X} {s : Finset X}
    (hs : Q.supportFinset ⊆ s) : Q.toZeroSumVec s ∈ EuclideanSpace.zeroSumSubmodule s := by
  rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
  simpa only [ofLp_toZeroSumVec, Finset.sum_coe_sort s Q.netWeight] using sum_netWeight_eq_zero hs

/-- The ambient Euclidean vector in $\mathbb{R}^X$ whose coordinate at $x \in X$ is the net weight
of $Q$ at $x$. -/
noncomputable def toFintypeZeroSumVec {X : Type*} (Q : SignedSimplex X) :
    EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x : X ↦ Q.netWeight x

/-- Definitional unfolding of `Metric.SignedSimplex.toFintypeZeroSumVec`. -/
theorem toFintypeZeroSumVec_def {X : Type*} (Q : SignedSimplex X) :
    Q.toFintypeZeroSumVec = WithLp.toLp 2 fun x : X ↦ Q.netWeight x := by rfl

@[simp, grind =] theorem ofLp_toFintypeZeroSumVec {X : Type*} (Q : SignedSimplex X)
    (x : X) : Q.toFintypeZeroSumVec.ofLp x = Q.netWeight x := by rfl

/-- On a finite type $X$, `Q.toFintypeZeroSumVec` lies in `EuclideanSpace.zeroSumSubmodule X`. -/
theorem toFintypeZeroSumVec_mem_zeroSumSubmodule {X : Type*} [Fintype X] (Q : SignedSimplex X) :
    Q.toFintypeZeroSumVec ∈ EuclideanSpace.zeroSumSubmodule X :=
  EuclideanSpace.mem_zeroSumSubmodule_iff.mpr (sum_netWeight_fintype_eq_zero Q)

/-- Extending `Q.toZeroSumVec s` by zero from any finite subset containing `Q.supportFinset`
recovers `Q.toFintypeZeroSumVec`. -/
theorem extendZero_toZeroSumVec {X : Type*} {Q : SignedSimplex X} {s : Finset X}
    (hs : Q.supportFinset ⊆ s) :
    EuclideanSpace.extendZero s (Q.toZeroSumVec s) = Q.toFintypeZeroSumVec := by
  ext x; by_cases hx : x ∈ s
  · simp [hx]
  · simp only [EuclideanSpace.ofLp_extendZero_of_notMem _ hx, ofLp_toFintypeZeroSumVec]
    exact (netWeight_eq_zero_of_notMem_supportFinset fun hmem ↦ hx (hs hmem)).symm

private lemma two_mul_sum_lt_eq_sum_all {n : ℕ} (a : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, K i i = 0) (hsymm : ∀ i j, K i j = K j i) :
    2 * (∑ i₁ : Fin n, ∑ i₂ with i₁ < i₂, a i₁ * a i₂ * K i₁ i₂) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, a i₁ * a i₂ * K i₁ i₂ := by
  have hrow : ∀ i₁ : Fin n, (∑ i₂ : Fin n, a i₁ * a i₂ * K i₁ i₂) =
      (∑ i₂ with i₁ < i₂, a i₁ * a i₂ * K i₁ i₂) +
        (∑ i₂ with i₂ < i₁, a i₁ * a i₂ * K i₁ i₂) := fun i₁ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i₂ ↦ i₁ < i₂)]
    congr 1; refine (Finset.sum_subset ?_ ?_).symm
    · intro i₂ hi₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
      exact not_lt.mpr hi₂.le
    · intro i₂ hi₂ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₂ hnot
      have heq : i₂ = i₁ := le_antisymm hi₂ hnot; subst heq; simp [hdiag]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap : (∑ i₁ : Fin n, ∑ i₂ with i₂ < i₁, a i₁ * a i₂ * K i₁ i₂) =
      ∑ i₁ : Fin n, ∑ i₂ with i₁ < i₂, a i₁ * a i₂ * K i₁ i₂ := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
    split_ifs <;> simp [hsymm i₁ i₂, mul_comm, mul_left_comm]
  rw [hswap, two_mul]

private lemma sum_fiberwise_bilinear {X : Type*} [DecidableEq X] {a b : ℕ} {s : Finset X}
    (f : Fin a → X) (g : Fin b → X) (hf : ∀ i, f i ∈ s) (hg : ∀ j, g j ∈ s)
    (c : Fin a → ℝ) (d : Fin b → ℝ) (K : X → X → ℝ) :
    (∑ u ∈ s, ∑ v ∈ s,
        K u v * (∑ i ∈ Finset.univ.filter (fun i ↦ f i = u), c i) *
          (∑ j ∈ Finset.univ.filter (fun j ↦ g j = v), d j)) =
      ∑ i : Fin a, ∑ j : Fin b, c i * d j * K (f i) (g j) := by
  have hinner : ∀ u ∈ s,
      (∑ v ∈ s, K u v * (∑ i ∈ Finset.univ.filter (fun i ↦ f i = u), c i) *
          (∑ j ∈ Finset.univ.filter (fun j ↦ g j = v), d j)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ f i = u),
          ∑ j : Fin b, c i * d j * K (f i) (g j) := fun u _ ↦ by
    have hfactor :
        (∑ v ∈ s, K u v * (∑ i ∈ Finset.univ.filter (fun i ↦ f i = u), c i) *
            (∑ j ∈ Finset.univ.filter (fun j ↦ g j = v), d j)) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ f i = u), c i) *
            (∑ v ∈ s, ∑ j ∈ Finset.univ.filter (fun j ↦ g j = v), d j * K u (g j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show K u v * (∑ i ∈ Finset.univ.filter (fun i ↦ f i = u), c i) *
          (∑ j ∈ Finset.univ.filter (fun j ↦ g j = v), d j) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ f i = u), c i) *
          (K u v * ∑ j ∈ Finset.univ.filter (fun j ↦ g j = v), d j) by ring]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]; ring
    rw [hfactor, Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hg j) (fun j ↦ d j * K u (g j)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, ← (Finset.mem_filter.mp hi).2]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hinner]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hf i)
    (fun i ↦ ∑ j : Fin b, c i * d j * K (f i) (g j))

/-- Fundamental quadratic-form identity: for every signed simplex $Q$ in a pseudometric space $X$,
every finite subset $s \supseteq Q.\mathrm{supportFinset}$, and every $p \in \mathbb{R}$,
$$\langle D_p \xi_Q, \xi_Q \rangle = -2 \gamma_p(Q).$$ -/
theorem inner_pDistLin_toZeroSumVec {X : Type*} [PseudoMetricSpace X] {Q : SignedSimplex X}
    {s : Finset X} (hs : Q.supportFinset ⊆ s) (p : ℝ) :
    ⟪pDistLin p s (Q.toZeroSumVec s), Q.toZeroSumVec s⟫_ℝ = -2 * Q.gap p := by
  classical
  let wx : X → ℝ := fun z ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ Q.x i = z), Q.m i
  let wy : X → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ Q.y j = z), Q.n j
  have hnw : ∀ z, Q.netWeight z = wx z - wy z := fun z ↦ netWeight_eq Q z
  have hiso : Isometry (Subtype.val : s → X) := Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [inner_pDistLin_self]
  have hcoe : (∑ u : s, ∑ v : s, distPow p u v * (Q.toZeroSumVec s).ofLp u *
      (Q.toZeroSumVec s).ofLp v) =
      ∑ u ∈ s, ∑ v ∈ s, distPow p u v * (wx u - wy u) * (wx v - wy v) := by
    have h1 : ∀ u : s, (∑ v : s, distPow p u v * (Q.toZeroSumVec s).ofLp u *
        (Q.toZeroSumVec s).ofLp v) =
        ∑ v ∈ s, distPow p u.1 v * (wx u.1 - wy u.1) * (wx v - wy v) := fun u ↦ by
      simp_rw [ofLp_toZeroSumVec, hnw, ← hiso.distPow_comp p u]
      exact Finset.sum_coe_sort s fun v ↦ distPow p u.1 v * (wx u.1 - wy u.1) * (wx v - wy v)
    simp_rw [h1]
    exact Finset.sum_coe_sort s fun u ↦
      ∑ v ∈ s, distPow p u v * (wx u - wy u) * (wx v - wy v)
  rw [hcoe]
  have hexpand : ∀ u v : X, distPow p u v * (wx u - wy u) * (wx v - wy v) =
      distPow p u v * wx u * wx v - distPow p u v * wx u * wy v -
        distPow p u v * wy u * wx v + distPow p u v * wy u * wy v := fun _ _ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hxx := sum_fiberwise_bilinear Q.x Q.x (fun i ↦ hs (Q.x_mem_supportFinset i))
    (fun i ↦ hs (Q.x_mem_supportFinset i)) Q.m Q.m (distPow p)
  have hxy := sum_fiberwise_bilinear Q.x Q.y (fun i ↦ hs (Q.x_mem_supportFinset i))
    (fun j ↦ hs (Q.y_mem_supportFinset j)) Q.m Q.n (distPow p)
  have hyx : (∑ u ∈ s, ∑ v ∈ s, distPow p u v * wy u * wx v) =
      ∑ i : Fin Q.s, ∑ j : Fin Q.t, Q.m i * Q.n j * distPow p (Q.x i) (Q.y j) := by
    rw [sum_fiberwise_bilinear Q.y Q.x (fun j ↦ hs (Q.y_mem_supportFinset j))
      (fun i ↦ hs (Q.x_mem_supportFinset i)) Q.n Q.m (distPow p), Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [distPow_comm p (Q.y j) (Q.x i)]; ring
  have hyy := sum_fiberwise_bilinear Q.y Q.y (fun j ↦ hs (Q.y_mem_supportFinset j))
    (fun j ↦ hs (Q.y_mem_supportFinset j)) Q.n Q.n (distPow p)
  rw [hxx, hxy, hyx, hyy]
  have h2x := two_mul_sum_lt_eq_sum_all Q.m (fun i₁ i₂ ↦ distPow p (Q.x i₁) (Q.x i₂))
    (fun i ↦ distPow_self p (Q.x i)) (fun i₁ i₂ ↦ distPow_comm p (Q.x i₁) (Q.x i₂))
  have h2y := two_mul_sum_lt_eq_sum_all Q.n (fun j₁ j₂ ↦ distPow p (Q.y j₁) (Q.y j₂))
    (fun j ↦ distPow_self p (Q.y j)) (fun j₁ j₂ ↦ distPow_comm p (Q.y j₁) (Q.y j₂))
  rw [gap_def]; linarith

/-- Fundamental quadratic-form identity on a finite pseudometric space $X$:
$\langle D_p \xi_Q, \xi_Q \rangle = -2 \gamma_p(Q)$ for every signed simplex $Q$ and every
$p \in \mathbb{R}$. -/
theorem inner_pDistLin_toFintypeZeroSumVec {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (Q : SignedSimplex X) (p : ℝ) :
    ⟪pDistLin p X Q.toFintypeZeroSumVec, Q.toFintypeZeroSumVec⟫_ℝ = -2 * Q.gap p := by
  have hs : Q.supportFinset ⊆ (Finset.univ : Finset X) := Finset.subset_univ _
  rw [← extendZero_toZeroSumVec hs, inner_pDistLin_extendZero, inner_pDistLin_toZeroSumVec hs]

/-- Two signed simplices with identical net weight function have the same $p$-simplex gap for
every $p \in \mathbb{R}$. -/
theorem gap_eq_of_netWeight_eq {X : Type*} [PseudoMetricSpace X] {Q₁ Q₂ : SignedSimplex X}
    (h : Q₁.netWeight = Q₂.netWeight) (p : ℝ) : Q₁.gap p = Q₂.gap p := by
  classical
  let s : Finset X := Q₁.supportFinset ∪ Q₂.supportFinset
  have hvec : Q₁.toZeroSumVec s = Q₂.toZeroSumVec s := by ext u; exact congr_fun h u.1
  have h₁ := inner_pDistLin_toZeroSumVec (Q := Q₁) (s := s) Finset.subset_union_left p
  have h₂ := inner_pDistLin_toZeroSumVec (Q := Q₂) (s := s) Finset.subset_union_right p
  rw [hvec] at h₁; linarith

end QuadraticLink

/-! ### Canonical Reduction, Dichotomy, and Converse Construction -/

section Reduction

private lemma sum_filter_pos_eq_neg_sum_filter_neg {α : Type*} (s : Finset α) (w : α → ℝ)
    [DecidablePred (fun z ↦ 0 < w z)] [DecidablePred (fun z ↦ w z < 0)]
    (hw : ∑ z ∈ s, w z = 0) :
    ∑ z ∈ s.filter (fun z ↦ 0 < w z), w z = -(∑ z ∈ s.filter (fun z ↦ w z < 0), w z) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun z ↦ 0 < w z) w).symm
  have hnonpos : ∑ z ∈ s.filter (fun z ↦ ¬ 0 < w z), w z =
      ∑ z ∈ s.filter (fun z ↦ w z < 0), w z := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, not_lt.mpr hz.2.le⟩
    · intro z hz hnot; simp only [Finset.mem_filter, not_and, not_lt] at hz hnot
      exact le_antisymm hz.2 (hnot hz.1)
  linarith

/-- Given a finite subset $s \subseteq X$ and a function $w : X \to \mathbb{R}$ summing to zero
on $s$, build the canonical signed simplex whose first tuple enumerates $\{z \in s \mid w(z) > 0\}$
with weights $w(z)$ and whose second tuple enumerates $\{z \in s \mid w(z) < 0\}$ with weights
$-w(z)$. -/
noncomputable def ofFinsetWeight {X : Type*} (s : Finset X) (w : X → ℝ)
    (hw : ∑ z ∈ s, w z = 0) : SignedSimplex X := by
  classical
  let pos := s.filter (fun z ↦ 0 < w z)
  let neg := s.filter (fun z ↦ w z < 0)
  let ep : Fin pos.card ≃ pos := (Fintype.equivFinOfCardEq (Fintype.card_coe pos)).symm
  let en : Fin neg.card ≃ neg := (Fintype.equivFinOfCardEq (Fintype.card_coe neg)).symm
  refine ⟨pos.card, neg.card, fun i ↦ (ep i).1, fun j ↦ (en j).1,
    fun i ↦ w (ep i).1, fun j ↦ -w (en j).1, ?_⟩
  have hm : (∑ i : Fin pos.card, w (ep i).1) = ∑ z ∈ pos, w z := by
    rw [ep.sum_comp (fun u : pos ↦ w u.1), Finset.sum_coe_sort pos w]
  have hn : (∑ j : Fin neg.card, -w (en j).1) = -(∑ z ∈ neg, w z) := by
    rw [en.sum_comp (fun v : neg ↦ -w v.1), Finset.sum_coe_sort neg (fun z ↦ -w z),
      Finset.sum_neg_distrib]
  rw [hm, hn]; exact sum_filter_pos_eq_neg_sum_filter_neg s w hw

section OfFinsetWeightAPI

variable {X : Type*} {s : Finset X} {w : X → ℝ} (hw : ∑ z ∈ s, w z = 0)

/-- All first-tuple weights of `ofFinsetWeight s w hw` are strictly positive. -/
theorem ofFinsetWeight_m_pos (i : Fin (ofFinsetWeight s w hw).s) :
    0 < (ofFinsetWeight s w hw).m i := by
  unfold ofFinsetWeight; classical
  set pos := s.filter (fun z ↦ 0 < w z)
  set ep : Fin pos.card ≃ pos := (Fintype.equivFinOfCardEq (Fintype.card_coe pos)).symm
  exact (Finset.mem_filter.mp (ep i).2).2

/-- All second-tuple weights of `ofFinsetWeight s w hw` are strictly positive. -/
theorem ofFinsetWeight_n_pos (j : Fin (ofFinsetWeight s w hw).t) :
    0 < (ofFinsetWeight s w hw).n j := by
  unfold ofFinsetWeight; classical
  set neg := s.filter (fun z ↦ w z < 0)
  set en : Fin neg.card ≃ neg := (Fintype.equivFinOfCardEq (Fintype.card_coe neg)).symm
  exact neg_pos.mpr (Finset.mem_filter.mp (en j).2).2

/-- All points appearing across both tuples of `ofFinsetWeight s w hw` are pairwise distinct. -/
theorem ofFinsetWeight_injective :
    Function.Injective (Sum.elim (ofFinsetWeight s w hw).x (ofFinsetWeight s w hw).y) := by
  unfold ofFinsetWeight; classical
  set pos := s.filter (fun z ↦ 0 < w z); set neg := s.filter (fun z ↦ w z < 0)
  set ep : Fin pos.card ≃ pos := (Fintype.equivFinOfCardEq (Fintype.card_coe pos)).symm
  set en : Fin neg.card ≃ neg := (Fintype.equivFinOfCardEq (Fintype.card_coe neg)).symm
  rintro (i₁ | j₁) (i₂ | j₂) hab
  · exact congrArg Sum.inl (ep.injective (Subtype.ext hab))
  · have hpos : 0 < w (ep i₁).1 := (Finset.mem_filter.mp (ep i₁).2).2
    have hneg : w (en j₂).1 < 0 := (Finset.mem_filter.mp (en j₂).2).2
    dsimp only [Sum.elim_inl, Sum.elim_inr] at hab; linarith [hab ▸ hpos]
  · have hneg : w (en j₁).1 < 0 := (Finset.mem_filter.mp (en j₁).2).2
    have hpos : 0 < w (ep i₂).1 := (Finset.mem_filter.mp (ep i₂).2).2
    dsimp only [Sum.elim_inl, Sum.elim_inr] at hab; linarith [hab ▸ hneg]
  · exact congrArg Sum.inr (en.injective (Subtype.ext hab))

/-- The support of `ofFinsetWeight s w hw` consists of the elements of $s$ where $w$ is nonzero. -/
theorem mem_supportFinset_ofFinsetWeight_iff (z : X) :
    z ∈ (ofFinsetWeight s w hw).supportFinset ↔ z ∈ s ∧ w z ≠ 0 := by
  rw [mem_supportFinset_iff]; unfold ofFinsetWeight; classical
  set pos := s.filter (fun z ↦ 0 < w z); set neg := s.filter (fun z ↦ w z < 0)
  set ep : Fin pos.card ≃ pos := (Fintype.equivFinOfCardEq (Fintype.card_coe pos)).symm
  set en : Fin neg.card ≃ neg := (Fintype.equivFinOfCardEq (Fintype.card_coe neg)).symm
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · have hm := Finset.mem_filter.mp (ep i).2; exact hi ▸ ⟨hm.1, hm.2.ne'⟩
    · have hm := Finset.mem_filter.mp (en j).2; exact hj ▸ ⟨hm.1, hm.2.ne⟩
  · rintro ⟨hz, hwz⟩
    rcases lt_or_gt_of_ne hwz with hlt | hgt
    · right; have hm : z ∈ neg := Finset.mem_filter.mpr ⟨hz, hlt⟩
      exact ⟨en.symm ⟨z, hm⟩, congrArg Subtype.val (en.apply_symm_apply ⟨z, hm⟩)⟩
    · left; have hm : z ∈ pos := Finset.mem_filter.mpr ⟨hz, hgt⟩
      exact ⟨ep.symm ⟨z, hm⟩, congrArg Subtype.val (ep.apply_symm_apply ⟨z, hm⟩)⟩

/-- For $z \in s$, the net weight of `ofFinsetWeight s w hw` at $z$ equals $w(z)$. -/
theorem netWeight_ofFinsetWeight_of_mem {z : X} (hz : z ∈ s) :
    (ofFinsetWeight s w hw).netWeight z = w z := by
  have hinj := ofFinsetWeight_injective hw
  have hm_eq : ∀ i, (ofFinsetWeight s w hw).m i = w ((ofFinsetWeight s w hw).x i) := fun _ ↦ by
    unfold ofFinsetWeight; classical rfl
  have hn_eq : ∀ j, (ofFinsetWeight s w hw).n j = -w ((ofFinsetWeight s w hw).y j) := fun _ ↦ by
    unfold ofFinsetWeight; classical rfl
  rcases lt_trichotomy (w z) 0 with hlt | heq | hgt
  · rcases mem_supportFinset_iff.mp ((mem_supportFinset_ofFinsetWeight_iff hw z).mpr
      ⟨hz, hlt.ne⟩) with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hpos := ofFinsetWeight_m_pos hw i; rw [hm_eq, hi] at hpos; linarith
    · rw [← hj, netWeight_y_of_injective hinj j, hn_eq, hj, neg_neg]
  · refine (netWeight_eq_zero_of_notMem_supportFinset ?_).trans heq.symm
    rw [mem_supportFinset_ofFinsetWeight_iff]; simp [heq]
  · rcases mem_supportFinset_iff.mp ((mem_supportFinset_ofFinsetWeight_iff hw z).mpr
      ⟨hz, hgt.ne'⟩) with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hi, netWeight_x_of_injective hinj i, hm_eq, hi]
    · have hpos := ofFinsetWeight_n_pos hw j; rw [hn_eq, hj] at hpos; linarith

/-- For $z \notin s$, the net weight of `ofFinsetWeight s w hw` at $z$ is $0$. -/
theorem netWeight_ofFinsetWeight_of_notMem {z : X} (hz : z ∉ s) :
    (ofFinsetWeight s w hw).netWeight z = 0 :=
  netWeight_eq_zero_of_notMem_supportFinset fun h ↦
    hz ((mem_supportFinset_ofFinsetWeight_iff hw z).mp h).1

/-- `ofFinsetWeight s w hw` is completely refined if and only if $w$ does not vanish identically
on $s$. -/
theorem isCompletelyRefined_ofFinsetWeight_iff :
    (ofFinsetWeight s w hw).IsCompletelyRefined ↔ ∃ z ∈ s, w z ≠ 0 := by
  constructor
  · intro hcr; rcases hcr.exists_netWeight_ne_zero with ⟨z, hz⟩
    by_cases hzs : z ∈ s
    · rw [netWeight_ofFinsetWeight_of_mem hw hzs] at hz; exact ⟨z, hzs, hz⟩
    · exact (hz (netWeight_ofFinsetWeight_of_notMem hw hzs)).elim
  · rintro ⟨z, hzs, hwz⟩
    have hm := ofFinsetWeight_m_pos hw; have hn := ofFinsetWeight_n_pos hw
    have hinj := ofFinsetWeight_injective hw
    rcases mem_supportFinset_iff.mp
      ((mem_supportFinset_ofFinsetWeight_iff hw z).mpr ⟨hzs, hwz⟩) with ⟨i, _⟩ | ⟨j, _⟩
    · have hs : 0 < (ofFinsetWeight s w hw).s := Nat.pos_of_ne_zero (Fin.pos i).ne'
      exact ⟨hs, (IsCompletelyRefined.pos_s_iff_pos_t _ hm hn).mp hs, hinj, hm, hn⟩
    · have ht : 0 < (ofFinsetWeight s w hw).t := Nat.pos_of_ne_zero (Fin.pos j).ne'
      exact ⟨(IsCompletelyRefined.pos_s_iff_pos_t _ hm hn).mpr ht, ht, hinj, hm, hn⟩

/-- `ofFinsetWeight s w hw` has all zero weights if and only if $w$ vanishes identically on $s$. -/
theorem isAllZeroWeights_ofFinsetWeight_iff :
    (ofFinsetWeight s w hw).IsAllZeroWeights ↔ ∀ z ∈ s, w z = 0 := by
  refine ⟨fun hzero z hzs ↦ ?_, fun hzero ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [← netWeight_ofFinsetWeight_of_mem hw hzs]; exact hzero.netWeight_eq_zero z
  · have hm := (mem_supportFinset_ofFinsetWeight_iff hw _).mp
      ((ofFinsetWeight s w hw).x_mem_supportFinset i)
    exact (hm.2 (hzero _ hm.1)).elim
  · have hm := (mem_supportFinset_ofFinsetWeight_iff hw _).mp
      ((ofFinsetWeight s w hw).y_mem_supportFinset j)
    exact (hm.2 (hzero _ hm.1)).elim

end OfFinsetWeightAPI

section ReduceAPI
variable {X : Type*}

/-- Canonical algorithmic reduction of a signed simplex $Q$: merges duplicate points, cancels
opposite weights, and deletes zero-weight points. -/
noncomputable def reduce (Q : SignedSimplex X) : SignedSimplex X :=
  ofFinsetWeight Q.supportFinset Q.netWeight (sum_netWeight_eq_zero subset_rfl)

/-- Definitional unfolding of `Metric.SignedSimplex.reduce`. -/
theorem reduce_def (Q : SignedSimplex X) :
    Q.reduce =
      ofFinsetWeight Q.supportFinset Q.netWeight (sum_netWeight_eq_zero subset_rfl) := by rfl

/-- Algorithmic reduction preserves the net weight at every point $z \in X$. -/
@[simp, grind =] theorem reduce_netWeight (Q : SignedSimplex X) :
    Q.reduce.netWeight = Q.netWeight := by
  ext z; rw [reduce_def]
  by_cases hz : z ∈ Q.supportFinset
  · exact netWeight_ofFinsetWeight_of_mem _ hz
  · rw [netWeight_ofFinsetWeight_of_notMem _ hz, netWeight_eq_zero_of_notMem_supportFinset hz]

/-- Algorithmic reduction preserves the $p$-simplex gap for every $p \in \mathbb{R}$. -/
@[simp, grind =] theorem reduce_gap [PseudoMetricSpace X] (Q : SignedSimplex X) (p : ℝ) :
    Q.reduce.gap p = Q.gap p := gap_eq_of_netWeight_eq Q.reduce_netWeight p

/-- A signed simplex $Q$ is **nondegenerate** if its canonical reduction is completely refined. -/
def IsNondegenerate (Q : SignedSimplex X) : Prop := Q.reduce.IsCompletelyRefined

/-- Definitional unfolding of `Metric.SignedSimplex.IsNondegenerate`. -/
theorem isNondegenerate_def (Q : SignedSimplex X) :
    Q.IsNondegenerate = Q.reduce.IsCompletelyRefined := by rfl

/-- A signed simplex $Q$ is **degenerate** if its canonical reduction has all zero weights. -/
def IsDegenerate (Q : SignedSimplex X) : Prop := Q.reduce.IsAllZeroWeights

/-- Definitional unfolding of `Metric.SignedSimplex.IsDegenerate`. -/
theorem isDegenerate_def (Q : SignedSimplex X) :
    Q.IsDegenerate = Q.reduce.IsAllZeroWeights := by rfl

/-- A signed simplex $Q$ is nondegenerate if and only if some point has nonzero net weight. -/
theorem isNondegenerate_iff_exists_netWeight_ne_zero (Q : SignedSimplex X) :
    Q.IsNondegenerate ↔ ∃ z : X, Q.netWeight z ≠ 0 := by
  rw [isNondegenerate_def, reduce_def, isCompletelyRefined_ofFinsetWeight_iff]
  refine ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_, hz⟩⟩
  by_contra hnot; exact hz (netWeight_eq_zero_of_notMem_supportFinset hnot)

/-- A signed simplex $Q$ is degenerate if and only if all its net weights vanish. -/
theorem isDegenerate_iff_netWeight_eq_zero (Q : SignedSimplex X) :
    Q.IsDegenerate ↔ ∀ z : X, Q.netWeight z = 0 := by
  rw [isDegenerate_def, reduce_def, isAllZeroWeights_ofFinsetWeight_iff]
  refine ⟨fun h z ↦ ?_, fun h z _ ↦ h z⟩
  by_cases hz : z ∈ Q.supportFinset
  · exact h z hz
  · exact netWeight_eq_zero_of_notMem_supportFinset hz

/-- A signed simplex fails to be nondegenerate if and only if its reduction has all zero weights. -/
theorem not_isNondegenerate_iff_reduce_isAllZeroWeights (Q : SignedSimplex X) :
    ¬ Q.IsNondegenerate ↔ Q.reduce.IsAllZeroWeights := by
  rw [isNondegenerate_iff_exists_netWeight_ne_zero, ← isDegenerate_def,
    isDegenerate_iff_netWeight_eq_zero]; push Not; rfl

/-- A signed simplex is degenerate if and only if it is not nondegenerate. -/
theorem isDegenerate_iff_not_isNondegenerate (Q : SignedSimplex X) :
    Q.IsDegenerate ↔ ¬ Q.IsNondegenerate :=
  (not_isNondegenerate_iff_reduce_isAllZeroWeights Q).symm

/-- Dichotomy for algorithmic reduction: `Q.reduce` either has all zero weights or is completely
refined. -/
theorem reduce_dichotomy (Q : SignedSimplex X) :
    Q.reduce.IsAllZeroWeights ∨ Q.reduce.IsCompletelyRefined := by
  by_cases h : Q.IsNondegenerate
  · exact Or.inr h
  · exact Or.inl ((not_isNondegenerate_iff_reduce_isAllZeroWeights Q).mp h)

/-- Every signed simplex with all zero weights is not nondegenerate. -/
theorem IsAllZeroWeights.not_isNondegenerate {Q : SignedSimplex X} (hQ : Q.IsAllZeroWeights) :
    ¬ Q.IsNondegenerate := by
  rw [← isDegenerate_iff_not_isNondegenerate, isDegenerate_iff_netWeight_eq_zero]
  exact hQ.netWeight_eq_zero

/-- Every signed simplex with all zero weights is degenerate. -/
theorem IsAllZeroWeights.isDegenerate {Q : SignedSimplex X} (hQ : Q.IsAllZeroWeights) :
    Q.IsDegenerate := (isDegenerate_iff_not_isNondegenerate Q).mpr hQ.not_isNondegenerate

/-- Dichotomy in terms of degeneracy: `Q.reduce` is either degenerate or completely refined. -/
theorem reduce_isDegenerate_or_isCompletelyRefined (Q : SignedSimplex X) :
    Q.reduce.IsDegenerate ∨ Q.reduce.IsCompletelyRefined :=
  Q.reduce_dichotomy.imp IsAllZeroWeights.isDegenerate id

/-- Every completely refined signed simplex is nondegenerate. -/
theorem IsCompletelyRefined.isNondegenerate {Q : SignedSimplex X} (hQ : Q.IsCompletelyRefined) :
    Q.IsNondegenerate :=
  (isNondegenerate_iff_exists_netWeight_ne_zero Q).mpr hQ.exists_netWeight_ne_zero

/-- For any finite subset $s \supseteq Q.\mathrm{supportFinset}$, `Q.toZeroSumVec s` is nonzero if
and only if $Q$ is nondegenerate. -/
theorem toZeroSumVec_ne_zero_iff {Q : SignedSimplex X} {s : Finset X} (hs : Q.supportFinset ⊆ s) :
    Q.toZeroSumVec s ≠ 0 ↔ Q.IsNondegenerate := by
  rw [isNondegenerate_iff_exists_netWeight_ne_zero, ne_eq, ← not_iff_not, not_not, not_exists]
  simp_rw [not_ne_iff]
  refine ⟨fun h0 z ↦ ?_, fun hz ↦ by ext u; simp [hz u.1]⟩
  by_cases hz : z ∈ s
  · simpa [ofLp_toZeroSumVec] using congr_fun (congr_arg WithLp.ofLp h0) ⟨z, hz⟩
  · exact netWeight_eq_zero_of_notMem_supportFinset fun hmem ↦ hz (hs hmem)

/-- The ambient vector `Q.toFintypeZeroSumVec` is nonzero if and only if $Q$ is nondegenerate. -/
theorem toFintypeZeroSumVec_ne_zero_iff (Q : SignedSimplex X) :
    Q.toFintypeZeroSumVec ≠ 0 ↔ Q.IsNondegenerate := by
  rw [isNondegenerate_iff_exists_netWeight_ne_zero, ne_eq, ← not_iff_not, not_not, not_exists]
  simp_rw [not_ne_iff]
  refine ⟨fun h0 z ↦ ?_, fun hz ↦ by ext z; simp [hz z]⟩
  simpa [ofLp_toFintypeZeroSumVec] using congr_fun (congr_arg WithLp.ofLp h0) z

/-- Pushforward along an injective map preserves nondegeneracy. -/
theorem IsNondegenerate.map {Y : Type*} {Q : SignedSimplex X} (hQ : Q.IsNondegenerate)
    {f : X → Y} (hf : Function.Injective f) : (Q.map f).IsNondegenerate := by
  rw [isNondegenerate_iff_exists_netWeight_ne_zero] at hQ ⊢
  rcases hQ with ⟨z, hz⟩; exact ⟨f z, by rwa [netWeight_map_of_injective hf]⟩

end ReduceAPI

/-- Converse construction: given a finite type $X$ and a zero-sum vector $\xi \in F_0(X)$,
construct the canonical signed simplex whose net weight vector is $\xi$. -/
noncomputable def ofZeroSumVec {X : Type*} [Fintype X] (ξ : EuclideanSpace ℝ X)
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) : SignedSimplex X :=
  ofFinsetWeight Finset.univ ξ.ofLp (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ)

/-- Definitional unfolding of `Metric.SignedSimplex.ofZeroSumVec`. -/
theorem ofZeroSumVec_def {X : Type*} [Fintype X] (ξ : EuclideanSpace ℝ X)
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ofZeroSumVec ξ hξ =
      ofFinsetWeight Finset.univ ξ.ofLp (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ) := by rfl

@[simp, grind =] theorem netWeight_ofZeroSumVec {X : Type*} [Fintype X] (ξ : EuclideanSpace ℝ X)
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) (x : X) :
    (ofZeroSumVec ξ hξ).netWeight x = ξ.ofLp x :=
  netWeight_ofFinsetWeight_of_mem _ (Finset.mem_univ x)

@[simp, grind =] theorem toFintypeZeroSumVec_ofZeroSumVec {X : Type*} [Fintype X]
    (ξ : EuclideanSpace ℝ X) (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    (ofZeroSumVec ξ hξ).toFintypeZeroSumVec = ξ := by ext x; simp

/-- When $\xi \in F_0(X)$ is nonzero, `SignedSimplex.ofZeroSumVec ξ hξ` is completely refined. -/
theorem isCompletelyRefined_ofZeroSumVec {X : Type*} [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) (hne : ξ ≠ 0) :
    (ofZeroSumVec ξ hξ).IsCompletelyRefined := by
  rw [ofZeroSumVec_def, isCompletelyRefined_ofFinsetWeight_iff]
  by_contra h; push Not at h; exact hne (by ext x; exact h x (Finset.mem_univ x))

/-- Quadratic-form identity for `SignedSimplex.ofZeroSumVec`:
$\langle D_p \xi, \xi \rangle = -2 \gamma_p(Q_\xi)$ for every $\xi \in F_0(X)$ and
$p \in \mathbb{R}$. -/
theorem inner_pDistLin_ofZeroSumVec {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {ξ : EuclideanSpace ℝ X} (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) (p : ℝ) :
    ⟪pDistLin p X ξ, ξ⟫_ℝ = -2 * (ofZeroSumVec ξ hξ).gap p := by
  simpa only [toFintypeZeroSumVec_ofZeroSumVec] using
    inner_pDistLin_toFintypeZeroSumVec (ofZeroSumVec ξ hξ) p

end Reduction

end SignedSimplex

/-! ### Nontrivial $p$-Polygonal Equalities and $P_X$ -/

section PolygonalEqualitySet

/-- A pseudometric space $X$ **admits a nontrivial $p$-polygonal equality** if there exists a
nondegenerate signed simplex $Q$ in $X$ with $\gamma_p(Q) = 0$. -/
def AdmitsNontrivialPolygonalEquality (p : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ Q : SignedSimplex X, Q.IsNondegenerate ∧ Q.gap p = 0

/-- Definitional unfolding of `Metric.AdmitsNontrivialPolygonalEquality`. -/
theorem admitsNontrivialPolygonalEquality_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    AdmitsNontrivialPolygonalEquality p X =
      (∃ Q : SignedSimplex X, Q.IsNondegenerate ∧ Q.gap p = 0) := by rfl

/-- The polygonal equality set $P_X = \{p \ge 0 \mid X \text{ admits a nontrivial }
p\text{-polygonal equality}\}$. -/
def polygonalEqualitySet (X : Type*) [PseudoMetricSpace X] : Set ℝ :=
  {p : ℝ | 0 ≤ p ∧ AdmitsNontrivialPolygonalEquality p X}

/-- Definitional unfolding of `Metric.polygonalEqualitySet`. -/
theorem polygonalEqualitySet_def (X : Type*) [PseudoMetricSpace X] :
    polygonalEqualitySet X = {p : ℝ | 0 ≤ p ∧ AdmitsNontrivialPolygonalEquality p X} := by rfl

section GeneralSpace
variable {X Y : Type*} [PseudoMetricSpace X]

@[simp, grind =] theorem admitsNontrivialPolygonalEquality_iff {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔
      ∃ Q : SignedSimplex X, Q.IsNondegenerate ∧ Q.gap p = 0 := by rfl

/-- Equivalent formulation using completely refined signed simplices. -/
theorem admitsNontrivialPolygonalEquality_iff_exists_isCompletelyRefined {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔
      ∃ Q : SignedSimplex X, Q.IsCompletelyRefined ∧ Q.gap p = 0 :=
  ⟨fun ⟨Q, hQ, hgap⟩ ↦ ⟨Q.reduce, hQ, by rwa [Q.reduce_gap]⟩,
    fun ⟨Q, hQ, hgap⟩ ↦ ⟨Q, hQ.isNondegenerate, hgap⟩⟩

/-- Equivalent formulation using `SignedSimplex.IsPolygonalEquality`. -/
theorem admitsNontrivialPolygonalEquality_iff_exists_isPolygonalEquality {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔
      ∃ Q : SignedSimplex X, Q.IsNondegenerate ∧ Q.IsPolygonalEquality p := by
  simp_rw [SignedSimplex.isPolygonalEquality_iff_gap_eq_zero]; rfl

@[simp, grind =] theorem mem_polygonalEqualitySet_iff {p : ℝ} :
    p ∈ polygonalEqualitySet X ↔ 0 ≤ p ∧ AdmitsNontrivialPolygonalEquality p X := by rfl

/-- Characterization of nontrivial $p$-polygonal equalities on a finite pseudometric space $X$:
$X$ admits a nontrivial $p$-polygonal equality if and only if there exists a nonzero vector
$\xi \in F_0(X)$ such that $\langle D_p \xi, \xi \rangle = 0$. -/
theorem admitsNontrivialPolygonalEquality_iff_exists_zeroSumVec [Fintype X] {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔
      ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 ∧ ⟪pDistLin p X ξ, ξ⟫_ℝ = 0 := by
  constructor
  · rintro ⟨Q, hQ, hgap⟩
    refine ⟨Q.toFintypeZeroSumVec, Q.toFintypeZeroSumVec_mem_zeroSumSubmodule,
      Q.toFintypeZeroSumVec_ne_zero_iff.mpr hQ, ?_⟩
    rw [Q.inner_pDistLin_toFintypeZeroSumVec, hgap, mul_zero]
  · rintro ⟨ξ, hξ, hne, hquad⟩
    refine ⟨SignedSimplex.ofZeroSumVec ξ hξ,
      (SignedSimplex.isCompletelyRefined_ofZeroSumVec hξ hne).isNondegenerate, ?_⟩
    linarith [SignedSimplex.inner_pDistLin_ofZeroSumVec hξ p]

/-- Characterization of nontrivial $p$-polygonal equalities on an arbitrary pseudometric space $X$
via nonzero zero-sum vectors supported on finite subsets $s \subseteq X$. -/
theorem admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔
      ∃ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s ∧ ξ ≠ 0 ∧ ⟪pDistLin p s ξ, ξ⟫_ℝ = 0 := by
  constructor
  · rintro ⟨Q, hQ, hgap⟩
    refine ⟨Q.supportFinset, Q.toZeroSumVec Q.supportFinset,
      Q.toZeroSumVec_mem_zeroSumSubmodule subset_rfl,
      (Q.toZeroSumVec_ne_zero_iff subset_rfl).mpr hQ, ?_⟩
    rw [Q.inner_pDistLin_toZeroSumVec subset_rfl, hgap, mul_zero]
  · rintro ⟨s, ξ, hξ, hne, hquad⟩
    let Qs : SignedSimplex s := SignedSimplex.ofZeroSumVec ξ hξ
    have hcr := SignedSimplex.isCompletelyRefined_ofZeroSumVec hξ hne
    have hgap_s : Qs.gap p = 0 := by linarith [SignedSimplex.inner_pDistLin_ofZeroSumVec hξ p]
    have hiso : Isometry (Subtype.val : s → X) := Isometry.of_dist_eq fun _ _ ↦ rfl
    exact ⟨Qs.map Subtype.val, (hcr.map Subtype.val_injective).isNondegenerate,
      by rw [Qs.gap_map hiso p, hgap_s]⟩

/-- Existence of a nontrivial $p$-polygonal equality in a pseudometric space $X$ is determined on
finite subsets of $X$. -/
theorem admitsNontrivialPolygonalEquality_iff_exists_finset {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔
      ∃ s : Finset X, AdmitsNontrivialPolygonalEquality p s := by
  rw [admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec]
  simp_rw [admitsNontrivialPolygonalEquality_iff_exists_zeroSumVec]

/-- Pushforward of nontrivial $p$-polygonal equalities along an injective isometry between
pseudometric spaces. -/
theorem Isometry.admitsNontrivialPolygonalEquality_of_injective [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hinj : Function.Injective f) {p : ℝ}
    (hX : AdmitsNontrivialPolygonalEquality p X) : AdmitsNontrivialPolygonalEquality p Y :=
  let ⟨Q, hQ, hgap⟩ := hX; ⟨Q.map f, hQ.map hinj, by rw [Q.gap_map hf, hgap]⟩

/-- Covariant monotonicity of `Metric.polygonalEqualitySet` along an injective isometry between
pseudometric spaces. -/
theorem Isometry.polygonalEqualitySet_subset_of_injective [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hinj : Function.Injective f) :
    polygonalEqualitySet X ⊆ polygonalEqualitySet Y :=
  fun _ ⟨hp, hX⟩ ↦
    ⟨hp, Isometry.admitsNontrivialPolygonalEquality_of_injective hf hinj hX⟩

/-- Isometric equivalences preserve existence of nontrivial $p$-polygonal equalities. -/
theorem IsometryEquiv.admitsNontrivialPolygonalEquality_iff [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔ AdmitsNontrivialPolygonalEquality p Y :=
  ⟨Isometry.admitsNontrivialPolygonalEquality_of_injective e.isometry e.injective,
    Isometry.admitsNontrivialPolygonalEquality_of_injective e.symm.isometry e.symm.injective⟩

/-- Isometric equivalences preserve `Metric.polygonalEqualitySet`. -/
theorem IsometryEquiv.polygonalEqualitySet_eq [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    polygonalEqualitySet X = polygonalEqualitySet Y :=
  Set.Subset.antisymm
    (Isometry.polygonalEqualitySet_subset_of_injective e.isometry e.injective)
    (Isometry.polygonalEqualitySet_subset_of_injective e.symm.isometry e.symm.injective)

/-- No subsingleton pseudometric space admits a nontrivial $p$-polygonal equality. -/
theorem not_admitsNontrivialPolygonalEquality_of_subsingleton [Subsingleton X] (p : ℝ) :
    ¬ AdmitsNontrivialPolygonalEquality p X := by
  rw [admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec]
  rintro ⟨_, ξ, hξ, hne, _⟩
  rw [EuclideanSpace.zeroSumSubmodule_eq_bot_of_subsingleton, Submodule.mem_bot] at hξ
  exact hne hξ

end GeneralSpace

@[simp, grind =] theorem polygonalEqualitySet_of_subsingleton (X : Type*) [PseudoMetricSpace X]
    [Subsingleton X] : polygonalEqualitySet X = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
    not_admitsNontrivialPolygonalEquality_of_subsingleton p hp.2

/-- Pushforward of nontrivial $p$-polygonal equalities along an isometry from a metric space into
a pseudometric space. -/
theorem Isometry.admitsNontrivialPolygonalEquality {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {p : ℝ}
    (hX : AdmitsNontrivialPolygonalEquality p X) : AdmitsNontrivialPolygonalEquality p Y :=
  Isometry.admitsNontrivialPolygonalEquality_of_injective hf hf.injective hX

/-- Covariant monotonicity of `Metric.polygonalEqualitySet` along an isometry from a metric space
into a pseudometric space. -/
theorem Isometry.polygonalEqualitySet_subset {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    polygonalEqualitySet X ⊆ polygonalEqualitySet Y :=
  Isometry.polygonalEqualitySet_subset_of_injective hf hf.injective

/-- No metric space admits a nontrivial $0$-polygonal equality. -/
theorem not_admitsNontrivialPolygonalEquality_zero (X : Type*) [MetricSpace X] :
    ¬ AdmitsNontrivialPolygonalEquality 0 X := by
  rw [admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec]
  rintro ⟨_, ξ, hξ, hne, hquad⟩
  rw [inner_pDistLin_zero hξ] at hquad; linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- $0$ never belongs to `Metric.polygonalEqualitySet X` for a metric space $X$. -/
theorem zero_notMem_polygonalEqualitySet (X : Type*) [MetricSpace X] :
    (0 : ℝ) ∉ polygonalEqualitySet X := fun h ↦ not_admitsNontrivialPolygonalEquality_zero X h.2

end PolygonalEqualitySet

end Metric

end Papers.arxiv_2404_06658
