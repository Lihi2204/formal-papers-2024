module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Cannon, Daryl DeFord, Moon Duchin,
   "Repetition effects in a Sequential Monte Carlo sampler", arXiv:2409.19017,
   https://arxiv.org/abs/2409.19017v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Descendancy Diagrams, Active Counts, and the Uniform Diagram Law

This module formalizes the combinatorial genealogy of descendancy diagrams $\mathcal{D}(S, k)$ for
Sequential Monte Carlo (SMC) sampling under standard Lean axioms.

A $k$-district descendancy diagram of sample width $S$ consists of $k - 1$ levels (generations)
indexed $i = 1, \dots, k - 1$ from bottom to top, linked by $k - 2$ parent-selection maps
`Fin S → Fin S`. Tracking only nodes with at least one bottom-level descendant yields the active
node sets, active counts $X_i(D)$, descendant counts $d(i, w)$, surviving top-level ancestor count
$A(D) = X_{k - 1}(D)$, diagram-level shared-district multiplicity $G(D, j)$, and lowest
mega-ancestor level $F(D, \varphi)$.

## Main declarations

- `Papers.arxiv_2409_19017.DescendancyDiagram`: $k$-district descendancy diagrams of width $S$,
  with `DecidableEq`, `Fintype`, `Inhabited`, and exact cardinality $S^{(k - 2) S}$.
- `Papers.arxiv_2409_19017.ancestorAt`, `Papers.arxiv_2409_19017.IsActiveNode`,
  `Papers.arxiv_2409_19017.activeNodes`, `Papers.arxiv_2409_19017.activeCount`: bottom-to-top
  ancestry paths, active node sets, and active counts $X_i(D)$, together with monotonicity and
  bounds.
- `Papers.arxiv_2409_19017.descendantCount`, `Papers.arxiv_2409_19017.maxDescendantCount`,
  `Papers.arxiv_2409_19017.survivingAncestors`,
  `Papers.arxiv_2409_19017.survivingAncestorCount`,
  `Papers.arxiv_2409_19017.diagramSharedPlans`,
  `Papers.arxiv_2409_19017.megaAncestorLevel`: descendant multiplicities $d(i, w)$, maximum
  descendant counts, surviving ancestors $A(D)$, shared-district diagram counts $G(D, j)$, and
  lowest mega-ancestor level $F(D, \varphi)$ with threshold and vacuity characterizations.
- `Papers.arxiv_2409_19017.truncateDiagram`, `Papers.arxiv_2409_19017.splitDiagramEquiv`,
  `Papers.arxiv_2409_19017.stepDiagramEquiv`: prefix-truncation and one-step decompositions of
  descendancy diagrams.
- `Papers.arxiv_2409_19017.uniformDiagramProb`,
  `Papers.arxiv_2409_19017.uniformDiagramMeasure`,
  `Papers.arxiv_2409_19017.uniformDiagramPMF`,
  `Papers.arxiv_2409_19017.expectedActiveCount`,
  `Papers.arxiv_2409_19017.expectedSurvivingAncestors`: uniform probability model on
  $\mathcal{D}(S, k)$ and expected active/surviving ancestor counts $A(S, k)$, including
  invariance of $\mathbb{E}[X_i]$ with respect to $k$ once $i \le k - 1$.

## Source correspondence

- `aoas-template.tex` (`arXiv:2409.19017v1`):
  - Section 1.1 (`\label{Q:winners}`, lines 199–246) and Section 2.3
    (Table 3 caption and lines 645–660): `DescendancyDiagram`, `ancestorAt`, `activeNodes`,
    `activeCount`, `descendantCount`, `survivingAncestors`, `survivingAncestorCount`,
    `expectedSurvivingAncestors`, `diagramSharedPlans`, `megaAncestorLevel`,
    `megaAncestorLevel_le_iff`, `megaAncestorLevel_eq_one_of_mul_lt_one`.
  - Section 2.2 (lines 326–327): `expectedActiveCount_eq_of_le`.

## Formalization Notes

None (see `Papers/arxiv_2409_19017/CoalescentMarkovChain.lean` and
`Papers/arxiv_2409_19017/LimitingBehavior.lean` for Section 2.1 and Section 2.2 errata).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_19017

/-! ### 1. Descendancy Diagrams and Active / Descendant Statistics -/

/-- A $k$-district descendancy diagram of sample width $S$, recording the $k - 2$ parent-selection
maps between consecutive levels $1, \dots, k - 1$ from bottom to top. -/
@[ext]
structure DescendancyDiagram (S k : ℕ) where
  /-- For transition step `s : Fin (k - 2)`, `parent s u` is the level-`(s.1 + 2)` parent chosen
  by node `u : Fin S` at level `s.1 + 1`. -/
  parent : Fin (k - 2) → Fin S → Fin S

/-- Canonical equivalence between `DescendancyDiagram S k` and `Fin (k - 2) → Fin S → Fin S`. -/
def descendancyDiagramEquiv (S k : ℕ) :
    DescendancyDiagram S k ≃ (Fin (k - 2) → Fin S → Fin S) where
  toFun D := D.parent
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem descendancyDiagramEquiv_apply {S k : ℕ} (D : DescendancyDiagram S k) :
    descendancyDiagramEquiv S k D = D.parent := rfl

@[simp, grind =]
theorem descendancyDiagramEquiv_symm_apply {S k : ℕ} (p : Fin (k - 2) → Fin S → Fin S) :
    (descendancyDiagramEquiv S k).symm p = ⟨p⟩ := rfl

/-- Decidable equality on `DescendancyDiagram S k`. -/
instance instDecidableEqDescendancyDiagram (S k : ℕ) : DecidableEq (DescendancyDiagram S k) :=
  Equiv.decidableEq (descendancyDiagramEquiv S k)

/-- Finite enumeration of all $k$-district descendancy diagrams of width $S$. -/
instance instFintypeDescendancyDiagram (S k : ℕ) : Fintype (DescendancyDiagram S k) :=
  Fintype.ofEquiv (Fin (k - 2) → Fin S → Fin S) (descendancyDiagramEquiv S k).symm

/-- Canonical identity-parent inhabitant of `DescendancyDiagram S k`. -/
instance instInhabitedDescendancyDiagram (S k : ℕ) : Inhabited (DescendancyDiagram S k) :=
  ⟨⟨fun _ ↦ id⟩⟩

/-- Discrete measurable space structure on `DescendancyDiagram S k`. -/
instance instMeasurableSpaceDescendancyDiagram (S k : ℕ) :
    MeasurableSpace (DescendancyDiagram S k) := ⊤

/-- Every subset of `DescendancyDiagram S k` is measurable under the discrete sigma-algebra. -/
instance instDiscreteMeasurableSpaceDescendancyDiagram (S k : ℕ) :
    DiscreteMeasurableSpace (DescendancyDiagram S k) := ⟨fun _ ↦ trivial⟩

/-- The total number of $k$-district descendancy diagrams of width $S$ is $S^{(k - 2) S}$. -/
@[simp]
theorem card_descendancyDiagram (S k : ℕ) :
    Fintype.card (DescendancyDiagram S k) = S ^ ((k - 2) * S) := by
  rw [Fintype.card_congr (descendancyDiagramEquiv S k), Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- `DescendancyDiagram S k` always has strictly positive cardinality. -/
theorem card_descendancyDiagram_pos (S k : ℕ) : 0 < Fintype.card (DescendancyDiagram S k) :=
  Fintype.card_pos

/-- The ancestor at level `i` of bottom-level node `u : Fin S` in descendancy diagram `D`.
Levels are indexed `1, ..., k - 1` from bottom to top, with `ancestorAt D 0 u = u`,
`ancestorAt D 1 u = u`, and levels above `k - 1` stabilizing at level `k - 1`. -/
def ancestorAt {S k : ℕ} (D : DescendancyDiagram S k) : ℕ → Fin S → Fin S
  | 0, u => u
  | 1, u => u
  | m + 2, u =>
    if h : m < k - 2 then D.parent ⟨m, h⟩ (ancestorAt D (m + 1) u) else ancestorAt D (m + 1) u

@[simp, grind =]
theorem ancestorAt_zero {S k : ℕ} (D : DescendancyDiagram S k) (u : Fin S) :
    ancestorAt D 0 u = u := rfl

@[simp, grind =]
theorem ancestorAt_one {S k : ℕ} (D : DescendancyDiagram S k) (u : Fin S) :
    ancestorAt D 1 u = u := rfl

/-- Unfolding identity for `ancestorAt` at level `m + 2`. -/
theorem ancestorAt_add_two {S k : ℕ} (D : DescendancyDiagram S k) (m : ℕ) (u : Fin S) :
    ancestorAt D (m + 2) u =
      if h : m < k - 2 then D.parent ⟨m, h⟩ (ancestorAt D (m + 1) u)
      else ancestorAt D (m + 1) u := rfl

/-- One-step recursion for `ancestorAt` between valid levels `i` and `i + 1` (`1 ≤ i`,
`i + 1 ≤ k - 1`). -/
theorem ancestorAt_succ {S k : ℕ} (D : DescendancyDiagram S k) {i : ℕ} (hi : 1 ≤ i)
    (hk : i + 1 ≤ k - 1) (u : Fin S) :
    ancestorAt D (i + 1) u = D.parent ⟨i - 1, by omega⟩ (ancestorAt D i u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [ancestorAt_add_two]
  split_ifs with h
  · rfl
  · omega

/-- Above level `k - 1`, `ancestorAt` stabilizes. -/
theorem ancestorAt_succ_of_ge {S k : ℕ} (D : DescendancyDiagram S k) {i : ℕ} (hi : 1 ≤ i)
    (hk : k - 1 ≤ i) (u : Fin S) :
    ancestorAt D (i + 1) u = ancestorAt D i u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [ancestorAt_add_two]
  split_ifs with h
  · omega
  · rfl

/-- Monotone composition factor relating `ancestorAt D j` to `ancestorAt D i` for `1 ≤ i ≤ j`. -/
theorem exists_map_ancestorAt_eq {S k : ℕ} (D : DescendancyDiagram S k) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    ∃ g : Fin S → Fin S, ∀ u : Fin S, ancestorAt D j u = g (ancestorAt D i u) := by
  induction hij with
  | refl => exact ⟨id, fun _ ↦ rfl⟩
  | @step m him ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hi him)
    by_cases hr : r < k - 2
    · exact ⟨fun w ↦ D.parent ⟨r, hr⟩ (g w), fun u ↦ by
        rw [ancestorAt_add_two, dite_eq_left hr, hg]⟩
    · exact ⟨g, fun u ↦ by rw [ancestorAt_add_two, dite_eq_right hr, hg]⟩

/-- Predicate asserting that node `w : Fin S` at level `i` is active, i.e., has at least one
descendant in the bottom generation. -/
def IsActiveNode {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) (w : Fin S) : Prop :=
  ∃ u : Fin S, ancestorAt D i u = w

theorem isActiveNode_def {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) (w : Fin S) :
    IsActiveNode D i w ↔ ∃ u : Fin S, ancestorAt D i u = w := Iff.rfl

/-- The finite set of active nodes at level `i` in descendancy diagram `D`. -/
def activeNodes {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) : Finset (Fin S) :=
  Finset.univ.image (ancestorAt D i)

theorem activeNodes_def {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) :
    activeNodes D i = Finset.univ.image (ancestorAt D i) := rfl

@[simp, grind =]
theorem mem_activeNodes_iff {S k : ℕ} {D : DescendancyDiagram S k} {i : ℕ} {w : Fin S} :
    w ∈ activeNodes D i ↔ IsActiveNode D i w := by
  simp [activeNodes_def, isActiveNode_def]

/-- The number of active nodes $X_i(D)$ at level `i` in descendancy diagram `D`. -/
def activeCount {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) : ℕ :=
  (activeNodes D i).card

theorem activeCount_def {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) :
    activeCount D i = (activeNodes D i).card := rfl

/-- At the bottom level `i = 1`, every node in `Fin S` is active. -/
@[simp]
theorem activeNodes_one {S k : ℕ} (D : DescendancyDiagram S k) :
    activeNodes D 1 = Finset.univ := by ext w; simp [activeNodes_def]

/-- At the bottom level `i = 1`, the active node count equals `S`. -/
@[simp]
theorem activeCount_one {S k : ℕ} (D : DescendancyDiagram S k) : activeCount D 1 = S := by
  simp [activeCount_def]

/-- The active nodes at level `i + 1` are the image of the active nodes at level `i` under the
`(i - 1)`-th parent selection map. -/
theorem activeNodes_succ {S k : ℕ} (D : DescendancyDiagram S k) {i : ℕ} (hi : 1 ≤ i)
    (hk : i + 1 ≤ k - 1) :
    activeNodes D (i + 1) = (activeNodes D i).image (D.parent ⟨i - 1, by omega⟩) := by
  ext w
  simp only [activeNodes_def, Finset.mem_image, Finset.mem_univ, true_and,
    ancestorAt_succ D hi hk]
  exact ⟨fun ⟨u, h⟩ ↦ ⟨ancestorAt D i u, ⟨u, rfl⟩, h⟩, fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨u, h⟩⟩

/-- Whenever `1 ≤ S`, every level has at least one active node. -/
theorem one_le_activeCount {S k : ℕ} (D : DescendancyDiagram S k) (hS : 1 ≤ S) (i : ℕ) :
    1 ≤ activeCount D i := by
  rw [activeCount_def, Finset.one_le_card]
  exact ⟨ancestorAt D i ⟨0, hS⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The number of active nodes at any level is at most `S`. -/
theorem activeCount_le {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) : activeCount D i ≤ S := by
  simpa [activeCount_def] using (activeNodes D i).card_le_univ

/-- Active node counts are non-increasing as the level index increases (`1 ≤ i ≤ j`). -/
theorem activeCount_antitone {S k : ℕ} (D : DescendancyDiagram S k) {i j : ℕ}
    (hij : i ≤ j) (hi : 1 ≤ i) : activeCount D j ≤ activeCount D i := by
  obtain ⟨g, hg⟩ := exists_map_ancestorAt_eq D hi hij
  have himg : activeNodes D j = (activeNodes D i).image g := by
    ext w
    simp only [activeNodes_def, Finset.mem_image, Finset.mem_univ, true_and, hg]
    exact ⟨fun ⟨u, h⟩ ↦ ⟨ancestorAt D i u, ⟨u, rfl⟩, h⟩, fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨u, h⟩⟩
  rw [activeCount_def, activeCount_def, himg]
  exact Finset.card_image_le

/-- The number of bottom-generation descendants $d(i, w)$ of node `w : Fin S` at level `i`. -/
def descendantCount {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) (w : Fin S) : ℕ :=
  (Finset.univ.filter (fun u : Fin S ↦ ancestorAt D i u = w)).card

theorem descendantCount_def {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) (w : Fin S) :
    descendantCount D i w = (Finset.univ.filter (fun u : Fin S ↦ ancestorAt D i u = w)).card :=
  rfl

/-- A node `w` at level `i` is active if and only if its descendant count is strictly positive. -/
theorem mem_activeNodes_iff_descendantCount_pos {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ)
    (w : Fin S) : w ∈ activeNodes D i ↔ 0 < descendantCount D i w := by
  rw [mem_activeNodes_iff, isActiveNode_def, descendantCount_def, Finset.card_pos,
    Finset.filter_nonempty_iff]
  simp

/-- At the bottom level `i = 1`, each node is the ancestor of itself alone. -/
@[simp]
theorem descendantCount_one {S k : ℕ} (D : DescendancyDiagram S k) (w : Fin S) :
    descendantCount D 1 w = 1 := by
  have hflt : Finset.univ.filter (fun u : Fin S ↦ ancestorAt D 1 u = w) = {w} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ u), ancestorAt_one]
  rw [descendantCount_def, hflt, Finset.card_singleton]

/-- At every level `i`, the descendant counts across all `S` nodes sum to `S`. -/
theorem sum_descendantCount_eq {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) :
    ∑ w : Fin S, descendantCount D i w = S := by
  simp only [descendantCount_def]
  simpa using (Finset.card_eq_sum_card_fiberwise (f := ancestorAt D i)
    (s := (Finset.univ : Finset (Fin S))) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The descendant count of node `w` at level `i + 1` equals the sum of the descendant counts of
its children at level `i`. -/
theorem descendantCount_succ_eq_sum {S k : ℕ} (D : DescendancyDiagram S k) {i : ℕ} (hi : 1 ≤ i)
    (hk : i + 1 ≤ k - 1) (w : Fin S) :
    descendantCount D (i + 1) w =
      ∑ v ∈ Finset.univ.filter (fun v : Fin S ↦ D.parent ⟨i - 1, by omega⟩ v = w),
        descendantCount D i v := by
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin S ↦ ancestorAt D (i + 1) u = w),
      ancestorAt D i u ∈
        Finset.univ.filter (fun v : Fin S ↦ D.parent ⟨i - 1, by omega⟩ v = w) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [← ancestorAt_succ D hi hk u]
  rw [descendantCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [descendantCount_def]; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ancestorAt_succ D hi hk] at hv ⊢
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, hv], h⟩⟩

/-- The maximum number of bottom-level descendants of any single node at level `i`. -/
def maxDescendantCount {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) : ℕ :=
  Finset.univ.sup (descendantCount D i)

theorem maxDescendantCount_def {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) :
    maxDescendantCount D i = Finset.univ.sup (descendantCount D i) := rfl

/-- At level `1`, the maximum descendant count is `1` whenever `1 ≤ S`. -/
@[simp]
theorem maxDescendantCount_one {S k : ℕ} (D : DescendancyDiagram S k) (hS : 1 ≤ S) :
    maxDescendantCount D 1 = 1 := by
  apply le_antisymm
  · rw [maxDescendantCount_def]; exact Finset.sup_le fun w _ ↦ by simp
  · rw [maxDescendantCount_def]
    simpa using Finset.le_sup (f := descendantCount D 1) (Finset.mem_univ (⟨0, hS⟩ : Fin S))

/-- The maximum descendant count at any level is at most `S`. -/
theorem maxDescendantCount_le {S k : ℕ} (D : DescendancyDiagram S k) (i : ℕ) :
    maxDescendantCount D i ≤ S := by
  rw [maxDescendantCount_def]
  exact Finset.sup_le fun w _ ↦ by
    simpa [descendantCount_def] using
      (Finset.univ.filter (fun u : Fin S ↦ ancestorAt D i u = w)).card_le_univ

/-- As ancestry paths merge upward, the maximum descendant count is non-decreasing in the level
index (`1 ≤ i ≤ j`). -/
theorem maxDescendantCount_monotone {S k : ℕ} (D : DescendancyDiagram S k) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : maxDescendantCount D i ≤ maxDescendantCount D j := by
  obtain ⟨g, hg⟩ := exists_map_ancestorAt_eq D hi hij
  rw [maxDescendantCount_def, maxDescendantCount_def]
  refine Finset.sup_le fun w _ ↦ le_trans ?_
    (Finset.le_sup (f := descendantCount D j) (Finset.mem_univ (g w)))
  rw [descendantCount_def, descendantCount_def]
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rw [hg, hu]

/-- The surviving ancestors at the top generation `k - 1` of descendancy diagram `D`. -/
def survivingAncestors {S k : ℕ} (D : DescendancyDiagram S k) : Finset (Fin S) :=
  activeNodes D (k - 1)

theorem survivingAncestors_def {S k : ℕ} (D : DescendancyDiagram S k) :
    survivingAncestors D = activeNodes D (k - 1) := rfl

/-- The number of surviving ancestors $A(D) = X_{k - 1}(D)$ at the top generation `k - 1`. -/
def survivingAncestorCount {S k : ℕ} (D : DescendancyDiagram S k) : ℕ := activeCount D (k - 1)

theorem survivingAncestorCount_def {S k : ℕ} (D : DescendancyDiagram S k) :
    survivingAncestorCount D = activeCount D (k - 1) := rfl

/-- Every diagram with `1 ≤ S` has at least one surviving ancestor. -/
theorem one_le_survivingAncestorCount {S k : ℕ} (D : DescendancyDiagram S k) (hS : 1 ≤ S) :
    1 ≤ survivingAncestorCount D := one_le_activeCount D hS (k - 1)

/-- Every diagram has at most `S` surviving ancestors. -/
theorem survivingAncestorCount_le {S k : ℕ} (D : DescendancyDiagram S k) :
    survivingAncestorCount D ≤ S := activeCount_le D (k - 1)

/-- For `k = 2` districts (one diagram level), all `S` nodes are surviving ancestors. -/
@[simp]
theorem survivingAncestorCount_two {S : ℕ} (D : DescendancyDiagram S 2) :
    survivingAncestorCount D = S := by simp [survivingAncestorCount_def]

/-- Combinatorial diagram counterpart of $G(D, j)$: the maximum number of bottom-level descendants
sharing a common ancestor at row `k - j` (where $j$ initial districts have been marked). -/
def diagramSharedPlans {S k : ℕ} (D : DescendancyDiagram S k) (j : ℕ) : ℕ :=
  maxDescendantCount D (k - j)

theorem diagramSharedPlans_def {S k : ℕ} (D : DescendancyDiagram S k) (j : ℕ) :
    diagramSharedPlans D j = maxDescendantCount D (k - j) := rfl

/-- Requiring more shared initial districts (`j₁ ≤ j₂`, with `j₂ < k`) cannot increase
`diagramSharedPlans`. -/
theorem diagramSharedPlans_antitone {S k : ℕ} (D : DescendancyDiagram S k) {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (hk : j₂ < k) : diagramSharedPlans D j₂ ≤ diagramSharedPlans D j₁ :=
  maxDescendantCount_monotone D (by omega) (by omega)

/-- The lowest level $F(D, \varphi) \in \{1, \dots, k - 1\}$ at which some node is an ancestor to
strictly more than a $\varphi$ fraction of the bottom generation (`d(i, w) > φ * S`), or `⊤` if no
such level exists. -/
noncomputable def megaAncestorLevel {S k : ℕ} (D : DescendancyDiagram S k) (φ : ℝ) : WithTop ℕ :=
  sInf ((↑) '' {i : ℕ | i ∈ Finset.Icc 1 (k - 1) ∧
    ∃ w : Fin S, φ * (S : ℝ) < (descendantCount D i w : ℝ)})

theorem megaAncestorLevel_def {S k : ℕ} (D : DescendancyDiagram S k) (φ : ℝ) :
    megaAncestorLevel D φ = sInf ((↑) '' {i : ℕ | i ∈ Finset.Icc 1 (k - 1) ∧
      ∃ w : Fin S, φ * (S : ℝ) < (descendantCount D i w : ℝ)}) := rfl

/-- Characterization of sublevel sets of $F(D, \varphi)$ via monotonicity of maximum descendant
counts: for any valid level `1 ≤ m ≤ k - 1`, `megaAncestorLevel D φ ≤ m` holds if and only if
`(maxDescendantCount D m : ℝ) > φ * S`. -/
theorem megaAncestorLevel_le_iff {S k : ℕ} (D : DescendancyDiagram S k) (φ : ℝ) {m : ℕ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ k - 1) :
    megaAncestorLevel D φ ≤ (m : WithTop ℕ) ↔ (maxDescendantCount D m : ℝ) > φ * (S : ℝ) := by
  let E : Set ℕ := {i : ℕ | i ∈ Finset.Icc 1 (k - 1) ∧
    ∃ w : Fin S, φ * (S : ℝ) < (descendantCount D i w : ℝ)}
  have hdef : megaAncestorLevel D φ = sInf ((↑) '' E) := rfl
  constructor
  · intro hle
    have hne : E.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hdef, hempty, Set.image_empty, sInf_empty, top_le_iff] at hle
      exact WithTop.coe_ne_top hle
    classical
    let i₀ := Nat.find hne
    have hi₀_mem : i₀ ∈ E := Nat.find_spec hne
    have hinf_eq : megaAncestorLevel D φ = (i₀ : WithTop ℕ) := by
      rw [hdef]; apply le_antisymm
      · exact csInf_le (OrderBot.bddBelow _) ⟨i₀, hi₀_mem, rfl⟩
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨i, hi, rfl⟩; exact WithTop.coe_le_coe.mpr (Nat.find_min' hne hi)
    rw [hinf_eq] at hle
    rcases hi₀_mem with ⟨hi₀_Icc, w, hw⟩
    have hw_le : descendantCount D i₀ w ≤ maxDescendantCount D m :=
      le_trans (Finset.le_sup (f := descendantCount D i₀) (Finset.mem_univ w))
        (maxDescendantCount_monotone D (Finset.mem_Icc.mp hi₀_Icc).1 (WithTop.coe_le_coe.mp hle))
    exact lt_of_lt_of_le hw (by exact_mod_cast hw_le)
  · intro hgt
    have hS : 1 ≤ S := by
      by_contra hS0; obtain rfl : S = 0 := by omega
      simp [maxDescendantCount_def] at hgt
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hS⟩, Finset.mem_univ _⟩
      (descendantCount D m)
    have hm_mem : m ∈ E := ⟨Finset.mem_Icc.mpr ⟨hm₁, hm₂⟩, w, by
      have hmax : maxDescendantCount D m = descendantCount D m w := by
        rw [maxDescendantCount_def, hw]
      have hgt' : φ * (S : ℝ) < (maxDescendantCount D m : ℝ) := hgt
      rwa [hmax] at hgt'⟩
    rw [hdef]
    exact csInf_le (OrderBot.bddBelow _) ⟨m, hm_mem, rfl⟩

/-- Vacuity regime of $F(D, \varphi)$: whenever `1 ≤ S`, `2 ≤ k`, and `φ * S < 1`, every node at
level `1` already exceeds the threshold `φ * S`, so `megaAncestorLevel D φ = 1`. -/
theorem megaAncestorLevel_eq_one_of_mul_lt_one {S k : ℕ} (D : DescendancyDiagram S k) {φ : ℝ}
    (hS : 1 ≤ S) (hk : 2 ≤ k) (hφ : φ * (S : ℝ) < 1) :
    megaAncestorLevel D φ = 1 := by
  apply le_antisymm
  · have hle : megaAncestorLevel D φ ≤ ((1 : ℕ) : WithTop ℕ) := by
      rw [megaAncestorLevel_le_iff D φ le_rfl (by omega), maxDescendantCount_one D hS]
      simpa using hφ
    simpa using hle
  · rw [megaAncestorLevel_def]
    refine le_sInf ?_
    rintro _ ⟨i, hi, rfl⟩
    exact WithTop.coe_le_coe.mpr (Finset.mem_Icc.mp hi.1).1

/-! ### 2. Prefix Splitting and the Uniform Probability Model on $\mathcal{D}(S, k)$ -/

/-- Restricts a $k$-district descendancy diagram to its bottom `m` parent transitions (`m ≤ k - 2`),
yielding an `(m + 2)`-district descendancy diagram. -/
def truncateDiagram {S k m : ℕ} (hm : m ≤ k - 2) (D : DescendancyDiagram S k) :
    DescendancyDiagram S (m + 2) where
  parent s := D.parent ⟨s.1, by omega⟩

/-- Decomposes `DescendancyDiagram S k` into its bottom `m`-step prefix
`DescendancyDiagram S (m + 2)` and its remaining `k - 2 - m` parent transitions. -/
def splitDiagramEquiv (S : ℕ) {k m : ℕ} (hm : m ≤ k - 2) :
    DescendancyDiagram S k ≃
      DescendancyDiagram S (m + 2) × (Fin (k - 2 - m) → Fin S → Fin S) where
  toFun D := (truncateDiagram hm D, fun s ↦ D.parent ⟨m + s.1, by omega⟩)
  invFun p := ⟨fun s ↦
    if hs : s.1 < m then p.1.parent ⟨s.1, by omega⟩ else p.2 ⟨s.1 - m, by omega⟩⟩
  left_inv D := by
    apply DescendancyDiagram.ext; funext s u; dsimp; split_ifs with hs
    · rfl
    · rw [show (⟨m + (s.1 - m), by omega⟩ : Fin (k - 2)) = s from Fin.ext (by dsimp; omega)]
  right_inv p := by
    rcases p with ⟨D₀, rest⟩
    refine Prod.ext (DescendancyDiagram.ext (funext fun s ↦ funext fun u ↦ ?_))
      (funext fun s ↦ funext fun u ↦ ?_)
    · have hs : s.1 < m := by have := s.isLt; omega
      dsimp [truncateDiagram]
      rw [dite_eq_left hs]
    · have hs : ¬ m + s.1 < m := by omega
      dsimp
      rw [dite_eq_right hs,
        show (⟨m + s.1 - m, by omega⟩ : Fin (k - 2 - m)) = s from Fin.ext (by dsimp; omega)]

/-- Prefix truncation preserves `ancestorAt` up to level `m + 1`. -/
theorem ancestorAt_truncateDiagram {S k m : ℕ} (hm : m ≤ k - 2)
    (D : DescendancyDiagram S k) {r : ℕ} (hr : r ≤ m + 1) (u : Fin S) :
    ancestorAt (truncateDiagram hm D) r u = ancestorAt D r u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => rfl
    | succ n =>
      rw [ancestorAt_add_two, ancestorAt_add_two]
      split_ifs with h₁ h₂ h₂
      · rw [ih (by omega)]; rfl
      · omega
      · omega
      · omega

/-- Prefix truncation preserves `activeNodes` up to level `m + 1`. -/
theorem activeNodes_truncateDiagram {S k m : ℕ} (hm : m ≤ k - 2)
    (D : DescendancyDiagram S k) {r : ℕ} (hr : r ≤ m + 1) :
    activeNodes (truncateDiagram hm D) r = activeNodes D r := by
  ext w; simp [activeNodes_def, ancestorAt_truncateDiagram hm D hr]

/-- Prefix truncation preserves `activeCount` up to level `m + 1`. -/
theorem activeCount_truncateDiagram {S k m : ℕ} (hm : m ≤ k - 2)
    (D : DescendancyDiagram S k) {r : ℕ} (hr : r ≤ m + 1) :
    activeCount (truncateDiagram hm D) r = activeCount D r := by
  simp [activeCount_def, activeNodes_truncateDiagram hm D hr]

/-- Peels off the top parent transition `Fin S → Fin S` from `DescendancyDiagram S (m + 3)`. -/
def stepDiagramEquiv (S m : ℕ) :
    DescendancyDiagram S (m + 3) ≃ DescendancyDiagram S (m + 2) × (Fin S → Fin S) where
  toFun D := (truncateDiagram (by omega : m ≤ (m + 3) - 2) D, D.parent ⟨m, by omega⟩)
  invFun p := ⟨fun s ↦ if hs : s.1 < m then p.1.parent ⟨s.1, by omega⟩ else p.2⟩
  left_inv D := by
    apply DescendancyDiagram.ext; funext s u; dsimp; split_ifs with hs
    · rfl
    · rw [show (⟨m, by omega⟩ : Fin ((m + 3) - 2)) = s from
        Fin.ext (by have := s.isLt; dsimp; omega)]
  right_inv p := by
    rcases p with ⟨D₀, f⟩
    refine Prod.ext (DescendancyDiagram.ext (funext fun s ↦ funext fun u ↦ ?_))
      (funext fun u ↦ ?_)
    · have hs : s.1 < m := by have := s.isLt; omega
      dsimp [truncateDiagram]
      rw [ite_eq_left hs]
    · have hm : ¬ m < m := Nat.lt_irrefl m
      dsimp
      rw [dite_eq_right hm]

@[simp]
theorem splitDiagramEquiv_fst {S k m : ℕ} (hm : m ≤ k - 2) (D : DescendancyDiagram S k) :
    (splitDiagramEquiv S hm D).1 = truncateDiagram hm D := rfl

@[simp]
theorem splitDiagramEquiv_snd {S k m : ℕ} (hm : m ≤ k - 2) (D : DescendancyDiagram S k) :
    (splitDiagramEquiv S hm D).2 = fun s ↦ D.parent ⟨m + s.1, by omega⟩ := rfl

@[simp]
theorem stepDiagramEquiv_fst {S m : ℕ} (D : DescendancyDiagram S (m + 3)) :
    (stepDiagramEquiv S m D).1 = truncateDiagram (by omega : m ≤ (m + 3) - 2) D := rfl

@[simp]
theorem stepDiagramEquiv_snd {S m : ℕ} (D : DescendancyDiagram S (m + 3)) :
    (stepDiagramEquiv S m D).2 = D.parent ⟨m, by omega⟩ := rfl

/-- Integrates a function depending only on the `m`-step prefix over `DescendancyDiagram S k`. -/
theorem sum_splitDiagram_real (S : ℕ) {k m : ℕ} (hm : m ≤ k - 2)
    (g : DescendancyDiagram S (m + 2) → ℝ) :
    ∑ D : DescendancyDiagram S k, g (truncateDiagram hm D) =
      (∑ D₀ : DescendancyDiagram S (m + 2), g D₀) *
        (Fintype.card (Fin (k - 2 - m) → Fin S → Fin S) : ℝ) := by
  have heq : ∑ D : DescendancyDiagram S k, g (truncateDiagram hm D) =
      ∑ p : DescendancyDiagram S (m + 2) × (Fin (k - 2 - m) → Fin S → Fin S), g p.1 :=
    Equiv.sum_comp (splitDiagramEquiv S hm) (fun p ↦ g p.1)
  rw [heq, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, mul_comm]

/-- Counts diagrams in `DescendancyDiagram S k` whose `m`-step prefix satisfies `P`. -/
theorem card_filter_splitDiagram (S : ℕ) {k m : ℕ} (hm : m ≤ k - 2)
    (P : DescendancyDiagram S (m + 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun D : DescendancyDiagram S k ↦ P (truncateDiagram hm D))).card =
      (Finset.univ.filter P).card * Fintype.card (Fin (k - 2 - m) → Fin S → Fin S) := by
  simp only [Finset.card_filter]
  have heq : (∑ D : DescendancyDiagram S k, if P (truncateDiagram hm D) then 1 else 0) =
      ∑ p : DescendancyDiagram S (m + 2) × (Fin (k - 2 - m) → Fin S → Fin S),
        if P p.1 then 1 else 0 :=
    Equiv.sum_comp (splitDiagramEquiv S hm) (fun p ↦ if P p.1 then 1 else 0)
  rw [heq, Fintype.sum_prod_type]
  have hinner : ∀ x : DescendancyDiagram S (m + 2),
      (∑ _ : Fin (k - 2 - m) → Fin S → Fin S, if P x then 1 else 0) =
        (if P x then 1 else 0) * Fintype.card (Fin (k - 2 - m) → Fin S → Fin S) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  simp_rw [hinner]
  rw [← Finset.sum_mul]

/-- Fubini sum decomposition over `DescendancyDiagram S (m + 3)` into prefix and top step. -/
theorem sum_stepDiagram_real (S m : ℕ)
    (g : DescendancyDiagram S (m + 2) → (Fin S → Fin S) → ℝ) :
    ∑ D : DescendancyDiagram S (m + 3),
        g (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (D.parent ⟨m, by omega⟩) =
      ∑ D₀ : DescendancyDiagram S (m + 2), ∑ f : Fin S → Fin S, g D₀ f := by
  have heq :
      ∑ D : DescendancyDiagram S (m + 3),
          g (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (D.parent ⟨m, by omega⟩) =
        ∑ p : DescendancyDiagram S (m + 2) × (Fin S → Fin S), g p.1 p.2 :=
    Equiv.sum_comp (stepDiagramEquiv S m) (fun p ↦ g p.1 p.2)
  rw [heq, Fintype.sum_prod_type]

/-- Fiberwise cardinality count over `DescendancyDiagram S (m + 3)` split by prefix and top step. -/
theorem card_filter_stepDiagram (S m : ℕ)
    (Q : DescendancyDiagram S (m + 2) → (Fin S → Fin S) → Prop)
    [∀ D₀ f, Decidable (Q D₀ f)] :
    (Finset.univ.filter (fun D : DescendancyDiagram S (m + 3) ↦
        Q (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (D.parent ⟨m, by omega⟩))).card =
      ∑ D₀ : DescendancyDiagram S (m + 2),
        (Finset.univ.filter (fun f : Fin S → Fin S ↦ Q D₀ f)).card := by
  simp only [Finset.card_filter]
  have heq :
      (∑ D : DescendancyDiagram S (m + 3),
          if Q (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (D.parent ⟨m, by omega⟩)
          then 1 else 0) =
        ∑ p : DescendancyDiagram S (m + 2) × (Fin S → Fin S), if Q p.1 p.2 then 1 else 0 :=
    Equiv.sum_comp (stepDiagramEquiv S m) (fun p ↦ if Q p.1 p.2 then 1 else 0)
  rw [heq, Fintype.sum_prod_type]

/-- Top-level ancestor identity in `DescendancyDiagram S (m + 3)` via `truncateDiagram`. -/
theorem ancestorAt_step_top {S m : ℕ} (D : DescendancyDiagram S (m + 3)) (u : Fin S) :
    ancestorAt D (m + 2) u = D.parent ⟨m, by omega⟩
      (ancestorAt (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (m + 1) u) := by
  rw [ancestorAt_add_two]
  split_ifs with h
  · rw [ancestorAt_truncateDiagram (by omega : m ≤ (m + 3) - 2) D le_rfl u]
  · omega

/-- Top-level active node set in `DescendancyDiagram S (m + 3)` as the image of level `m + 1`
active nodes of the truncated diagram. -/
theorem activeNodes_step_top {S m : ℕ} (D : DescendancyDiagram S (m + 3)) :
    activeNodes D (m + 2) =
      (activeNodes (truncateDiagram (by omega : m ≤ (m + 3) - 2) D) (m + 1)).image
        (D.parent ⟨m, by omega⟩) := by
  rw [activeNodes_succ D (by omega : 1 ≤ m + 1) (by omega : m + 1 + 1 ≤ (m + 3) - 1),
    activeNodes_truncateDiagram (by omega : m ≤ (m + 3) - 2) D le_rfl]
  rfl

/-- Uniform event probability on `DescendancyDiagram S k`, expressed directly as the fraction of
diagrams satisfying `P`. -/
noncomputable def uniformDiagramProb (S k : ℕ) (P : DescendancyDiagram S k → Prop)
    [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card (DescendancyDiagram S k) : ℝ)

theorem uniformDiagramProb_def (S k : ℕ) (P : DescendancyDiagram S k → Prop) [DecidablePred P] :
    uniformDiagramProb S k P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (DescendancyDiagram S k) : ℝ) := rfl

/-- Equivalent predicates have equal `uniformDiagramProb`. -/
theorem uniformDiagramProb_congr {S k : ℕ} {P Q : DescendancyDiagram S k → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ D, P D ↔ Q D) :
    uniformDiagramProb S k P = uniformDiagramProb S k Q := by
  rw [uniformDiagramProb_def, uniformDiagramProb_def]
  have hflt : Finset.univ.filter P = Finset.univ.filter Q := by
    ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h D
  rw [hflt]

/-- The uniform probability measure on `DescendancyDiagram S k` via `ProbabilityTheory.uniformOn`.
-/
noncomputable def uniformDiagramMeasure (S k : ℕ) : Measure (DescendancyDiagram S k) :=
  ProbabilityTheory.uniformOn Set.univ

/-- `uniformDiagramMeasure S k` is always a probability measure. -/
instance instIsProbabilityMeasureUniformDiagramMeasure (S k : ℕ) :
    IsProbabilityMeasure (uniformDiagramMeasure S k) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- The uniform probability mass function (`PMF`) on `DescendancyDiagram S k`. -/
noncomputable def uniformDiagramPMF (S k : ℕ) : PMF (DescendancyDiagram S k) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (DescendancyDiagram S k) : ℝ≥0)⁻¹)) (by
    have hpos : (Fintype.card (DescendancyDiagram S k) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (card_descendancyDiagram_pos S k).ne'
    have hsum : (∑ _ : DescendancyDiagram S k,
        (Fintype.card (DescendancyDiagram S k) : ℝ≥0)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos]
    exact_mod_cast hsum)

/-- Compatibility between `uniformDiagramMeasure` and `uniformDiagramProb`. -/
theorem uniformDiagramMeasure_toReal_eq_prob (S k : ℕ) (P : DescendancyDiagram S k → Prop)
    [DecidablePred P] :
    (uniformDiagramMeasure S k {D | P D}).toReal = uniformDiagramProb S k P := by
  have heq : ({D : DescendancyDiagram S k | P D} : Set (DescendancyDiagram S k)) =
      ↑(Finset.univ.filter P) := by ext D; simp
  rw [uniformDiagramMeasure, ProbabilityTheory.uniformOn_univ, heq, Measure.count_apply_finset,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, uniformDiagramProb_def]

/-- Compatibility between `uniformDiagramPMF` and `uniformDiagramMeasure`. -/
theorem uniformDiagramPMF_toMeasure_eq (S k : ℕ) :
    (uniformDiagramPMF S k).toMeasure = uniformDiagramMeasure S k := by
  ext s _; classical
  let A := Finset.univ.filter (fun D : DescendancyDiagram S k ↦ D ∈ s)
  have hs : s = (A : Set (DescendancyDiagram S k)) := by ext D; simp [A]
  rw [hs, PMF.toMeasure_apply_finset, uniformDiagramMeasure, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finset, uniformDiagramPMF]
  simp only [PMF.ofFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_natCast,
    div_eq_mul_inv]

/-- Marginal invariance of `uniformDiagramProb` for prefix events. -/
theorem uniformDiagramProb_truncate {S k m : ℕ} (hm : m ≤ k - 2)
    (P : DescendancyDiagram S (m + 2) → Prop) [DecidablePred P] :
    uniformDiagramProb S k (fun D ↦ P (truncateDiagram hm D)) =
      uniformDiagramProb S (m + 2) P := by
  let Rest := Fin (k - 2 - m) → Fin S → Fin S
  have hRest_inh : Inhabited Rest := ⟨fun _ ↦ id⟩
  have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard_tot : Fintype.card (DescendancyDiagram S k) =
      Fintype.card (DescendancyDiagram S (m + 2)) * Fintype.card Rest := by
    rw [Fintype.card_congr (splitDiagramEquiv S hm), Fintype.card_prod]
  rw [uniformDiagramProb_def, uniformDiagramProb_def, card_filter_splitDiagram S hm P, hcard_tot,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hRest_pos.ne']

/-- Expected number of active nodes $\mathbb{E}[X_i]$ at level `i` under the uniform distribution
on $\mathcal{D}(S, k)$. -/
noncomputable def expectedActiveCount (S k i : ℕ) : ℝ :=
  (∑ D : DescendancyDiagram S k, (activeCount D i : ℝ)) /
    (Fintype.card (DescendancyDiagram S k) : ℝ)

theorem expectedActiveCount_def (S k i : ℕ) :
    expectedActiveCount S k i =
      (∑ D : DescendancyDiagram S k, (activeCount D i : ℝ)) /
        (Fintype.card (DescendancyDiagram S k) : ℝ) := rfl

/-- Expected number of surviving top-level ancestors $A(S, k) = \mathbb{E}[A(D)]$ under the
uniform distribution on $\mathcal{D}(S, k)$. -/
noncomputable def expectedSurvivingAncestors (S k : ℕ) : ℝ :=
  expectedActiveCount S k (k - 1)

theorem expectedSurvivingAncestors_def (S k : ℕ) :
    expectedSurvivingAncestors S k = expectedActiveCount S k (k - 1) := rfl

/-- At level `1`, the expected active count equals `S`. -/
@[simp]
theorem expectedActiveCount_one (S k : ℕ) : expectedActiveCount S k 1 = (S : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S k) : ℝ) := by
    exact_mod_cast card_descendancyDiagram_pos S k
  rw [expectedActiveCount_def]
  simp only [activeCount_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos.ne']

/-- For `k = 2` districts, the expected number of surviving ancestors equals `S`. -/
@[simp]
theorem expectedSurvivingAncestors_two (S : ℕ) : expectedSurvivingAncestors S 2 = (S : ℝ) := by
  simp [expectedSurvivingAncestors_def]

/-- Whenever `1 ≤ S`, the expected number of surviving ancestors is at least `1`. -/
theorem one_le_expectedSurvivingAncestors {S : ℕ} (hS : 1 ≤ S) (k : ℕ) :
    1 ≤ expectedSurvivingAncestors S k := by
  have hpos : (0 : ℝ) < (Fintype.card (DescendancyDiagram S k) : ℝ) := by
    exact_mod_cast card_descendancyDiagram_pos S k
  rw [expectedSurvivingAncestors_def, expectedActiveCount_def, le_div_iff₀ hpos, one_mul]
  calc (Fintype.card (DescendancyDiagram S k) : ℝ)
      = ∑ _ : DescendancyDiagram S k, (1 : ℝ) := by simp
    _ ≤ ∑ D : DescendancyDiagram S k, (activeCount D (k - 1) : ℝ) :=
      Finset.sum_le_sum fun D _ ↦ by exact_mod_cast one_le_activeCount D hS (k - 1)

private lemma expectedActiveCount_eq_truncate {S k : ℕ} {i : ℕ} (hi : 1 ≤ i) (hk : i ≤ k - 1) :
    expectedActiveCount S k i = expectedActiveCount S (i + 1) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hm : m ≤ k - 2 := by omega
  let Rest := Fin (k - 2 - m) → Fin S → Fin S
  have hRest_inh : Inhabited Rest := ⟨fun _ ↦ id⟩
  have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (DescendancyDiagram S k) =
      Fintype.card (DescendancyDiagram S (m + 2)) * Fintype.card Rest := by
    rw [Fintype.card_congr (splitDiagramEquiv S hm), Fintype.card_prod]
  have hsum : ∑ D : DescendancyDiagram S k, (activeCount D (m + 1) : ℝ) =
      (∑ D₀ : DescendancyDiagram S (m + 2), (activeCount D₀ (m + 1) : ℝ)) *
        (Fintype.card Rest : ℝ) := by
    simp_rw [show ∀ D : DescendancyDiagram S k, (activeCount D (m + 1) : ℝ) =
      (activeCount (truncateDiagram hm D) (m + 1) : ℝ) from
        fun D ↦ by rw [activeCount_truncateDiagram hm D le_rfl]]
    exact sum_splitDiagram_real S hm (fun D₀ ↦ (activeCount D₀ (m + 1) : ℝ))
  rw [expectedActiveCount_def, expectedActiveCount_def, hsum, hcard, Nat.cast_mul,
    mul_div_mul_right _ _ hRest_pos.ne']

/-- Independence of $\mathbb{E}[X_i]$ from the total district count $k$ whenever level $i$ lies
within both diagrams (`1 ≤ i ≤ k₁ - 1` and `i ≤ k₂ - 1`), as parent choices above level $i$ cancel
out. -/
theorem expectedActiveCount_eq_of_le {S k₁ k₂ i : ℕ} (hi : 1 ≤ i) (hk₁ : i ≤ k₁ - 1)
    (hk₂ : i ≤ k₂ - 1) : expectedActiveCount S k₁ i = expectedActiveCount S k₂ i := by
  rw [expectedActiveCount_eq_truncate hi hk₁, expectedActiveCount_eq_truncate hi hk₂]

end Papers.arxiv_2409_19017
