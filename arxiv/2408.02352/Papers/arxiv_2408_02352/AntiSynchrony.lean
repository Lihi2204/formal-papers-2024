module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched Partitions, Anti-Synchrony Subspaces, and Odd-Difference-Coupled Vector Fields

Graph-theoretic foundations for anti-synchrony patterns in odd-difference-coupled networks on
finite simple graphs, from Section 3.1 (`sections/general_theory.tex`) of Bonetto,
Jardón-Kojakhmetov, and Kuehn, *Networks of Pendula with Diffusive Interactions*
(`arXiv:2408.02352v1`).

## Main declarations

- **Matched partitions and part degrees**:
  - `Papers.arxiv_2408_02352.MatchedPartition`, `Papers.arxiv_2408_02352.MatchedPartition.trivial`,
    `MatchedPartition.ofNeg`, `MatchedPartition.part`,
    `Papers.arxiv_2408_02352.MatchedPartition.classFinset`,
    `Papers.arxiv_2408_02352.MatchedPartition.odd_card_classFinset`,
    `Papers.arxiv_2408_02352.partDegree`.
- **Anti-synchrony linear subspaces**:
  - `Papers.arxiv_2408_02352.antiSynchronySubspace`,
    `Papers.arxiv_2408_02352.mem_antiSynchronySubspace_iff`,
    `Papers.arxiv_2408_02352.mem_antiSynchronySubspace_eq_of_cls_eq`,
    `Papers.arxiv_2408_02352.mem_antiSynchronySubspace_zero_of_cls_zero`,
    `Papers.arxiv_2408_02352.sum_eq_zero_of_mem_antiSynchronySubspace_of_card_eq`.
- **Odd-balanced partitions and connected equal-cardinality theorem**:
  - `Papers.arxiv_2408_02352.IsOddBalanced`,
    `Papers.arxiv_2408_02352.IsOddBalanced.card_part_eq_card_part_neg_of_connected`,
    `Papers.arxiv_2408_02352.IsOddBalanced.sum_eq_zero_of_connected`,
    `Papers.arxiv_2408_02352.disconnected_oddBalanced_unequal_card_counterexample`.
- **Odd-difference-coupled vector fields**:
  - `Papers.arxiv_2408_02352.oddDiffVectorField`,
    `Papers.arxiv_2408_02352.IsOddBalanced.mapsTo_oddDiffVectorField`,
    `Papers.arxiv_2408_02352.IsOddBalanced.lapMatrix_mapsTo`,
    `Papers.arxiv_2408_02352.isOddBalanced_of_mapsTo_oddMonomial`,
    `Papers.arxiv_2408_02352.isOddBalanced_iff_mapsTo_oddDiffVectorField`.
- **Benchmark examples**:
  - `Papers.arxiv_2408_02352.isOddBalanced_pathGraph_two`,
    `Papers.arxiv_2408_02352.isOddBalanced_pathGraph_three`,
    `Papers.arxiv_2408_02352.isOddBalanced_completeGraph_three`,
    `Papers.arxiv_2408_02352.isOddBalanced_cycleGraph_four`.

## Source correspondence

Corresponds to `sections/general_theory.tex`:
- Definitions 1–4 (`sections/general_theory.tex`, lines 15–43): `MatchedPartition`,
  `antiSynchronySubspace`, `partDegree`, `IsOddBalanced`.
- `thm:odd` (`sections/general_theory.tex`, lines 75–77) and `eq:odd_difference_vf` (line 319):
  `oddDiffVectorField`, `IsOddBalanced.mapsTo_oddDiffVectorField`,
  `isOddBalanced_of_mapsTo_oddMonomial`, `isOddBalanced_iff_mapsTo_oddDiffVectorField`.
- `fig:patterns` (`sections/general_theory.tex`, lines 83–90): `isOddBalanced_pathGraph_two`,
  `isOddBalanced_pathGraph_three`, `isOddBalanced_completeGraph_three`,
  `isOddBalanced_cycleGraph_four`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2408_02352

/-! ### Matched partitions and part degrees -/

/-- A matched partition of a vertex type `V`, represented by integer class labels `cls : V → ℤ`
whose range is closed under negation. Class `0` is the unique fixed point of the matching
involution `c ↦ -c` (and may have empty preimage), while every nonzero class `c` in the range
is paired with its nonempty opposite class `-c`. -/
@[ext]
structure MatchedPartition (V : Type*) where
  /-- Integer equivalence-class label of each vertex (`0` for the self-matched class). -/
  cls : V → ℤ
  /-- Nonzero classes occur in matched opposite pairs `{c, -c}`. -/
  symm_range : ∀ c, c ∈ Set.range cls → -c ∈ Set.range cls

namespace MatchedPartition

variable {V : Type*}

/-- The trivial matched partition assigning every vertex to the self-matched class `0`. -/
def trivial (V : Type*) : MatchedPartition V where
  cls := fun _ ↦ 0
  symm_range := by rintro c ⟨i, rfl⟩; exact ⟨i, by simp⟩

@[simp]
theorem trivial_cls (i : V) : (trivial V).cls i = 0 := rfl

/-- Construct a matched partition from a class-label map whose values admit negated partners. -/
def ofNeg (cls : V → ℤ) (h : ∀ i, ∃ j, cls j = -cls i) : MatchedPartition V where
  cls := cls
  symm_range := by rintro c ⟨i, rfl⟩; exact h i

@[simp]
theorem ofNeg_cls (cls : V → ℤ) (h : ∀ i, ∃ j, cls j = -cls i) (i : V) :
    (ofNeg cls h).cls i = cls i := rfl

/-- Negation symmetry of the range of class labels in `P`. -/
theorem neg_mem_range_iff (P : MatchedPartition V) (c : ℤ) :
    -c ∈ Set.range P.cls ↔ c ∈ Set.range P.cls :=
  ⟨fun h ↦ by simpa using P.symm_range (-c) h, P.symm_range c⟩

section Finite

variable [Fintype V]

/-- The finset of vertices belonging to equivalence class `c` in `P`. -/
def part (P : MatchedPartition V) (c : ℤ) : Finset V :=
  Finset.univ.filter (fun i ↦ P.cls i = c)

/-- Definitional unfolding of `MatchedPartition.part`. -/
theorem part_def (P : MatchedPartition V) (c : ℤ) :
    P.part c = Finset.univ.filter (fun i ↦ P.cls i = c) := rfl

@[simp]
theorem mem_part_iff (P : MatchedPartition V) (c : ℤ) (i : V) :
    i ∈ P.part c ↔ P.cls i = c := by simp [part]

/-- Distinct class labels yield disjoint vertex parts. -/
theorem part_disjoint (P : MatchedPartition V) {c₁ c₂ : ℤ} (h : c₁ ≠ c₂) :
    Disjoint (P.part c₁) (P.part c₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact h (((mem_part_iff P c₁ i).mp hi₁).symm.trans ((mem_part_iff P c₂ i).mp hi₂))

/-- Nonemptiness of `P.part c` holds if and only if `c` lies in `Set.range P.cls`. -/
theorem part_nonempty_iff (P : MatchedPartition V) (c : ℤ) :
    (P.part c).Nonempty ↔ c ∈ Set.range P.cls := by simp [Finset.Nonempty, Set.mem_range]

/-- Nonemptiness of the opposite part `P.part (-c)` agrees with that of `P.part c`. -/
theorem part_neg_nonempty_iff (P : MatchedPartition V) (c : ℤ) :
    (P.part (-c)).Nonempty ↔ (P.part c).Nonempty := by
  rw [part_nonempty_iff, part_nonempty_iff, neg_mem_range_iff]

/-- Parts corresponding to labels outside `Set.range P.cls` are empty. -/
theorem part_eq_empty_of_not_mem_range (P : MatchedPartition V) {c : ℤ}
    (hc : c ∉ Set.range P.cls) : P.part c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  exact hc ⟨i, (mem_part_iff P c i).mp hi⟩

/-- The parts indexed by `Finset.univ.image P.cls` cover all vertices. -/
theorem part_biUnion_image [DecidableEq V] (P : MatchedPartition V) :
    (Finset.univ.image P.cls).biUnion P.part = Finset.univ := by
  ext i; simp

/-- The finite set of class labels appearing in `P`, always including the self-matched label `0`. -/
def classFinset (P : MatchedPartition V) : Finset ℤ :=
  insert 0 (Finset.univ.image P.cls)

/-- Definitional unfolding of `MatchedPartition.classFinset`. -/
theorem classFinset_def (P : MatchedPartition V) :
    P.classFinset = insert 0 (Finset.univ.image P.cls) := rfl

@[simp]
theorem zero_mem_classFinset (P : MatchedPartition V) : (0 : ℤ) ∈ P.classFinset :=
  Finset.mem_insert_self 0 _

/-- Negation invariance of membership in `P.classFinset`. -/
theorem neg_mem_classFinset_iff (P : MatchedPartition V) (c : ℤ) :
    -c ∈ P.classFinset ↔ c ∈ P.classFinset := by
  simp only [classFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    neg_eq_zero]
  exact or_congr_right (P.neg_mem_range_iff c)

/-- Every matched partition on a finite vertex set has an odd number of classes (counting the
possibly empty self-matched class `0` together with paired nonzero classes `{c, -c}`). -/
theorem odd_card_classFinset (P : MatchedPartition V) : Odd P.classFinset.card := by
  set T := P.classFinset.erase 0
  rw [← Finset.card_erase_add_one (zero_mem_classFinset P)]
  set Tpos := T.filter (fun c ↦ 0 < c)
  set Tneg := T.filter (fun c ↦ c < 0)
  have hdisj : Disjoint Tpos Tneg := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Tpos, Tneg, Finset.mem_filter] at h1 h2; lia
  have hunion : Tpos ∪ Tneg = T := by
    ext c
    simp only [Tpos, Tneg, T, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨hne, hmem⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨hne, hmem⟩, hlt⟩
      · exact Or.inl ⟨⟨hne, hmem⟩, hgt⟩
  have hcard_eq : Tpos.card = Tneg.card := by
    refine Finset.card_bij (fun c _ ↦ -c) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
    · intro c hc
      simp only [Tpos, Tneg, T, Finset.mem_filter, Finset.mem_erase] at hc ⊢
      exact ⟨⟨neg_ne_zero.mpr hc.1.1, (P.neg_mem_classFinset_iff c).mpr hc.1.2⟩,
        neg_lt_zero.mpr hc.2⟩
    · intro c hc
      refine ⟨-c, ?_, neg_neg c⟩
      simp only [Tpos, Tneg, T, Finset.mem_filter, Finset.mem_erase] at hc ⊢
      exact ⟨⟨neg_ne_zero.mpr hc.1.1, (P.neg_mem_classFinset_iff c).mpr hc.1.2⟩,
        neg_pos.mpr hc.2⟩
  refine ⟨Tpos.card, ?_⟩
  change T.card + 1 = 2 * Tpos.card + 1
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]; ring

end Finite

end MatchedPartition

section PartDegree

variable {V : Type*} (Γ : SimpleGraph V) [Fintype V] [DecidableRel Γ.Adj]

/-- The degree `d_c(i)` of vertex `i` into class `c` of a matched partition `P`: the number of
neighbors of `i` in `Γ` with class label `c`. -/
def partDegree (P : MatchedPartition V) (c : ℤ) (i : V) : ℕ :=
  (Finset.univ.filter (fun j ↦ Γ.Adj i j ∧ P.cls j = c)).card

/-- Definitional unfolding of `Papers.arxiv_2408_02352.partDegree`. -/
theorem partDegree_def (P : MatchedPartition V) (c : ℤ) (i : V) :
    partDegree Γ P c i = (Finset.univ.filter (fun j ↦ Γ.Adj i j ∧ P.cls j = c)).card := rfl

/-- Expression of `partDegree Γ P c i` as the cardinality of `Γ.neighborFinset i ∩ P.part c`. -/
theorem partDegree_eq_card_inter [DecidableEq V] (P : MatchedPartition V) (c : ℤ) (i : V) :
    partDegree Γ P c i = (Γ.neighborFinset i ∩ P.part c).card := by
  rw [partDegree_def]; congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]

/-- Sum-over-vertices indicator formula for `partDegree Γ P c i`. -/
theorem partDegree_eq_sum_adj (P : MatchedPartition V) (c : ℤ) (i : V) :
    partDegree Γ P c i = ∑ j : V, if Γ.Adj i j ∧ P.cls j = c then 1 else 0 := by
  rw [partDegree_def, Finset.card_filter]

/-- Sum-over-part indicator formula for `partDegree Γ P c i`. -/
theorem partDegree_eq_sum_part (P : MatchedPartition V) (c : ℤ) (i : V) :
    partDegree Γ P c i = ∑ j ∈ P.part c, if Γ.Adj i j then 1 else 0 := by
  rw [partDegree_eq_sum_adj, MatchedPartition.part_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : Γ.Adj i j <;> by_cases h2 : P.cls j = c <;> simp [h1, h2]

/-- Part degrees vanish for class labels outside `Set.range P.cls`. -/
theorem partDegree_eq_zero_of_not_mem_range (P : MatchedPartition V) {c : ℤ}
    (hc : c ∉ Set.range P.cls) (i : V) : partDegree Γ P c i = 0 := by
  rw [partDegree_eq_sum_part, P.part_eq_empty_of_not_mem_range hc, Finset.sum_empty]

/-- An edge `Γ.Adj i j` witnesses positivity of `partDegree Γ P (P.cls j) i`. -/
theorem partDegree_pos_of_adj (P : MatchedPartition V) {i j : V} (hadj : Γ.Adj i j) :
    0 < partDegree Γ P (P.cls j) i := by
  rw [partDegree_def, Finset.card_pos]
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj, rfl⟩⟩

/-- Summing `partDegree Γ P c i` over all occupied classes `c` recovers `Γ.degree i`. -/
theorem sum_partDegree_eq_degree (P : MatchedPartition V) (i : V) :
    ∑ c ∈ Finset.univ.image P.cls, partDegree Γ P c i = Γ.degree i := by
  classical
  have hsum :
      ∑ c ∈ Finset.univ.image P.cls, partDegree Γ P c i =
        ∑ j : V, if Γ.Adj i j then 1 else 0 := by
    simp_rw [partDegree_eq_sum_part]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ P.part_disjoint hne), P.part_biUnion_image]
  rw [hsum, ← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]

/-- Double counting edges between classes `a` and `b` in an undirected graph. -/
theorem sum_partDegree_comm (P : MatchedPartition V) (a b : ℤ) :
    ∑ i ∈ P.part a, partDegree Γ P b i = ∑ j ∈ P.part b, partDegree Γ P a j := by
  simp_rw [partDegree_eq_sum_part]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Γ.adj_comm]

end PartDegree

/-! ### Anti-synchrony linear subspace -/

section AntiSynchronySubspace

variable {V : Type*} (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- The anti-synchrony linear subspace associated to a matched partition `P`: states `x : V → E`
satisfying `x i = -x j` whenever `P.cls i = -P.cls j`. -/
def antiSynchronySubspace (P : MatchedPartition V) : Submodule ℝ (V → E) where
  carrier := {x | ∀ i j, P.cls i = -P.cls j → x i = -x j}
  add_mem' := by
    intro x y hx hy i j hij
    change x i + y i = -(x j + y j)
    rw [hx i j hij, hy i j hij, neg_add_rev, add_comm]
  zero_mem' := by intro i j _; simp
  smul_mem' := by intro r x hx i j hij; simp [hx i j hij, smul_neg]

variable {E}

@[simp]
theorem mem_antiSynchronySubspace_iff {P : MatchedPartition V} {x : V → E} :
    x ∈ antiSynchronySubspace E P ↔ ∀ i j, P.cls i = -P.cls j → x i = -x j := Iff.rfl

/-- Vertices in the same class of `P` carry equal states in `antiSynchronySubspace E P`. -/
theorem mem_antiSynchronySubspace_eq_of_cls_eq {P : MatchedPartition V} {x : V → E}
    (hx : x ∈ antiSynchronySubspace E P) {i j : V} (hij : P.cls i = P.cls j) :
    x i = x j := by
  obtain ⟨k, hk⟩ := P.symm_range (P.cls i) ⟨i, rfl⟩
  have hik : P.cls i = -P.cls k := by rw [hk, neg_neg]
  rw [hx i k hik, hx j k (hij.symm.trans hik)]

/-- Vertices in the self-matched class `0` carry the zero state in `antiSynchronySubspace E P`. -/
theorem mem_antiSynchronySubspace_zero_of_cls_zero {P : MatchedPartition V} {x : V → E}
    (hx : x ∈ antiSynchronySubspace E P) {i : V} (hi : P.cls i = 0) :
    x i = 0 := by
  have hneg : x i = -x i := hx i i (by simp [hi])
  have h2 : (2 : ℝ) • x i = 0 := by
    rw [two_smul]
    calc x i + x i = -x i + x i := by nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel (x i)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Every element of `antiSynchronySubspace E P` factors through `P.cls` via an odd map `ℤ → E`. -/
theorem exists_odd_rep_of_mem_antiSynchronySubspace {P : MatchedPartition V} {x : V → E}
    (hx : x ∈ antiSynchronySubspace E P) :
    ∃ val : ℤ → E, (∀ c, val (-c) = -val c) ∧ (∀ i, x i = val (P.cls i)) := by
  classical
  refine ⟨fun c ↦ if h : ∃ i, P.cls i = c then x h.choose else 0, ?_, ?_⟩
  · intro c
    dsimp only
    by_cases hc : ∃ i, P.cls i = c
    · have hnc : ∃ j, P.cls j = -c := P.symm_range c hc
      simp only [hnc, hc, ↓reduceDIte]
      exact hx hnc.choose hc.choose (by rw [hnc.choose_spec, hc.choose_spec])
    · have hnc : ¬ ∃ j, P.cls j = -c := fun h ↦ hc ((P.neg_mem_range_iff c).mp h)
      simp only [hnc, hc, ↓reduceDIte, neg_zero]
  · intro i
    dsimp only
    have hi : ∃ k, P.cls k = P.cls i := ⟨i, rfl⟩
    simp only [hi, ↓reduceDIte]
    exact mem_antiSynchronySubspace_eq_of_cls_eq hx hi.choose_spec.symm

/-- Composing any odd function `val : ℤ → E` with `P.cls` yields an element of
`antiSynchronySubspace E P`. -/
theorem comp_cls_mem_antiSynchronySubspace {P : MatchedPartition V} {val : ℤ → E}
    (hval : ∀ c, val (-c) = -val c) :
    (fun i ↦ val (P.cls i)) ∈ antiSynchronySubspace E P := by
  intro i j hij
  dsimp only
  rw [hij, hval]

/-- If every class of `P` has the same cardinality as its opposite class, then every state in
`antiSynchronySubspace E P` has zero sum over all vertices. -/
theorem sum_eq_zero_of_mem_antiSynchronySubspace_of_card_eq [Fintype V]
    {P : MatchedPartition V} {x : V → E} (hx : x ∈ antiSynchronySubspace E P)
    (hcard : ∀ c : ℤ, (P.part c).card = (P.part (-c)).card) :
    ∑ i : V, x i = 0 := by
  classical
  obtain ⟨val, hodd, hrep⟩ := exists_odd_rep_of_mem_antiSynchronySubspace hx
  set S : Finset ℤ := Finset.univ.image P.cls
  have hsum : ∑ i : V, x i = ∑ c ∈ S, (P.part c).card • val c := by
    calc ∑ i : V, x i = ∑ i ∈ S.biUnion P.part, x i := by rw [P.part_biUnion_image]
      _ = ∑ c ∈ S, ∑ i ∈ P.part c, x i :=
            Finset.sum_biUnion fun _ _ _ _ hne ↦ P.part_disjoint hne
      _ = ∑ c ∈ S, ∑ _i ∈ P.part c, val c := by
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hrep i, (P.mem_part_iff c i).mp hi]
      _ = ∑ c ∈ S, (P.part c).card • val c := by simp [Finset.sum_const]
  have hS_neg : ∀ c, c ∈ S ↔ -c ∈ S := fun c ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact (P.neg_mem_range_iff c).symm
  have hneg : ∑ c ∈ S, (P.part c).card • val c = -(∑ c ∈ S, (P.part c).card • val c) := by
    calc ∑ c ∈ S, (P.part c).card • val c
        = ∑ c ∈ S, (P.part (-c)).card • val (-c) :=
          Finset.sum_equiv (Equiv.neg ℤ) (fun c ↦ hS_neg c) (fun c _ ↦ by simp)
      _ = ∑ c ∈ S, -((P.part c).card • val c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← hcard c, hodd c, smul_neg]
      _ = -(∑ c ∈ S, (P.part c).card • val c) := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • (∑ i : V, x i) = 0 := by
    rw [hsum, two_smul]
    calc _ = -(∑ c ∈ S, (P.part c).card • val c) + (∑ c ∈ S, (P.part c).card • val c) := by
          nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end AntiSynchronySubspace

/-! ### Odd-balanced matched partitions and connected equal-cardinality theorem -/

section OddBalanced

variable {V : Type*} (Γ : SimpleGraph V) [Fintype V] [DecidableRel Γ.Adj]

/-- A matched partition `P` of a simple graph `Γ` is *odd-balanced* if:
1. `partDegree Γ P c i = partDegree Γ P (-c) j` whenever `P.cls i ≠ 0`, `c ≠ P.cls i`, and
   `P.cls i = -P.cls j`;
2. `partDegree Γ P c i = partDegree Γ P (-c) i` whenever `P.cls i = 0` and `c ≠ 0`. -/
def IsOddBalanced (P : MatchedPartition V) : Prop :=
  (∀ c : ℤ, ∀ i j : V, P.cls i ≠ 0 → c ≠ P.cls i → P.cls i = -P.cls j →
    partDegree Γ P c i = partDegree Γ P (-c) j) ∧
  (∀ c : ℤ, ∀ i : V, P.cls i = 0 → c ≠ 0 →
    partDegree Γ P c i = partDegree Γ P (-c) i)

@[simp]
theorem isOddBalanced_iff (P : MatchedPartition V) :
    IsOddBalanced Γ P ↔
      (∀ c : ℤ, ∀ i j : V, P.cls i ≠ 0 → c ≠ P.cls i → P.cls i = -P.cls j →
        partDegree Γ P c i = partDegree Γ P (-c) j) ∧
      (∀ c : ℤ, ∀ i : V, P.cls i = 0 → c ≠ 0 →
        partDegree Γ P c i = partDegree Γ P (-c) i) := Iff.rfl

variable {Γ}

/-- Vertices in the same nonzero class of an odd-balanced partition have identical external
part degrees. -/
theorem IsOddBalanced.partDegree_eq_of_cls_eq {P : MatchedPartition V} (hP : IsOddBalanced Γ P)
    {c : ℤ} {i j : V} (hi : P.cls i ≠ 0) (hc : c ≠ P.cls i) (hij : P.cls i = P.cls j) :
    partDegree Γ P c i = partDegree Γ P c j := by
  obtain ⟨k, hk⟩ := P.symm_range (P.cls i) ⟨i, rfl⟩
  have hik : P.cls i = -P.cls k := by rw [hk, neg_neg]
  exact (hP.1 c i k hi hc hik).trans (hP.1 c j k (hij ▸ hi) (hij ▸ hc) (hij.symm.trans hik)).symm

/-- In a connected graph, no vertex in a nonzero class of an odd-balanced partition can have all
of its neighbors in its own class. -/
theorem IsOddBalanced.exists_adj_ne_cls_of_connected {P : MatchedPartition V}
    (hconn : Γ.Connected) (hP : IsOddBalanced Γ P) {i : V} (hi : P.cls i ≠ 0) :
    ∃ w : V, Γ.Adj i w ∧ P.cls w ≠ P.cls i := by
  by_contra hno
  push Not at hno
  have hdeg_zero : ∀ c : ℤ, c ≠ P.cls i → partDegree Γ P c i = 0 := by
    intro c hc
    rw [partDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hadj, hw⟩
    exact hc (hw.symm.trans (hno w hadj))
  obtain ⟨j₀, hj₀⟩ := P.symm_range (P.cls i) ⟨i, rfl⟩
  have hstep : ∀ u v : V, P.cls u = -P.cls i → Γ.Adj u v → P.cls v = -P.cls i := by
    intro u v hu hadj
    by_contra hv
    have hpos : 0 < partDegree Γ P (P.cls v) u := partDegree_pos_of_adj Γ P hadj
    have hcu : -P.cls v ≠ P.cls i := by intro heq; apply hv; linarith
    have heq : partDegree Γ P (-P.cls v) i = partDegree Γ P (P.cls v) u := by
      simpa using hP.1 (-P.cls v) i u hi hcu (by rw [hu, neg_neg])
    have hz : partDegree Γ P (-P.cls v) i = 0 := hdeg_zero (-P.cls v) hcu
    omega
  have hreach : ∀ u v : V, P.cls u = -P.cls i → Γ.Reachable u v → P.cls v = -P.cls i := by
    intro u v hu ⟨w⟩
    induction w with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hstep _ _ hu hadj)
  have hcls_i : P.cls i = -P.cls i := hreach j₀ i hj₀ (hconn j₀ i)
  exact hi (by linarith)

private lemma card_ratio_eq_of_adj {P : MatchedPartition V} (hP : IsOddBalanced Γ P)
    {u v : V} (hadj : Γ.Adj u v) :
    (P.part (P.cls u)).card * (P.part (-P.cls v)).card =
      (P.part (P.cls v)).card * (P.part (-P.cls u)).card := by
  set a := P.cls u
  set b := P.cls v
  by_cases hab : a = b
  · simp [hab]
  have hdeg_side :
      ∀ {x y : V}, P.cls x ≠ 0 → P.cls y ≠ P.cls x →
        (∑ i ∈ P.part (P.cls x), partDegree Γ P (P.cls y) i =
            (P.part (P.cls x)).card * partDegree Γ P (P.cls y) x) ∧
        (∑ j ∈ P.part (-P.cls x), partDegree Γ P (-P.cls y) j =
            (P.part (-P.cls x)).card * partDegree Γ P (P.cls y) x) := by
    intro x y hx hxy
    refine ⟨?_, ?_⟩
    · calc ∑ i ∈ P.part (P.cls x), partDegree Γ P (P.cls y) i
          = ∑ _i ∈ P.part (P.cls x), partDegree Γ P (P.cls y) x :=
            Finset.sum_congr rfl fun i hi ↦
              hP.partDegree_eq_of_cls_eq ((P.mem_part_iff _ i).mp hi ▸ hx)
                ((P.mem_part_iff _ i).mp hi ▸ hxy) ((P.mem_part_iff _ i).mp hi)
        _ = (P.part (P.cls x)).card * partDegree Γ P (P.cls y) x := by simp
    · calc ∑ j ∈ P.part (-P.cls x), partDegree Γ P (-P.cls y) j
          = ∑ _j ∈ P.part (-P.cls x), partDegree Γ P (P.cls y) x :=
            Finset.sum_congr rfl fun j hj ↦
              (hP.1 (P.cls y) x j hx hxy (by rw [(P.mem_part_iff _ j).mp hj, neg_neg])).symm
        _ = (P.part (-P.cls x)).card * partDegree Γ P (P.cls y) x := by simp
  have hzero_edge : ∀ {x y : V}, P.cls x = 0 → P.cls y ≠ 0 → Γ.Adj x y →
      (P.part (P.cls y)).card = (P.part (-P.cls y)).card := by
    intro x y hx hy hxy
    have h0 : ∑ i ∈ P.part 0, partDegree Γ P (P.cls y) i =
        ∑ i ∈ P.part 0, partDegree Γ P (-P.cls y) i :=
      Finset.sum_congr rfl fun i hi ↦ hP.2 (P.cls y) i ((P.mem_part_iff 0 i).mp hi) hy
    obtain ⟨hy1, hy2⟩ := hdeg_side hy (hx.symm ▸ Ne.symm hy)
    have hpos : 0 < partDegree Γ P (P.cls x) y := partDegree_pos_of_adj Γ P hxy.symm
    have hE1 : (P.part (P.cls y)).card * partDegree Γ P (P.cls x) y =
        (P.part (-P.cls y)).card * partDegree Γ P (P.cls x) y := by
      calc (P.part (P.cls y)).card * partDegree Γ P (P.cls x) y
          = ∑ j ∈ P.part (P.cls y), partDegree Γ P (P.cls x) j := hy1.symm
        _ = ∑ i ∈ P.part (P.cls x), partDegree Γ P (P.cls y) i := sum_partDegree_comm Γ P _ _
        _ = ∑ i ∈ P.part (P.cls x), partDegree Γ P (-P.cls y) i := by simpa [hx] using h0
        _ = ∑ j ∈ P.part (-P.cls y), partDegree Γ P (-P.cls x) j := by
            simpa [hx] using sum_partDegree_comm Γ P (P.cls x) (-P.cls y)
        _ = (P.part (-P.cls y)).card * partDegree Γ P (P.cls x) y := hy2
    exact Nat.eq_of_mul_eq_mul_right hpos hE1
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun h ↦ hab (ha.trans h.symm)
    have hcb : (P.part b).card = (P.part (-b)).card := hzero_edge ha hb hadj
    simp [a, b, ha, hcb, mul_comm]
  · by_cases hb : b = 0
    · have hca : (P.part a).card = (P.part (-a)).card := hzero_edge hb ha hadj.symm
      simp [a, b, hb, hca, mul_comm]
    · obtain ⟨ha1, ha2⟩ := hdeg_side ha (Ne.symm hab)
      obtain ⟨hb1, hb2⟩ := hdeg_side hb hab
      set d₁ := partDegree Γ P b u
      set d₂ := partDegree Γ P a v
      have hd₁ : 0 < d₁ := partDegree_pos_of_adj Γ P hadj
      have hd₂ : 0 < d₂ := partDegree_pos_of_adj Γ P hadj.symm
      have hE : (P.part a).card * d₁ = (P.part b).card * d₂ :=
        ha1.symm.trans ((sum_partDegree_comm Γ P a b).trans hb1)
      have hEn : (P.part (-a)).card * d₁ = (P.part (-b)).card * d₂ :=
        ha2.symm.trans ((sum_partDegree_comm Γ P (-a) (-b)).trans hb2)
      have hmul : (P.part a).card * (P.part (-b)).card * (d₁ * d₂) =
          (P.part b).card * (P.part (-a)).card * (d₁ * d₂) := by
        calc (P.part a).card * (P.part (-b)).card * (d₁ * d₂)
            = ((P.part a).card * d₁) * ((P.part (-b)).card * d₂) := by ring
          _ = ((P.part b).card * d₂) * ((P.part (-a)).card * d₁) := by rw [hE, hEn]
          _ = (P.part b).card * (P.part (-a)).card * (d₁ * d₂) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hd₁ hd₂) hmul

/-- In a connected simple graph, every odd-balanced matched partition has equal cardinalities for
opposite classes: `(P.part c).card = (P.part (-c)).card` for all `c : ℤ`. -/
theorem IsOddBalanced.card_part_eq_card_part_neg_of_connected {P : MatchedPartition V}
    (hconn : Γ.Connected) (hP : IsOddBalanced Γ P) (c : ℤ) :
    (P.part c).card = (P.part (-c)).card := by
  by_cases hc : c ∈ Set.range P.cls
  · set ratio : V → ℚ := fun u ↦ ((P.part (P.cls u)).card : ℚ) / (P.part (-P.cls u)).card
    have hpos : ∀ u : V, (0 : ℚ) < (P.part (-P.cls u)).card := fun u ↦ by
      have hne : (P.part (-P.cls u)).Nonempty :=
        (P.part_neg_nonempty_iff (P.cls u)).mpr ⟨u, (P.mem_part_iff (P.cls u) u).mpr rfl⟩
      exact_mod_cast Finset.card_pos.mpr hne
    have hadj_ratio : ∀ {u v : V}, Γ.Adj u v → ratio u = ratio v := fun hadj ↦ by
      dsimp only [ratio]
      rw [div_eq_div_iff (ne_of_gt (hpos _)) (ne_of_gt (hpos _))]
      exact_mod_cast card_ratio_eq_of_adj hP hadj
    have hreach_ratio : ∀ {u v : V}, Γ.Reachable u v → ratio u = ratio v := by
      intro u v ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_ratio hadj).trans ih
    obtain ⟨u, hu⟩ := hc
    obtain ⟨v, hv⟩ := P.symm_range c ⟨u, hu⟩
    have hrat : ratio u = ratio v := hreach_ratio (hconn u v)
    dsimp only [ratio] at hrat
    rw [div_eq_div_iff (ne_of_gt (hpos u)) (ne_of_gt (hpos v))] at hrat
    have hsq : (P.part c).card * (P.part c).card = (P.part (-c)).card * (P.part (-c)).card := by
      have hq : ((P.part c).card : ℚ) * (P.part c).card =
          ((P.part (-c)).card : ℚ) * (P.part (-c)).card := by simpa [hu, hv] using hrat
      exact_mod_cast hq
    nlinarith
  · have hnc : -c ∉ Set.range P.cls := fun h ↦ hc ((P.neg_mem_range_iff c).mp h)
    rw [P.part_eq_empty_of_not_mem_range hc, P.part_eq_empty_of_not_mem_range hnc]

/-- In a connected simple graph, every state in the anti-synchrony subspace of an odd-balanced
matched partition has zero sum across all vertices. -/
theorem IsOddBalanced.sum_eq_zero_of_connected {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : MatchedPartition V} (hconn : Γ.Connected) (hP : IsOddBalanced Γ P) {x : V → E}
    (hx : x ∈ antiSynchronySubspace E P) :
    ∑ i : V, x i = 0 :=
  sum_eq_zero_of_mem_antiSynchronySubspace_of_card_eq hx
    (hP.card_part_eq_card_part_neg_of_connected hconn)

end OddBalanced

section DisconnectedCounterexample

/-- The disconnected 3-vertex graph with a single edge `{0, 1}` and isolated vertex `2`. -/
def disconnectedCounterexampleGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))

/-- Explicit adjacency relation of `disconnectedCounterexampleGraph`. -/
theorem disconnectedCounterexampleGraph_adj (u v : Fin 3) :
    disconnectedCounterexampleGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  simp only [disconnectedCounterexampleGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Decidable adjacency instance for `disconnectedCounterexampleGraph`. -/
instance instDecidableRelDisconnectedCounterexampleGraphAdj :
    DecidableRel disconnectedCounterexampleGraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
    (disconnectedCounterexampleGraph_adj u v).symm

/-- The matched partition on `Fin 3` with classes `cls = ![1, 1, -1]`. -/
def disconnectedCounterexamplePartition : MatchedPartition (Fin 3) :=
  MatchedPartition.ofNeg ![1, 1, -1] (by
    intro i; fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩)

/-- Class labels of `disconnectedCounterexamplePartition`. -/
theorem disconnectedCounterexamplePartition_cls (i : Fin 3) :
    disconnectedCounterexamplePartition.cls i = (![1, 1, -1] : Fin 3 → ℤ) i := rfl

/-- Counterexample showing connectedness is necessary for matched classes of an odd-balanced
partition to have equal cardinalities (and for states in the anti-synchrony subspace to have
zero vertex sum). -/
theorem disconnected_oddBalanced_unequal_card_counterexample :
    ¬ disconnectedCounterexampleGraph.Connected ∧
      IsOddBalanced disconnectedCounterexampleGraph disconnectedCounterexamplePartition ∧
      (disconnectedCounterexamplePartition.part 1).card ≠
        (disconnectedCounterexamplePartition.part (-1)).card ∧
      ∃ x : Fin 3 → ℝ,
        x ∈ antiSynchronySubspace ℝ disconnectedCounterexamplePartition ∧
        ∑ i : Fin 3, x i ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hconn
    rcases hconn 2 0 with ⟨w⟩
    cases w with
    | cons hadj _ =>
      rw [disconnectedCounterexampleGraph_adj] at hadj
      rcases hadj with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)
  · refine ⟨?_, ?_⟩
    · intro c i j _ hc hij
      have hzero_deg : ∀ (u : Fin 3) (d : ℤ), d ≠ 1 →
          partDegree disconnectedCounterexampleGraph
            disconnectedCounterexamplePartition d u = 0 := by
        intro u d hd
        rw [partDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hadj, hk⟩
        rw [disconnectedCounterexampleGraph_adj] at hadj
        fin_cases u <;> fin_cases k
        all_goals
          first
          | exact absurd hadj (by decide)
          | exact hd (hk.symm.trans (by decide))
      have hdeg2 : ∀ d : ℤ,
          partDegree disconnectedCounterexampleGraph
            disconnectedCounterexamplePartition d 2 = 0 := by
        intro d
        rw [partDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hadj, _⟩
        rw [disconnectedCounterexampleGraph_adj] at hadj
        fin_cases k <;> exact absurd hadj (by decide)
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · have hc1 : c ≠ 1 := hc
        exact (hzero_deg 0 c hc1).trans (hdeg2 (-c)).symm
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · have hc1 : c ≠ 1 := hc
        exact (hzero_deg 1 c hc1).trans (hdeg2 (-c)).symm
      · have hcm1 : c ≠ -1 := hc
        exact (hdeg2 c).trans (hzero_deg 0 (-c) (by omega)).symm
      · have hcm1 : c ≠ -1 := hc
        exact (hdeg2 c).trans (hzero_deg 1 (-c) (by omega)).symm
      · exact absurd hij (by decide)
    · intro c i hi _
      fin_cases i <;> exact absurd hi (by decide)
  · decide
  · refine ⟨![1, 1, -1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · norm_num
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · norm_num
      · norm_num
      · norm_num
      · exact absurd hij (by decide)
    · norm_num [Fin.sum_univ_three]

end DisconnectedCounterexample

/-! ### Odd-difference-coupled vector fields -/

section OddDiffVectorField

variable {V : Type*} (Γ : SimpleGraph V) [Fintype V] [DecidableRel Γ.Adj]

/-- An odd-difference-coupled vector field on a simple graph `Γ` with internal dynamics `g` and
diffusive interaction `h`:
`f_i(x) = g(x_i) + ∑_{j ~ i} h(x_i - x_j)`. -/
def oddDiffVectorField {E : Type*} [AddCommGroup E] (g h : E → E) (x : V → E) (i : V) : E :=
  g (x i) + ∑ j : V, if Γ.Adj i j then h (x i - x j) else 0

theorem oddDiffVectorField_apply {E : Type*} [AddCommGroup E] (g h : E → E) (x : V → E) (i : V) :
    oddDiffVectorField Γ g h x i = g (x i) + ∑ j : V, if Γ.Adj i j then h (x i - x j) else 0 :=
  rfl

/-- For `g = 0` and `h = id` on `ℝ`, `oddDiffVectorField` coincides with multiplication by the
graph Laplacian `Γ.lapMatrix ℝ`. -/
theorem oddDiffVectorField_zero_id_eq_lapMatrix_mulVec [DecidableEq V] (x : V → ℝ) :
    oddDiffVectorField Γ (fun _ ↦ 0) id x = Γ.lapMatrix ℝ *ᵥ x := by
  ext i
  rw [oddDiffVectorField_apply, zero_add, SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp [SimpleGraph.mem_neighborFinset]

private lemma odd_map_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → E}
    (hf : ∀ u, f (-u) = -f u) : f 0 = 0 := by
  have hneg : f 0 = -f 0 := by simpa using hf 0
  have h2 : (2 : ℝ) • f 0 = 0 := by
    rw [two_smul]
    calc f 0 + f 0 = -f 0 + f 0 := by nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel (f 0)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sum_adj_eq_sum_partDegree {E : Type*} [AddCommGroup E]
    (P : MatchedPartition V) (h : E → E) (val : ℤ → E) (i : V) :
    (∑ k : V, if Γ.Adj i k then h (val (P.cls i) - val (P.cls k)) else 0) =
      ∑ c ∈ Finset.univ.image P.cls, partDegree Γ P c i • h (val (P.cls i) - val c) := by
  classical
  calc (∑ k : V, if Γ.Adj i k then h (val (P.cls i) - val (P.cls k)) else 0)
      = ∑ k ∈ (Finset.univ.image P.cls).biUnion P.part,
          if Γ.Adj i k then h (val (P.cls i) - val (P.cls k)) else 0 := by
        rw [P.part_biUnion_image]
    _ = ∑ c ∈ Finset.univ.image P.cls, ∑ k ∈ P.part c,
          if Γ.Adj i k then h (val (P.cls i) - val (P.cls k)) else 0 :=
        Finset.sum_biUnion fun _ _ _ _ hne ↦ P.part_disjoint hne
    _ = ∑ c ∈ Finset.univ.image P.cls,
          partDegree Γ P c i • h (val (P.cls i) - val c) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hcongr :
            (∑ k ∈ P.part c, if Γ.Adj i k then h (val (P.cls i) - val (P.cls k)) else 0) =
              ∑ k ∈ P.part c, if Γ.Adj i k then h (val (P.cls i) - val c) else 0 :=
          Finset.sum_congr rfl fun k hk ↦ by rw [(P.mem_part_iff c k).mp hk]
        rw [hcongr, ← Finset.sum_filter, Finset.sum_const, partDegree_def]
        congr 2
        ext k; simp [MatchedPartition.mem_part_iff, and_comm]

variable {Γ}

/-- Sufficiency of odd-balance: if `P` is an odd-balanced matched partition of `Γ`, then every
odd-difference-coupled vector field with odd `g, h : E → E` maps `antiSynchronySubspace E P`
into itself. -/
theorem IsOddBalanced.mapsTo_oddDiffVectorField {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : MatchedPartition V} (hP : IsOddBalanced Γ P) {g h : E → E}
    (hg : ∀ u, g (-u) = -g u) (hh : ∀ u, h (-u) = -h u)
    {x : V → E} (hx : x ∈ antiSynchronySubspace E P) :
    oddDiffVectorField Γ g h x ∈ antiSynchronySubspace E P := by
  obtain ⟨val, hodd, hrep⟩ := exists_odd_rep_of_mem_antiSynchronySubspace hx
  have hg0 : g 0 = 0 := odd_map_zero hg
  have hh0 : h 0 = 0 := odd_map_zero hh
  set S : Finset ℤ := Finset.univ.image P.cls
  have hS_neg : ∀ c, c ∈ S ↔ -c ∈ S := fun c ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact (P.neg_mem_range_iff c).symm
  have hsum_rep : ∀ u : V, (∑ k : V, if Γ.Adj u k then h (x u - x k) else 0) =
      ∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c) := fun u ↦ by
    have htmp : (∑ k : V, if Γ.Adj u k then h (x u - x k) else 0) =
        ∑ k : V, if Γ.Adj u k then h (val (P.cls u) - val (P.cls k)) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hrep u, hrep k]
    rw [htmp, sum_adj_eq_sum_partDegree Γ P h val u]
  have hf_zero : ∀ u : V, P.cls u = 0 → oddDiffVectorField Γ g h x u = 0 := by
    intro u hu
    have hxu : x u = 0 := mem_antiSynchronySubspace_zero_of_cls_zero hx hu
    have hval0 : val 0 = 0 := by rw [← hu, ← hrep u, hxu]
    rw [oddDiffVectorField_apply, hsum_rep u, hxu, hg0, zero_add]
    have hneg_sum :
        (∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c)) =
          -(∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c)) := by
      calc (∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c))
          = ∑ c ∈ S, partDegree Γ P (-c) u • h (val (P.cls u) - val (-c)) :=
            Finset.sum_equiv (Equiv.neg ℤ) (fun c ↦ hS_neg c) (fun c _ ↦ by simp)
        _ = ∑ c ∈ S, -(partDegree Γ P c u • h (val (P.cls u) - val c)) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : c = 0
            · simp [hc, hu, hval0, hh0]
            · rw [← hP.2 c u hu hc, hu, hval0, hodd c, zero_sub, zero_sub, hh (-val c), smul_neg]
        _ = -(∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c)) := by
            rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • (∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c)) = 0 := by
      rw [two_smul]
      calc _ = -(∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c)) +
              (∑ c ∈ S, partDegree Γ P c u • h (val (P.cls u) - val c)) := by nth_rw 1 [hneg_sum]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  intro i j hij
  by_cases hi0 : P.cls i = 0
  · have hj0 : P.cls j = 0 := by linarith
    rw [hf_zero i hi0, hf_zero j hj0, neg_zero]
  · rw [oddDiffVectorField_apply, oddDiffVectorField_apply, hsum_rep i, hsum_rep j, neg_add,
      hx i j hij, hg (x j), ← Finset.sum_neg_distrib]
    congr 1
    calc (∑ c ∈ S, partDegree Γ P c i • h (val (P.cls i) - val c))
        = ∑ c ∈ S, -(partDegree Γ P (-c) j • h (val (P.cls j) - val (-c))) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hci : c = P.cls i
          · have hcj : -P.cls i = P.cls j := by linarith
            simp [hci, hcj, hh0]
          · have hval_neg : val (P.cls j) - val (-c) = -(val (P.cls i) - val c) := by
              have hj_eq : P.cls j = -P.cls i := by linarith
              rw [hj_eq, hodd (P.cls i), hodd c]; abel
            rw [hP.1 c i j hi0 hci hij, hval_neg, hh, smul_neg, neg_neg]
      _ = ∑ c ∈ S, -(partDegree Γ P c j • h (val (P.cls j) - val c)) :=
          Finset.sum_equiv (Equiv.neg ℤ) (fun c ↦ hS_neg c) (fun c _ ↦ by simp)

/-- The graph Laplacian maps the anti-synchrony subspace of any odd-balanced matched partition
into itself. -/
theorem IsOddBalanced.lapMatrix_mapsTo [DecidableEq V] {P : MatchedPartition V}
    (hP : IsOddBalanced Γ P) {x : V → ℝ} (hx : x ∈ antiSynchronySubspace ℝ P) :
    Γ.lapMatrix ℝ *ᵥ x ∈ antiSynchronySubspace ℝ P := by
  rw [← oddDiffVectorField_zero_id_eq_lapMatrix_mulVec]
  exact hP.mapsTo_oddDiffVectorField (g := fun _ ↦ 0) (h := id) (fun _ ↦ neg_zero.symm)
    (fun _ ↦ rfl) hx

/-! #### Necessity of odd-balance via odd power monomials -/

private lemma eq_zero_of_sum_mul_pow_eq_zero {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (hinj : Set.InjOn a s) (hsum : ∀ r : ℕ, ∑ k ∈ s, c k * (a k) ^ r = 0) :
    ∀ k ∈ s, c k = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => intro k hk; exact absurd hk (Finset.notMem_empty k)
  | insert i t hit ih =>
    have hshift : ∀ r : ℕ, ∑ k ∈ t, (c k * (a k - a i)) * (a k) ^ r = 0 := by
      intro r
      have h1 := hsum (r + 1)
      have h0 := hsum r
      rw [Finset.sum_insert hit] at h1 h0
      have hlin : (c i * a i ^ (r + 1) + ∑ k ∈ t, c k * a k ^ (r + 1)) -
          a i * (c i * a i ^ r + ∑ k ∈ t, c k * a k ^ r) = 0 := by
        rw [h1, h0, mul_zero, sub_zero]
      have hre : ∑ k ∈ t, (c k * (a k - a i)) * a k ^ r =
          (c i * a i ^ (r + 1) + ∑ k ∈ t, c k * a k ^ (r + 1)) -
            a i * (c i * a i ^ r + ∑ k ∈ t, c k * a k ^ r) := by
        rw [mul_add, Finset.mul_sum]
        have hci : c i * a i ^ (r + 1) - a i * (c i * a i ^ r) = 0 := by rw [pow_succ]; ring
        have hsub : (c i * a i ^ (r + 1) + ∑ k ∈ t, c k * a k ^ (r + 1)) -
            (a i * (c i * a i ^ r) + ∑ k ∈ t, a i * (c k * a k ^ r)) =
            (c i * a i ^ (r + 1) - a i * (c i * a i ^ r)) +
              (∑ k ∈ t, c k * a k ^ (r + 1) - ∑ k ∈ t, a i * (c k * a k ^ r)) := by ring
        rw [hsub, hci, zero_add, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      rw [hre, hlin]
    have ht_zero : ∀ k ∈ t, c k = 0 := by
      intro k hk
      have hmul := ih (fun k ↦ c k * (a k - a i)) (hinj.mono (Finset.subset_insert i t))
        hshift k hk
      have hne : a k ≠ a i := fun heq ↦
        hit (hinj (Finset.mem_insert_of_mem hk) (Finset.mem_insert_self i t) heq ▸ hk)
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
    have hci : c i = 0 := by
      have h0 := hsum 0
      rw [Finset.sum_insert hit] at h0
      have ht0 : ∑ k ∈ t, c k * a k ^ 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [ht_zero k hk]
      rw [ht0, add_zero, pow_zero, mul_one] at h0
      exact h0
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkt
    · exact hci
    · exact ht_zero k hkt

private def sepVal (c : ℤ) : ℤ :=
  if c = 0 then 0 else if 0 < c then (5 : ℤ) ^ c.natAbs else -((5 : ℤ) ^ c.natAbs)

private lemma sepVal_neg (c : ℤ) : sepVal (-c) = -sepVal c := by
  unfold sepVal
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have h1 : c ≠ 0 := ne_of_lt hlt
    have h2 : -c ≠ 0 := neg_ne_zero.mpr h1
    have h3 : 0 < -c := neg_pos.mpr hlt
    have h4 : ¬ (0 < c) := not_lt.mpr (le_of_lt hlt)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h4),
      Int.natAbs_neg, neg_neg]
  · simp
  · have h1 : c ≠ 0 := ne_of_gt hgt
    have h2 : -c ≠ 0 := neg_ne_zero.mpr h1
    have h3 : ¬ (0 < -c) := by lia
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
      Int.natAbs_neg]

private lemma sepVal_abs (c : ℤ) :
    |sepVal c| = if c = 0 then 0 else (5 : ℤ) ^ c.natAbs := by
  unfold sepVal
  by_cases hc : c = 0
  · simp [hc]
  · have hp : (0 : ℤ) ≤ (5 : ℤ) ^ c.natAbs := by positivity
    by_cases hpos : 0 < c <;> simp [hc, hpos, abs_of_nonneg hp]

private lemma sepVal_injective : Function.Injective sepVal := by
  intro a b hab
  have habs : |sepVal a| = |sepVal b| := congrArg abs hab
  rw [sepVal_abs, sepVal_abs] at habs
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceIte] at habs
      have hpos : (0 : ℤ) < (5 : ℤ) ^ b.natAbs := by positivity
      omega
  · by_cases hb : b = 0
    · simp only [ha, hb, ↓reduceIte] at habs
      have hpos : (0 : ℤ) < (5 : ℤ) ^ a.natAbs := by positivity
      omega
    · simp only [ha, hb, ↓reduceIte] at habs
      have hnat : (5 : ℕ) ^ a.natAbs = (5 : ℕ) ^ b.natAbs := by exact_mod_cast habs
      have hna : a.natAbs = b.natAbs := Nat.pow_right_injective (by decide : 1 < 5) hnat
      have hsign : (0 < a) ↔ (0 < b) := by
        unfold sepVal at hab
        have hpa_pos : (0 : ℤ) < (5 : ℤ) ^ a.natAbs := by positivity
        have hpb_pos : (0 : ℤ) < (5 : ℤ) ^ b.natAbs := by positivity
        by_cases hpa : 0 < a <;> by_cases hpb : 0 < b <;>
          simp only [ha, hb, hpa, hpb, ↓reduceIte] at hab ⊢ <;> omega
      omega

private lemma two_mul_sepVal_ne_add {a c₁ c₂ : ℤ} (ha : a ≠ 0) (hc : c₁ ≠ c₂) :
    2 * sepVal a ≠ sepVal c₁ + sepVal c₂ := by
  intro heq
  have hbound : ∀ {x y : ℤ}, |sepVal y| < |sepVal x| →
      2 * |sepVal a| ≠ |sepVal x + sepVal y| := by
    intro x y hlt h2
    have hx0 : x ≠ 0 := by
      intro h0
      have hx_zero : |sepVal x| = 0 := by rw [sepVal_abs]; simp [h0]
      have hnn : (0 : ℤ) ≤ |sepVal y| := abs_nonneg _
      omega
    set n := x.natAbs
    have hn : 1 ≤ n := Int.natAbs_pos.mpr hx0
    have hx_abs : |sepVal x| = (5 : ℤ) ^ n := by rw [sepVal_abs]; simp [hx0, n]
    have hy_le : |sepVal y| ≤ (5 : ℤ) ^ (n - 1) := by
      by_cases hy0 : y = 0
      · have hy_zero : |sepVal y| = 0 := by rw [sepVal_abs]; simp [hy0]
        rw [hy_zero]; positivity
      · have hy_abs : |sepVal y| = (5 : ℤ) ^ y.natAbs := by rw [sepVal_abs]; simp [hy0]
        rw [hy_abs, hx_abs] at hlt
        have hlt_nat : (5 : ℕ) ^ y.natAbs < (5 : ℕ) ^ n := by exact_mod_cast hlt
        have hle_exp : y.natAbs ≤ n - 1 := by
          have : y.natAbs < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt_nat
          omega
        rw [hy_abs]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 5) hle_exp
    have h5n : (5 : ℤ) ^ n = 5 * (5 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ, mul_comm]
    have hlow : 4 * (5 : ℤ) ^ (n - 1) ≤ |sepVal x + sepVal y| := by
      have htri : |sepVal x| - |sepVal y| ≤ |sepVal x + sepVal y| := by
        simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub (sepVal x) (-sepVal y)
      linarith
    have hhigh : |sepVal x + sepVal y| ≤ 6 * (5 : ℤ) ^ (n - 1) := by
      have htri := abs_add_le (sepVal x) (sepVal y)
      linarith
    have ha_abs : |sepVal a| = (5 : ℤ) ^ a.natAbs := by rw [sepVal_abs]; simp [ha]
    have hp : (0 : ℤ) < (5 : ℤ) ^ (n - 1) := by positivity
    rcases le_or_gt a.natAbs (n - 1) with hle | hgt
    · have hpow : (5 : ℤ) ^ a.natAbs ≤ (5 : ℤ) ^ (n - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 5) hle
      linarith
    · have hpow : (5 : ℤ) ^ n ≤ (5 : ℤ) ^ a.natAbs := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : n ≤ a.natAbs)
      linarith
  rcases lt_trichotomy |sepVal c₁| |sepVal c₂| with hlt | heq_abs | hgt
  · exact hbound hlt (by rw [add_comm, ← heq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)])
  · rcases abs_eq_abs.mp heq_abs with h1 | h2
    · exact hc (sepVal_injective h1)
    · rw [h2, neg_add_cancel] at heq
      exact ha (sepVal_injective (by simpa [sepVal] using (by omega : sepVal a = 0)))
  · exact hbound hgt (by rw [← heq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)])

private lemma sepVal_sub_sq_inj {a : ℤ} (ha : a ≠ 0) :
    Function.Injective (fun c : ℤ ↦ ((sepVal a - sepVal c : ℤ) : ℝ) ^ 2) := by
  intro c₁ c₂ hsq
  have hsqZ : (sepVal a - sepVal c₁) ^ 2 = (sepVal a - sepVal c₂) ^ 2 := by
    dsimp only at hsq
    exact_mod_cast hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqZ with h1 | h2
  · exact sepVal_injective (by linarith)
  · by_contra hc; exact two_mul_sepVal_ne_add ha hc (by linarith)

private lemma isOddBalanced_nonzero_of_mapsTo_oddMonomial {P : MatchedPartition V}
    (hinv : ∀ r : ℕ, ∀ x ∈ antiSynchronySubspace ℝ P,
      oddDiffVectorField Γ (fun _ ↦ 0) (fun u ↦ u ^ (2 * r + 1)) x ∈
        antiSynchronySubspace ℝ P) :
    ∀ c₀ : ℤ, ∀ i j : V, P.cls i ≠ 0 → c₀ ≠ P.cls i → P.cls i = -P.cls j →
      partDegree Γ P c₀ i = partDegree Γ P (-c₀) j := by
  set val : ℤ → ℝ := fun c ↦ (sepVal c : ℝ)
  have hval_odd : ∀ c, val (-c) = -val c := fun c ↦ by simp [val, sepVal_neg]
  set x : V → ℝ := fun i ↦ val (P.cls i)
  have hx : x ∈ antiSynchronySubspace ℝ P := comp_cls_mem_antiSynchronySubspace hval_odd
  set S : Finset ℤ := Finset.univ.image P.cls
  have hS_neg : ∀ c, c ∈ S ↔ -c ∈ S := fun c ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact (P.neg_mem_range_iff c).symm
  have hvf : ∀ (r : ℕ) (u : V),
      oddDiffVectorField Γ (fun _ ↦ 0) (fun t ↦ t ^ (2 * r + 1)) x u =
        ∑ c ∈ S, (partDegree Γ P c u : ℝ) * (val (P.cls u) - val c) ^ (2 * r + 1) := by
    intro r u
    rw [oddDiffVectorField_apply, zero_add]
    simpa [x, nsmul_eq_mul] using
      sum_adj_eq_sum_partDegree Γ P (fun t : ℝ ↦ t ^ (2 * r + 1)) val u
  intro c₀ i j hi0 hc₀ hij
  by_cases hcS : c₀ ∈ S
  · have hsum_zero : ∀ r : ℕ,
        ∑ c ∈ S.erase (P.cls i),
          (((partDegree Γ P c i : ℝ) - (partDegree Γ P (-c) j : ℝ)) *
            (val (P.cls i) - val c)) * ((val (P.cls i) - val c) ^ 2) ^ r = 0 := by
      intro r
      have hmem := hinv r x hx i j hij
      rw [hvf r i, hvf r j] at hmem
      have hj_rew :
          (∑ c ∈ S, (partDegree Γ P c j : ℝ) * (val (P.cls j) - val c) ^ (2 * r + 1)) =
            -(∑ c ∈ S, (partDegree Γ P (-c) j : ℝ) * (val (P.cls i) - val c) ^ (2 * r + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_equiv (Equiv.neg ℤ) (fun c ↦ hS_neg c) fun c _ ↦ ?_
        have hj_eq : P.cls j = -P.cls i := by linarith
        have hdiff : val (P.cls j) - val c = -(val (P.cls i) - val (-c)) := by
          rw [hj_eq, hval_odd (P.cls i), hval_odd c]; ring
        simp only [Equiv.neg_apply, neg_neg]
        rw [hdiff, Odd.neg_pow ⟨r, rfl⟩]; ring
      rw [hj_rew, neg_neg] at hmem
      have hdiff_sum :
          ∑ c ∈ S, ((partDegree Γ P c i : ℝ) - (partDegree Γ P (-c) j : ℝ)) *
            (val (P.cls i) - val c) ^ (2 * r + 1) = 0 := by
        have hsplit : ∑ c ∈ S, ((partDegree Γ P c i : ℝ) - (partDegree Γ P (-c) j : ℝ)) *
            (val (P.cls i) - val c) ^ (2 * r + 1) =
            (∑ c ∈ S, (partDegree Γ P c i : ℝ) * (val (P.cls i) - val c) ^ (2 * r + 1)) -
            (∑ c ∈ S, (partDegree Γ P (-c) j : ℝ) * (val (P.cls i) - val c) ^ (2 * r + 1)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        linarith
      have hmem_i : P.cls i ∈ S := Finset.mem_image_of_mem P.cls (Finset.mem_univ i)
      rw [← Finset.add_sum_erase _ _ hmem_i] at hdiff_sum
      have h0term :
          ((partDegree Γ P (P.cls i) i : ℝ) - (partDegree Γ P (-P.cls i) j : ℝ)) *
            (val (P.cls i) - val (P.cls i)) ^ (2 * r + 1) = 0 := by simp
      rw [h0term, zero_add] at hdiff_sum
      rw [← hdiff_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← pow_mul, mul_assoc, ← pow_succ']
    have hinj : Set.InjOn (fun c : ℤ ↦ (val (P.cls i) - val c) ^ 2) (S.erase (P.cls i)) :=
      fun _ _ _ _ h ↦ sepVal_sub_sq_inj hi0 (by simpa [val] using h)
    have hcoeff := eq_zero_of_sum_mul_pow_eq_zero (S.erase (P.cls i))
      (fun c ↦ (val (P.cls i) - val c) ^ 2)
      (fun c ↦ ((partDegree Γ P c i : ℝ) - (partDegree Γ P (-c) j : ℝ)) *
        (val (P.cls i) - val c))
      hinj hsum_zero c₀ (Finset.mem_erase.mpr ⟨hc₀, hcS⟩)
    have hdiff_ne : val (P.cls i) - val c₀ ≠ 0 := by
      intro h
      have hZ : sepVal (P.cls i) = sepVal c₀ := by
        have hr : (sepVal (P.cls i) : ℝ) = (sepVal c₀ : ℝ) := sub_eq_zero.mp h
        exact_mod_cast hr
      exact hc₀ (sepVal_injective hZ).symm
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hdiff_ne)
  · have hc_nmem : c₀ ∉ Set.range P.cls := by
      simpa [S, Finset.mem_image, Set.mem_range] using hcS
    have hnc_nmem : -c₀ ∉ Set.range P.cls := fun h ↦ hc_nmem ((P.neg_mem_range_iff c₀).mp h)
    rw [partDegree_eq_zero_of_not_mem_range Γ P hc_nmem,
      partDegree_eq_zero_of_not_mem_range Γ P hnc_nmem]

private lemma isOddBalanced_zero_of_mapsTo_oddMonomial {P : MatchedPartition V}
    (hinv : ∀ r : ℕ, ∀ x ∈ antiSynchronySubspace ℝ P,
      oddDiffVectorField Γ (fun _ ↦ 0) (fun u ↦ u ^ (2 * r + 1)) x ∈
        antiSynchronySubspace ℝ P) :
    ∀ c₀ : ℤ, ∀ i : V, P.cls i = 0 → c₀ ≠ 0 →
      partDegree Γ P c₀ i = partDegree Γ P (-c₀) i := by
  set val : ℤ → ℝ := fun c ↦ (sepVal c : ℝ)
  have hval_odd : ∀ c, val (-c) = -val c := fun c ↦ by simp [val, sepVal_neg]
  set x : V → ℝ := fun i ↦ val (P.cls i)
  have hx : x ∈ antiSynchronySubspace ℝ P := comp_cls_mem_antiSynchronySubspace hval_odd
  set S : Finset ℤ := Finset.univ.image P.cls
  have hS_neg : ∀ c, c ∈ S ↔ -c ∈ S := fun c ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact (P.neg_mem_range_iff c).symm
  have hvf : ∀ (r : ℕ) (u : V),
      oddDiffVectorField Γ (fun _ ↦ 0) (fun t ↦ t ^ (2 * r + 1)) x u =
        ∑ c ∈ S, (partDegree Γ P c u : ℝ) * (val (P.cls u) - val c) ^ (2 * r + 1) := by
    intro r u
    rw [oddDiffVectorField_apply, zero_add]
    simpa [x, nsmul_eq_mul] using
      sum_adj_eq_sum_partDegree Γ P (fun t : ℝ ↦ t ^ (2 * r + 1)) val u
  intro c₀ i hi0 hc₀
  set Spos : Finset ℤ := S.filter (fun c ↦ 0 < c)
  have hsum_zero : ∀ r : ℕ,
      ∑ c ∈ Spos,
        (((partDegree Γ P (-c) i : ℝ) - (partDegree Γ P c i : ℝ)) * val c) *
          (val c ^ 2) ^ r = 0 := by
    intro r
    have hmem := mem_antiSynchronySubspace_zero_of_cls_zero (hinv r x hx) hi0
    rw [hvf r i, hi0] at hmem
    have hval0 : val 0 = 0 := by simp [val, sepVal]
    simp_rw [hval0, zero_sub] at hmem
    set Sneg : Finset ℤ := S.filter (fun c ↦ c < 0)
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro c h1 h2; simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
    have herase : Spos ∪ Sneg = S.erase 0 := by
      ext c
      simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hS, hgt⟩ | ⟨hS, hlt⟩)
        · exact ⟨ne_of_gt hgt, hS⟩
        · exact ⟨ne_of_lt hlt, hS⟩
      · rintro ⟨hne, hS⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hS, hlt⟩
        · exact Or.inl ⟨hS, hgt⟩
    have hS_eq :
        (∑ c ∈ S, (partDegree Γ P c i : ℝ) * (-val c) ^ (2 * r + 1)) =
          ∑ c ∈ S.erase 0, (partDegree Γ P c i : ℝ) * (-val c) ^ (2 * r + 1) := by
      by_cases h0S : (0 : ℤ) ∈ S
      · rw [← Finset.add_sum_erase _ _ h0S]; simp [hval0]
      · rw [Finset.erase_eq_of_notMem h0S]
    rw [hS_eq, ← herase, Finset.sum_union hdisj] at hmem
    have hSneg_eq :
        (∑ c ∈ Sneg, (partDegree Γ P c i : ℝ) * (-val c) ^ (2 * r + 1)) =
          ∑ c ∈ Spos, (partDegree Γ P (-c) i : ℝ) * val c ^ (2 * r + 1) := by
      refine Finset.sum_bij (fun c _ ↦ -c) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
      · intro c hc
        simp only [Sneg, Spos, Finset.mem_filter] at hc ⊢
        exact ⟨(hS_neg c).mp hc.1, neg_pos.mpr hc.2⟩
      · intro c hc
        refine ⟨-c, ?_, neg_neg c⟩
        simp only [Sneg, Spos, Finset.mem_filter] at hc ⊢
        exact ⟨(hS_neg c).mp hc.1, neg_lt_zero.mpr hc.2⟩
      · intro c _; rw [neg_neg, hval_odd c]
    rw [hSneg_eq] at hmem
    have hcomb :
        ∑ c ∈ Spos,
          (((partDegree Γ P (-c) i : ℝ) - (partDegree Γ P c i : ℝ)) * val c) *
            (val c ^ 2) ^ r =
          (∑ c ∈ Spos, (partDegree Γ P c i : ℝ) * (-val c) ^ (2 * r + 1)) +
            (∑ c ∈ Spos, (partDegree Γ P (-c) i : ℝ) * val c ^ (2 * r + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Odd.neg_pow ⟨r, rfl⟩, ← pow_mul, mul_assoc, ← pow_succ']; ring
    rw [hcomb, hmem]
  have hval_pos : ∀ {c : ℤ}, 0 < c → 0 < val c := by
    intro c hc
    have h1 : (0 : ℤ) < sepVal c := by
      simp only [sepVal, ne_of_gt hc, ↓reduceIte, hc]; positivity
    exact Int.cast_pos.mpr h1
  have hinj_pos : Set.InjOn (fun c : ℤ ↦ val c ^ 2) Spos := by
    intro c₁ hc₁ c₂ hc₂ hsq
    have hv1 := hval_pos (Finset.mem_filter.mp hc₁).2
    have hv2 := hval_pos (Finset.mem_filter.mp hc₂).2
    have heq : (sepVal c₁ : ℝ) = (sepVal c₂ : ℝ) := by dsimp only [val] at hv1 hv2 hsq; nlinarith
    exact sepVal_injective (by exact_mod_cast heq)
  have hpos_eq : ∀ c ∈ Spos, partDegree Γ P c i = partDegree Γ P (-c) i := by
    intro c hc
    have hcoeff := eq_zero_of_sum_mul_pow_eq_zero Spos
      (fun c ↦ val c ^ 2)
      (fun c ↦ ((partDegree Γ P (-c) i : ℝ) - (partDegree Γ P c i : ℝ)) * val c)
      hinj_pos hsum_zero c hc
    have hv_ne : val c ≠ 0 := ne_of_gt (hval_pos (Finset.mem_filter.mp hc).2)
    have hreal : (partDegree Γ P (-c) i : ℝ) = (partDegree Γ P c i : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hv_ne)
    exact (by exact_mod_cast hreal : partDegree Γ P (-c) i = partDegree Γ P c i).symm
  by_cases hcS : c₀ ∈ S
  · rcases lt_or_gt_of_ne hc₀ with hlt | hgt
    · have hmem : -c₀ ∈ Spos :=
        Finset.mem_filter.mpr ⟨(hS_neg c₀).mp hcS, neg_pos.mpr hlt⟩
      simpa using (hpos_eq (-c₀) hmem).symm
    · exact hpos_eq c₀ (Finset.mem_filter.mpr ⟨hcS, hgt⟩)
  · have hc_nmem : c₀ ∉ Set.range P.cls := by
      simpa [S, Finset.mem_image, Set.mem_range] using hcS
    have hnc_nmem : -c₀ ∉ Set.range P.cls := fun h ↦ hc_nmem ((P.neg_mem_range_iff c₀).mp h)
    rw [partDegree_eq_zero_of_not_mem_range Γ P hc_nmem,
      partDegree_eq_zero_of_not_mem_range Γ P hnc_nmem]

/-- Necessity of odd-balance: if `antiSynchronySubspace ℝ P` is invariant under every pure
odd-monomial diffusive vector field `h(u) = u ^ (2 * r + 1)` (`g = 0`), then `P` is
odd-balanced. -/
theorem isOddBalanced_of_mapsTo_oddMonomial {P : MatchedPartition V}
    (hinv : ∀ r : ℕ, ∀ x ∈ antiSynchronySubspace ℝ P,
      oddDiffVectorField Γ (fun _ ↦ 0) (fun u ↦ u ^ (2 * r + 1)) x ∈
        antiSynchronySubspace ℝ P) :
    IsOddBalanced Γ P :=
  ⟨isOddBalanced_nonzero_of_mapsTo_oddMonomial hinv,
    isOddBalanced_zero_of_mapsTo_oddMonomial hinv⟩

/-- Full characterization of odd-balanced matched partitions via invariance of the anti-synchrony
subspace under all odd-difference-coupled vector fields. -/
theorem isOddBalanced_iff_mapsTo_oddDiffVectorField (P : MatchedPartition V) :
    IsOddBalanced Γ P ↔
      ∀ (g h : ℝ → ℝ), (∀ u, g (-u) = -g u) → (∀ u, h (-u) = -h u) →
        ∀ x ∈ antiSynchronySubspace ℝ P,
          oddDiffVectorField Γ g h x ∈ antiSynchronySubspace ℝ P := by
  refine ⟨fun hP g h hg hh x hx ↦ hP.mapsTo_oddDiffVectorField hg hh hx, fun hinv ↦ ?_⟩
  refine isOddBalanced_of_mapsTo_oddMonomial fun r x hx ↦ ?_
  exact hinv (fun _ ↦ 0) (fun u ↦ u ^ (2 * r + 1)) (fun _ ↦ neg_zero.symm)
    (fun u ↦ Odd.neg_pow ⟨r, rfl⟩ u) x hx

end OddDiffVectorField

/-! ### Benchmark odd-balanced matched partitions -/

section BenchmarkExamples

private lemma isOddBalanced_of_antiAutomorphism {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {P : MatchedPartition V}
    (σ : V ≃ V)
    (hadj : ∀ u v, Γ.Adj (σ u) (σ v) ↔ Γ.Adj u v)
    (hcls : ∀ u, P.cls (σ u) = -P.cls u)
    (hunique : ∀ u v, P.cls u ≠ 0 → P.cls u = -P.cls v → v = σ u)
    (hfix : ∀ u, P.cls u = 0 → σ u = u) :
    IsOddBalanced Γ P := by
  have hdeg : ∀ (c : ℤ) (u : V), partDegree Γ P c u = partDegree Γ P (-c) (σ u) := by
    intro c u
    rw [partDegree_def, partDegree_def]
    refine Finset.card_bij (fun k _ ↦ σ k) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨(hadj u k).mpr hk.1, by rw [hcls k, hk.2]⟩
    · intro k hk
      refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hk_adj : Γ.Adj (σ u) (σ (σ.symm k)) := by simpa using hk.1
      have hk_cls : P.cls (σ (σ.symm k)) = -c := by simpa using hk.2
      rw [hcls (σ.symm k)] at hk_cls
      exact ⟨(hadj u (σ.symm k)).mp hk_adj, neg_inj.mp hk_cls⟩
  refine ⟨fun c i j hi _ hij ↦ ?_, fun c i hi _ ↦ ?_⟩
  · rw [hunique i j hi hij]; exact hdeg c i
  · simpa [hfix i hi] using hdeg c i

/-- Odd-balanced matched partition of `pathGraph 2` with `W_0 = ∅`, `W_+ = {0}`, `W_- = {1}`. -/
def pathTwoPartition : MatchedPartition (Fin 2) :=
  MatchedPartition.ofNeg ![1, -1] (by
    intro i; fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩)

/-- Class labels of `pathTwoPartition`. -/
theorem pathTwoPartition_cls (i : Fin 2) :
    pathTwoPartition.cls i = (![1, -1] : Fin 2 → ℤ) i := rfl

/-- `pathTwoPartition` is an odd-balanced matched partition of `pathGraph 2`. -/
theorem isOddBalanced_pathGraph_two :
    IsOddBalanced (pathGraph 2) pathTwoPartition := by
  refine isOddBalanced_of_antiAutomorphism Fin.revPerm ?_ ?_ ?_ ?_
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide

/-- Odd-balanced matched partition of `pathGraph 3` with `W_0 = {1}`, `W_+ = {0}`, `W_- = {2}`. -/
def pathThreePartition : MatchedPartition (Fin 3) :=
  MatchedPartition.ofNeg ![1, 0, -1] (by
    intro i; fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩)

/-- Class labels of `pathThreePartition`. -/
theorem pathThreePartition_cls (i : Fin 3) :
    pathThreePartition.cls i = (![1, 0, -1] : Fin 3 → ℤ) i := rfl

/-- `pathThreePartition` is an odd-balanced matched partition of `pathGraph 3`. -/
theorem isOddBalanced_pathGraph_three :
    IsOddBalanced (pathGraph 3) pathThreePartition := by
  refine isOddBalanced_of_antiAutomorphism Fin.revPerm ?_ ?_ ?_ ?_
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide

/-- Odd-balanced matched partition of the complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) with
`W_0 = {0}`, `W_- = {1}`, `W_+ = {2}`. -/
def completeThreePartition : MatchedPartition (Fin 3) :=
  MatchedPartition.ofNeg ![0, -1, 1] (by
    intro i; fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩)

/-- Class labels of `completeThreePartition`. -/
theorem completeThreePartition_cls (i : Fin 3) :
    completeThreePartition.cls i = (![0, -1, 1] : Fin 3 → ℤ) i := rfl

private def swapOneTwo : Fin 3 ≃ Fin 3 where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- `completeThreePartition` is an odd-balanced matched partition of `⊤ : SimpleGraph (Fin 3)`. -/
theorem isOddBalanced_completeGraph_three :
    IsOddBalanced (⊤ : SimpleGraph (Fin 3)) completeThreePartition := by
  refine isOddBalanced_of_antiAutomorphism swapOneTwo ?_ ?_ ?_ ?_
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide

/-- Odd-balanced matched partition of `cycleGraph 4` with `W_0 = ∅` and two opposite pairs
`cls = ![1, 2, -1, -2]`. -/
def cycleFourPartition : MatchedPartition (Fin 4) :=
  MatchedPartition.ofNeg ![1, 2, -1, -2] (by
    intro i; fin_cases i
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩)

/-- Class labels of `cycleFourPartition`. -/
theorem cycleFourPartition_cls (i : Fin 4) :
    cycleFourPartition.cls i = (![1, 2, -1, -2] : Fin 4 → ℤ) i := rfl

private def shiftTwo : Fin 4 ≃ Fin 4 where
  toFun k := k + 2
  invFun k := k + 2
  left_inv := by intro k; fin_cases k <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

/-- `cycleFourPartition` is an odd-balanced matched partition of `cycleGraph 4`. -/
theorem isOddBalanced_cycleGraph_four :
    IsOddBalanced (cycleGraph 4) cycleFourPartition := by
  refine isOddBalanced_of_antiAutomorphism shiftTwo ?_ ?_ ?_ ?_
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide
  · intro u v; fin_cases u <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> decide

end BenchmarkExamples

end Papers.arxiv_2408_02352

end
