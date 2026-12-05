module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Javier-Nol, Christian Rubio-Montiel,
   Ingrid Torres-Ramos, "The dib-chromatic number of digraphs", arXiv:2411.14248,
   https://arxiv.org/abs/2411.14248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Order.Lattice.Nat

/-!
# Foundations of the Dib-Chromatic Number of Digraphs

This module formalizes Section 1 of Nahid Javier-Nol, Christian Rubio-Montiel, and Ingrid
Torres-Ramos, *The dib-chromatic number of digraphs* (`arXiv:2411.14248`), building on
`PaperLib.Combinatorics.Digraph.{Basic,Acyclic,Tournament,TournamentColoring}`:

1. **Complete colorings, $b$-colorings, diachromatic number $dac(D)$, and dib-chromatic number
   $dib(D)$**: `IsCompleteColoring`, `CompleteAcyclicColorable`, `dac`, `IsBPlusVertex`,
   `IsBMinusVertex`, `IsBColoring`, `IsAcyclicBColoring`, `BColorable`, and `dib`, together with
   `@[simp]`, `_def`, `_iff`, `Digraph.Iso`, and `Digraph.reverse` APIs.
2. **Existence of acyclic $b$-colorings and sandwich inequalities (Equation 1)**: constructive
   greedy color reduction proving that every finite loopless digraph admits an acyclic $b$-coloring
   (`exists_bColorable`), yielding `dc(D) ≤ dib(D) ≤ dac(D)`
   (`chromaticNumber_le_dib_le_dac`).
3. **Maximum semidegree bound (Equation 2)**: `maxOutDegree` ($\Delta^+(D)$), `maxInDegree`
   ($\Delta^-(D)$), `minMaxDegree` ($\Delta(D) = \min\{\Delta^+(D), \Delta^-(D)\}$), and
   `dib(D) ≤ Δ(D) + 1` (`dib_le_minMaxDegree_add_one`).
4. **Symmetric digraphs and complete symmetric digraphs**: coincidence `dib(G.toDigraph) = b(G)`
   (`dib_toDigraph_eq_bChromaticNumber`) and `dib(K_n) = n` (`dib_completeSymmetric_eq`).
5. **Counterexample to induced-subdigraph monotonicity (Equation 3)**: explicit `8`-vertex
   bipartite symmetric digraph `irvingManloveDigraph` ($K_{4,4} - M_3$) with `dib = 2` containing
   the `6`-vertex induced bidirected cycle `irvingManloveSubdigraph` with `dib = 3`
   (`not_forall_dib_induce_le`).

## Main declarations

- `IsCompleteColoring`, `CompleteAcyclicColorable`, `dac`
- `IsBPlusVertex`, `IsBMinusVertex`, `IsBColoring`, `IsAcyclicBColoring`, `BColorable`, `dib`
- `exists_bColorable`, `chromaticNumber_le_dib`, `dib_le_dac`, `chromaticNumber_le_dib_le_dac`
- `maxOutDegree`, `maxInDegree`, `minMaxDegree`, `dib_le_minMaxDegree_add_one`
- `SimpleGraph.IsBColoring`, `SimpleGraph.bChromaticNumber`, `dib_toDigraph_eq_bChromaticNumber`,
  `dib_completeSymmetric_eq`
- `irvingManloveAdj`, `irvingManloveGraph`, `irvingManloveDigraph`, `irvingManloveSubdigraph`,
  `dib_irvingManloveSubdigraph`, `dib_irvingManloveDigraph`, `not_forall_dib_induce_le`

## Source correspondence

- `Dib20260309.tex` (Section 1):
  - Complete coloring & diachromatic number $dac(D)$: `IsCompleteColoring`,
    `CompleteAcyclicColorable`, `dac`.
  - $b^+$-vertex, $b^-$-vertex, $b$-coloring, and dib-chromatic number $dib(D)$: `IsBPlusVertex`,
    `IsBMinusVertex`, `IsBColoring`, `IsAcyclicBColoring`, `BColorable`, `dib`.
  - Existence of acyclic $b$-colorings: `exists_bColorable`.
  - Equation (`\label{eq1}`): `chromaticNumber_le_dib`, `dib_le_dac`,
    `chromaticNumber_le_dib_le_dac`.
  - Equation (`\label{eq2}`): `maxOutDegree`, `maxInDegree`, `minMaxDegree`,
    `dib_le_minMaxDegree_add_one`.
  - Symmetric digraphs & complete symmetric digraph $K_n$: `dib_toDigraph_eq_bChromaticNumber`,
    `dib_completeSymmetric_eq`.
  - Converse invariance $dib(D) = dib(D^{op})$: `dib_reverse`.

## Formalization notes

- Equation (`\label{eq3}`) in `Dib20260309.tex` (lines 69–72) asserts `dib(H) ≤ dib(D)` for every
  induced subdigraph `H` of a digraph `D`. This fails even for finite loopless symmetric digraphs:
  `irvingManloveDigraph` on `Fin 8` satisfies `dib = 2` while its induced subdigraph
  `irvingManloveSubdigraph` on `{0, 1, 2, 4, 5, 6}` satisfies `dib = 3`
  (`not_forall_dib_induce_le`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_14248

/-! ### 1. Complete Colorings, $b$-Colorings, $dac(D)$, and $dib(D)$ -/

section Definitions

variable {V W : Type*}

/-- A coloring `c : V → α` of a digraph `D` is complete if for every pair of distinct colors
`(i, j)` there exists a directed arc `D.Adj u v` with `c u = i` and `c v = j`. -/
def IsCompleteColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ ⦃i j : α⦄, i ≠ j → ∃ u v : V, c u = i ∧ c v = j ∧ D.Adj u v

/-- Definitional unfolding of `IsCompleteColoring`. -/
lemma isCompleteColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    IsCompleteColoring D c =
      ∀ ⦃i j : α⦄, i ≠ j → ∃ u v : V, c u = i ∧ c v = j ∧ D.Adj u v := rfl

/-- Logical characterization of `IsCompleteColoring`. -/
@[grind =]
theorem isCompleteColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    IsCompleteColoring D c ↔ ∀ ⦃i j : α⦄, i ≠ j → ∃ u v : V, c u = i ∧ c v = j ∧ D.Adj u v := .rfl

/-- Arc reversal preserves and reflects complete colorings. -/
@[simp]
theorem isCompleteColoring_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} :
    IsCompleteColoring D.reverse c ↔ IsCompleteColoring D c := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · obtain ⟨v, u, hv, hu, hvu⟩ := h hij.symm
    exact ⟨u, v, hu, hv, hvu⟩
  · obtain ⟨v, u, hv, hu, hvu⟩ := h hij.symm
    exact ⟨u, v, hu, hv, hvu⟩

/-- Digraph isomorphisms preserve and reflect complete colorings. -/
theorem iso_isCompleteColoring_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : Type*}
    {c : W → α} : IsCompleteColoring D (c ∘ φ) ↔ IsCompleteColoring E c := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := h hij
    exact ⟨φ u, φ v, hu, hv, φ.map_rel_iff.mpr huv⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := h hij
    obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact ⟨u, v, hx, hy, φ.map_rel_iff.mp hxy⟩

/-- A digraph `D` admits a complete acyclic `k`-coloring if there exists `c : V → Fin k` that is
both acyclic and complete. -/
def CompleteAcyclicColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, D.IsAcyclicColoring c ∧ IsCompleteColoring D c

/-- Definitional unfolding of `CompleteAcyclicColorable`. -/
lemma completeAcyclicColorable_def (D : Digraph V) (k : ℕ) :
    CompleteAcyclicColorable D k =
      ∃ c : V → Fin k, D.IsAcyclicColoring c ∧ IsCompleteColoring D c := rfl

/-- Logical characterization of `CompleteAcyclicColorable`. -/
@[grind =]
theorem completeAcyclicColorable_iff {D : Digraph V} {k : ℕ} :
    CompleteAcyclicColorable D k ↔
      ∃ c : V → Fin k, D.IsAcyclicColoring c ∧ IsCompleteColoring D c := .rfl

/-- The diachromatic number `dac(D)` of a digraph `D`: the largest `k : ℕ` for which `D` admits a
complete acyclic coloring with `Fin k` (taking `0` when `V` is empty or unbounded). -/
noncomputable def dac (D : Digraph V) : ℕ :=
  sSup {k : ℕ | CompleteAcyclicColorable D k}

/-- Definitional unfolding of `dac`. -/
lemma dac_def (D : Digraph V) : dac D = sSup {k : ℕ | CompleteAcyclicColorable D k} := rfl

/-- A vertex `u` is a `b⁺`-vertex with respect to `c : V → α` in `D` if `u` has an out-neighbor
in every color class `j ≠ c u`. -/
def IsBPlusVertex (D : Digraph V) {α : Type*} (c : V → α) (u : V) : Prop :=
  ∀ ⦃j : α⦄, j ≠ c u → ∃ v : V, c v = j ∧ D.Adj u v

/-- Definitional unfolding of `IsBPlusVertex`. -/
lemma isBPlusVertex_def (D : Digraph V) {α : Type*} (c : V → α) (u : V) :
    IsBPlusVertex D c u = ∀ ⦃j : α⦄, j ≠ c u → ∃ v : V, c v = j ∧ D.Adj u v := rfl

/-- Logical characterization of `IsBPlusVertex`. -/
@[grind =]
theorem isBPlusVertex_iff {D : Digraph V} {α : Type*} {c : V → α} {u : V} :
    IsBPlusVertex D c u ↔ ∀ ⦃j : α⦄, j ≠ c u → ∃ v : V, c v = j ∧ D.Adj u v := .rfl

/-- A vertex `v` is a `b⁻`-vertex with respect to `c : V → α` in `D` if `v` has an in-neighbor
in every color class `j ≠ c v`. -/
def IsBMinusVertex (D : Digraph V) {α : Type*} (c : V → α) (v : V) : Prop :=
  ∀ ⦃j : α⦄, j ≠ c v → ∃ u : V, c u = j ∧ D.Adj u v

/-- Definitional unfolding of `IsBMinusVertex`. -/
lemma isBMinusVertex_def (D : Digraph V) {α : Type*} (c : V → α) (v : V) :
    IsBMinusVertex D c v = ∀ ⦃j : α⦄, j ≠ c v → ∃ u : V, c u = j ∧ D.Adj u v := rfl

/-- Logical characterization of `IsBMinusVertex`. -/
@[grind =]
theorem isBMinusVertex_iff {D : Digraph V} {α : Type*} {c : V → α} {v : V} :
    IsBMinusVertex D c v ↔ ∀ ⦃j : α⦄, j ≠ c v → ∃ u : V, c u = j ∧ D.Adj u v := .rfl

/-- `IsBPlusVertex` in `D.reverse` is equivalent to `IsBMinusVertex` in `D`. -/
@[simp]
theorem isBPlusVertex_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} {u : V} :
    IsBPlusVertex D.reverse c u ↔ IsBMinusVertex D c u := .rfl

/-- `IsBMinusVertex` in `D.reverse` is equivalent to `IsBPlusVertex` in `D`. -/
@[simp]
theorem isBMinusVertex_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} {v : V} :
    IsBMinusVertex D.reverse c v ↔ IsBPlusVertex D c v := .rfl

/-- A coloring `c : V → α` of a digraph `D` is a `b`-coloring if every color class `i : α`
contains both a `b⁺`-vertex and a `b⁻`-vertex. -/
def IsBColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ i : α, (∃ u : V, c u = i ∧ IsBPlusVertex D c u) ∧ (∃ v : V, c v = i ∧ IsBMinusVertex D c v)

/-- Definitional unfolding of `IsBColoring`. -/
lemma isBColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    IsBColoring D c =
      ∀ i : α, (∃ u : V, c u = i ∧ IsBPlusVertex D c u) ∧
        (∃ v : V, c v = i ∧ IsBMinusVertex D c v) := rfl

/-- Logical characterization of `IsBColoring`. -/
@[grind =]
theorem isBColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    IsBColoring D c ↔
      ∀ i : α, (∃ u : V, c u = i ∧ IsBPlusVertex D c u) ∧
        (∃ v : V, c v = i ∧ IsBMinusVertex D c v) := .rfl

/-- Every `b`-coloring of a digraph is a complete coloring. -/
theorem IsBColoring.isCompleteColoring {D : Digraph V} {α : Type*} {c : V → α}
    (hc : IsBColoring D c) : IsCompleteColoring D c := by
  intro i j hij
  obtain ⟨⟨u, rfl, hu⟩, -⟩ := hc i
  obtain ⟨v, hv, huv⟩ := hu hij.symm
  exact ⟨u, v, rfl, hv, huv⟩

/-- Arc reversal preserves and reflects `b`-colorings. -/
@[simp]
theorem isBColoring_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} :
    IsBColoring D.reverse c ↔ IsBColoring D c := by
  refine ⟨fun h i ↦ ⟨(h i).2, (h i).1⟩, fun h i ↦ ⟨(h i).2, (h i).1⟩⟩

/-- Digraph isomorphisms preserve and reflect `b`-colorings. -/
theorem iso_isBColoring_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : Type*}
    {c : W → α} : IsBColoring D (c ∘ φ) ↔ IsBColoring E c := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨⟨u, hu, hup⟩, ⟨v, hv, hvm⟩⟩ := h i
    refine ⟨⟨φ u, hu, fun j hj ↦ ?_⟩, ⟨φ v, hv, fun j hj ↦ ?_⟩⟩
    · obtain ⟨w, hw, huw⟩ := hup hj
      exact ⟨φ w, hw, φ.map_rel_iff.mpr huw⟩
    · obtain ⟨w, hw, hwu⟩ := hvm hj
      exact ⟨φ w, hw, φ.map_rel_iff.mpr hwu⟩
  · obtain ⟨⟨x, hx, hxp⟩, ⟨y, hy, hym⟩⟩ := h i
    obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    refine ⟨⟨u, hx, fun j hj ↦ ?_⟩, ⟨v, hy, fun j hj ↦ ?_⟩⟩
    · obtain ⟨z, hz, hxz⟩ := hxp hj
      obtain ⟨w, rfl⟩ := φ.surjective z
      exact ⟨w, hz, φ.map_rel_iff.mp hxz⟩
    · obtain ⟨z, hz, hzy⟩ := hym hj
      obtain ⟨w, rfl⟩ := φ.surjective z
      exact ⟨w, hz, φ.map_rel_iff.mp hzy⟩

/-- A coloring `c : V → α` is an acyclic `b`-coloring of `D` if it is both acyclic and a
`b`-coloring. -/
def IsAcyclicBColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  D.IsAcyclicColoring c ∧ IsBColoring D c

/-- Definitional unfolding of `IsAcyclicBColoring`. -/
lemma isAcyclicBColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    IsAcyclicBColoring D c = (D.IsAcyclicColoring c ∧ IsBColoring D c) := rfl

/-- Logical characterization of `IsAcyclicBColoring`. -/
@[grind =]
theorem isAcyclicBColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    IsAcyclicBColoring D c ↔ D.IsAcyclicColoring c ∧ IsBColoring D c := .rfl

/-- A digraph `D` is `k`-`b`-colorable if it admits an acyclic `b`-coloring with `Fin k`. -/
def BColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsAcyclicBColoring D c

/-- Definitional unfolding of `BColorable`. -/
lemma bColorable_def (D : Digraph V) (k : ℕ) :
    BColorable D k = ∃ c : V → Fin k, IsAcyclicBColoring D c := rfl

/-- Logical characterization of `BColorable`. -/
@[grind =]
theorem bColorable_iff {D : Digraph V} {k : ℕ} :
    BColorable D k ↔ ∃ c : V → Fin k, IsAcyclicBColoring D c := .rfl

/-- Every `k`-`b`-colorable digraph admits a complete acyclic `k`-coloring. -/
theorem BColorable.completeAcyclicColorable {D : Digraph V} {k : ℕ} (h : BColorable D k) :
    CompleteAcyclicColorable D k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.1, hc.2.isCompleteColoring⟩

/-- The dib-chromatic number `dib(D)` of a digraph `D`: the largest `k : ℕ` for which `D` admits
an acyclic `b`-coloring with `Fin k` (taking `0` when `V` is empty or unbounded). -/
noncomputable def dib (D : Digraph V) : ℕ :=
  sSup {k : ℕ | BColorable D k}

/-- Definitional unfolding of `dib`. -/
lemma dib_def (D : Digraph V) : dib D = sSup {k : ℕ | BColorable D k} := rfl

/-- On an empty vertex type, `BColorable D k ↔ k = 0`. -/
@[simp]
theorem bColorable_of_isEmpty_iff [IsEmpty V] (D : Digraph V) (k : ℕ) :
    BColorable D k ↔ k = 0 := by
  refine ⟨fun ⟨c, _, hb⟩ ↦ ?_, ?_⟩
  · by_contra hk
    obtain ⟨⟨u, _, _⟩, _⟩ := hb ⟨0, Nat.pos_of_ne_zero hk⟩
    exact isEmptyElim u
  · rintro rfl
    exact ⟨isEmptyElim, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- On an empty vertex type, `dib(D) = 0`. -/
@[simp]
theorem dib_of_isEmpty [IsEmpty V] (D : Digraph V) : dib D = 0 := by
  have hset : {k : ℕ | BColorable D k} = {0} := by
    ext k; exact bColorable_of_isEmpty_iff D k
  rw [dib_def, hset, csSup_singleton]

/-- On an empty vertex type, `CompleteAcyclicColorable D k ↔ k ≤ 1`. -/
@[simp]
theorem completeAcyclicColorable_of_isEmpty_iff [IsEmpty V] (D : Digraph V) (k : ℕ) :
    CompleteAcyclicColorable D k ↔ k ≤ 1 := by
  refine ⟨fun ⟨c, _, hc⟩ ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hgt
    obtain ⟨u, _, _, _, _⟩ := hc (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    exact isEmptyElim u
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact ⟨isEmptyElim, fun i ↦ Fin.elim0 i, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    · exact ⟨isEmptyElim, fun _ x ↦ isEmptyElim x.1,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- On an empty vertex type, `dac(D) = 1`. -/
@[simp]
theorem dac_of_isEmpty [IsEmpty V] (D : Digraph V) : dac D = 1 := by
  have hset : {k : ℕ | CompleteAcyclicColorable D k} = {0, 1} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      completeAcyclicColorable_of_isEmpty_iff]
    omega
  rw [dac_def, hset]
  exact (csSup_pair (a := 0) (b := 1)).trans (Nat.zero_max 1)

/-- On a nonempty vertex type, `BColorable D 0` is false. -/
@[simp]
theorem not_bColorable_zero [Nonempty V] (D : Digraph V) : ¬ BColorable D 0 :=
  fun ⟨c, _⟩ ↦ Fin.elim0 (c (Classical.arbitrary V))

/-- On a nonempty vertex type, `CompleteAcyclicColorable D 0` is false. -/
@[simp]
theorem not_completeAcyclicColorable_zero [Nonempty V] (D : Digraph V) :
    ¬ CompleteAcyclicColorable D 0 :=
  fun ⟨c, _⟩ ↦ Fin.elim0 (c (Classical.arbitrary V))

/-- Arc reversal preserves `BColorable`. -/
@[simp]
theorem bColorable_reverse_iff {D : Digraph V} {k : ℕ} :
    BColorable D.reverse k ↔ BColorable D k := by
  simp only [bColorable_iff, isAcyclicBColoring_iff, Digraph.isAcyclicColoring_reverse_iff,
    isBColoring_reverse_iff]

/-- Arc reversal preserves `dib(D)` (`dib(D^{op}) = dib(D)`). -/
@[simp]
theorem dib_reverse (D : Digraph V) : dib D.reverse = dib D := by
  simp only [dib_def, bColorable_reverse_iff]

/-- Arc reversal preserves `CompleteAcyclicColorable`. -/
@[simp]
theorem completeAcyclicColorable_reverse_iff {D : Digraph V} {k : ℕ} :
    CompleteAcyclicColorable D.reverse k ↔ CompleteAcyclicColorable D k := by
  simp only [completeAcyclicColorable_iff, Digraph.isAcyclicColoring_reverse_iff,
    isCompleteColoring_reverse_iff]

/-- Arc reversal preserves `dac(D)`. -/
@[simp]
theorem dac_reverse (D : Digraph V) : dac D.reverse = dac D := by
  simp only [dac_def, completeAcyclicColorable_reverse_iff]

/-- Digraph isomorphisms preserve `BColorable`. -/
theorem iso_bColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    BColorable D k ↔ BColorable E k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, ?_⟩⟩
  · exact ⟨Digraph.Iso.isAcyclicColoring_comp (φ.symm : E.Iso D) hc.1,
      (iso_isBColoring_iff (φ.symm : E.Iso D)).mpr hc.2⟩
  · exact ⟨Digraph.Iso.isAcyclicColoring_comp φ hc.1, (iso_isBColoring_iff φ).mpr hc.2⟩

/-- Digraph isomorphisms preserve `dib`. -/
theorem iso_dib_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : dib D = dib E := by
  simp only [dib_def, iso_bColorable_iff φ]

/-- Digraph isomorphisms preserve `CompleteAcyclicColorable`. -/
theorem iso_completeAcyclicColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ} :
    CompleteAcyclicColorable D k ↔ CompleteAcyclicColorable E k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, ?_⟩⟩
  · exact ⟨Digraph.Iso.isAcyclicColoring_comp (φ.symm : E.Iso D) hc.1,
      (iso_isCompleteColoring_iff (φ.symm : E.Iso D)).mpr hc.2⟩
  · exact ⟨Digraph.Iso.isAcyclicColoring_comp φ hc.1,
      (iso_isCompleteColoring_iff φ).mpr hc.2⟩

/-- Digraph isomorphisms preserve `dac`. -/
theorem iso_dac_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : dac D = dac E := by
  simp only [dac_def, iso_completeAcyclicColorable_iff φ]

/-- In any complete coloring with `k ≥ 2` colors, the coloring map is surjective. -/
theorem IsCompleteColoring.surjective {D : Digraph V} {k : ℕ} (hk : 2 ≤ k) {c : V → Fin k}
    (hc : IsCompleteColoring D c) : Surjective c := by
  intro i
  have hex : ∃ j : Fin k, j ≠ i := by
    by_cases hi : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi (by simp [Fin.ext_iff] at h; exact h.symm)⟩
  obtain ⟨j, hji⟩ := hex
  obtain ⟨u, _, hu, _, _⟩ := hc hji.symm
  exact ⟨u, hu⟩

/-- On a nonempty finite vertex type, `CompleteAcyclicColorable D k` implies `k ≤ Nat.card V`. -/
theorem CompleteAcyclicColorable.le_natCard [Finite V] [Nonempty V] {D : Digraph V} {k : ℕ}
    (h : CompleteAcyclicColorable D k) : k ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · omega
  · exact Fintype.card_pos
  · obtain ⟨c, _, hc⟩ := h
    simpa using Fintype.card_le_of_surjective c (hc.surjective hk2)

/-- On a finite vertex type, `{k | CompleteAcyclicColorable D k}` is bounded above. -/
theorem bddAbove_completeAcyclicColorable [Finite V] (D : Digraph V) :
    BddAbove {k : ℕ | CompleteAcyclicColorable D k} := by
  by_cases hV : IsEmpty V
  · exact ⟨1, fun _ hk ↦ (completeAcyclicColorable_of_isEmpty_iff D _).mp hk⟩
  · rw [not_isEmpty_iff] at hV
    exact ⟨Nat.card V, fun _ hk ↦ hk.le_natCard⟩

/-- On a finite vertex type, `{k | BColorable D k}` is bounded above. -/
theorem bddAbove_bColorable [Finite V] (D : Digraph V) :
    BddAbove {k : ℕ | BColorable D k} := by
  by_cases hV : IsEmpty V
  · exact ⟨0, fun _ hk ↦ by rw [(bColorable_of_isEmpty_iff D _).mp hk]⟩
  · rw [not_isEmpty_iff] at hV
    exact ⟨Nat.card V, fun _ hk ↦ hk.completeAcyclicColorable.le_natCard⟩

/-- On a finite vertex type, `dib(D) ≤ Nat.card V`. -/
theorem dib_le_natCard [Finite V] (D : Digraph V) : dib D ≤ Nat.card V := by
  by_cases hV : IsEmpty V
  · simp
  · rw [not_isEmpty_iff] at hV
    by_cases hne : {k : ℕ | BColorable D k}.Nonempty
    · exact csSup_le hne fun _ hk ↦ hk.completeAcyclicColorable.le_natCard
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [dib_def, hne]

/-- On a nonempty finite vertex type, `dac(D) ≤ Nat.card V`. -/
theorem dac_le_natCard [Finite V] [Nonempty V] (D : Digraph V) : dac D ≤ Nat.card V := by
  by_cases hne : {k : ℕ | CompleteAcyclicColorable D k}.Nonempty
  · exact csSup_le hne fun _ hk ↦ hk.le_natCard
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dac_def, hne]

end Definitions

/-! ### 2. Greedy Reduction and Equation (1): `dc(D) ≤ dib(D) ≤ dac(D)` -/

section GreedyReductionAndEq1

variable {V : Type*}

/-- If `D` is acyclic on `A` and on `B`, and no arc goes from `B` to `A`, then `D` is acyclic on
`A ∪ B`. -/
private theorem isAcyclic_union_of_no_arc_right_left {D : Digraph V} {A B : Set V}
    (hA : (D.induce A).IsAcyclic) (hB : (D.induce B).IsAcyclic)
    (hno : ∀ ⦃b : V⦄, b ∈ B → ∀ ⦃a : V⦄, a ∈ A → ¬ D.Adj b a) :
    (D.induce (A ∪ B)).IsAcyclic := by
  have hstayB : ∀ {x y : ↥(A ∪ B)}, TransGen (D.induce (A ∪ B)).Adj x y →
      x.1 ∈ B \ A → y.1 ∈ B \ A := by
    intro x y hxy
    induction hxy with
    | @single b hadj =>
      intro hx
      have hadjD : D.Adj x.1 b.1 := (@Digraph.induce_adj V D (A ∪ B) x b).mp hadj
      have hbA : b.1 ∉ A := fun hbA ↦ hno hx.1 hbA hadjD
      exact ⟨b.2.resolve_left hbA, hbA⟩
    | @tail u w _ huw ih =>
      intro hx
      have hu := ih hx
      have hadjD : D.Adj u.1 w.1 := (@Digraph.induce_adj V D (A ∪ B) u w).mp huw
      have hwA : w.1 ∉ A := fun hwA ↦ hno hu.1 hwA hadjD
      exact ⟨w.2.resolve_left hwA, hwA⟩
  have hliftB : ∀ {x y : ↥(A ∪ B)} (hxy : TransGen (D.induce (A ∪ B)).Adj x y)
      (hx : x.1 ∈ B \ A),
      TransGen (D.induce B).Adj ⟨x.1, hx.1⟩ ⟨y.1, (hstayB hxy hx).1⟩ := by
    intro x y hxy
    induction hxy with
    | @single b hadj =>
      intro hx
      exact .single ((@Digraph.induce_adj V D B ⟨x.1, hx.1⟩
        ⟨b.1, (hstayB (.single hadj) hx).1⟩).mpr ((@Digraph.induce_adj V D (A ∪ B) x b).mp hadj))
    | @tail u w hxu huw ih =>
      intro hx
      exact (ih hx).tail ((@Digraph.induce_adj V D B ⟨u.1, (hstayB hxu hx).1⟩
        ⟨w.1, (hstayB (hxu.tail huw) hx).1⟩).mpr ((@Digraph.induce_adj V D (A ∪ B) u w).mp huw))
  have hliftA : ∀ {x y : ↥(A ∪ B)}, TransGen (D.induce (A ∪ B)).Adj x y →
      (hx : x.1 ∈ A) → (hy : y.1 ∈ A) →
      TransGen (D.induce A).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y hxy
    induction hxy with
    | @single b hadj =>
      intro hx hb
      exact .single ((@Digraph.induce_adj V D A ⟨x.1, hx⟩ ⟨b.1, hb⟩).mpr
        ((@Digraph.induce_adj V D (A ∪ B) x b).mp hadj))
    | @tail u w _ huw ih =>
      intro hx hw
      have hu : u.1 ∈ A := by
        by_contra huA
        have huB : u.1 ∈ B \ A := ⟨u.2.resolve_left huA, huA⟩
        exact (hstayB (.single huw) huB).2 hw
      exact (ih hx hu).tail
        ((@Digraph.induce_adj V D A ⟨u.1, hu⟩ ⟨w.1, hw⟩).mpr
          ((@Digraph.induce_adj V D (A ∪ B) u w).mp huw))
  intro x hxx
  by_cases hxA : x.1 ∈ A
  · exact hA ⟨x.1, hxA⟩ (hliftA hxx hxA hxA)
  · have hxB : x.1 ∈ B \ A := ⟨x.2.resolve_left hxA, hxA⟩
    exact hB ⟨x.1, hxB.1⟩ (hliftB hxx hxB)

/-- Equivalence between `{j : Fin k // j ≠ i₀}` and `Fin (k - 1)`. -/
private def finDropEquiv {k : ℕ} (i₀ : Fin k) : {j : Fin k // j ≠ i₀} ≃ Fin (k - 1) where
  toFun j :=
    if hlt : j.1.1 < i₀.1 then ⟨j.1.1, by omega⟩
    else ⟨j.1.1 - 1, by have := j.1.2; have := Fin.ext_iff.not.mp j.2; omega⟩
  invFun r :=
    if hlt : r.1 < i₀.1 then
      ⟨⟨r.1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    else
      ⟨⟨r.1 + 1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
  left_inv j := by
    ext
    have hne : j.1.1 ≠ i₀.1 := Fin.ext_iff.not.mp j.2
    by_cases hlt : j.1.1 < i₀.1
    · simp [hlt]
    · simp only [hlt, dite_false]
      have hlt' : ¬ (j.1.1 - 1 < i₀.1) := by omega
      simp only [hlt', dite_false]
      omega
  right_inv r := by
    ext
    by_cases hlt : r.1 < i₀.1
    · simp [hlt]
    · simp only [hlt, dite_false]
      have hlt' : ¬ (r.1 + 1 < i₀.1) := by omega
      simp only [hlt', dite_false]
      omega

/-- One step of greedy `b⁺`-color elimination: if color `i₀ : Fin k` has no `b⁺`-vertex in `c`,
recoloring each vertex of color `i₀` to an absent out-color yields an acyclic `(k - 1)`-coloring
preserving all other color classes up to a bijection `e : {j : Fin k // j ≠ i₀} ≃ Fin (k - 1)`. -/
theorem exists_isAcyclicColoring_pred_of_not_bPlus [Nonempty V] {D : Digraph V} {k : ℕ}
    {c : V → Fin k} (hc : D.IsAcyclicColoring c) {i₀ : Fin k}
    (hno : ¬ ∃ u : V, c u = i₀ ∧ IsBPlusVertex D c u) :
    ∃ (e : {j : Fin k // j ≠ i₀} ≃ Fin (k - 1)) (c' : V → Fin (k - 1)),
      D.IsAcyclicColoring c' ∧ ∀ (v : V) (hv : c v ≠ i₀), c' v = e ⟨c v, hv⟩ := by
  classical
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by have := i₀.pos; omega
    subst hk1
    obtain ⟨u₀⟩ := ‹Nonempty V›
    refine hno ⟨u₀, Subsingleton.elim _ _, fun j hj ↦ ?_⟩
    exact absurd (Subsingleton.elim j (c u₀)) hj
  have hmiss : ∀ u : {u : V // c u = i₀},
      ∃ j : {j : Fin k // j ≠ i₀}, ∀ v : V, c v = j.1 → ¬ D.Adj u.1 v := by
    rintro ⟨u, hu⟩
    have hnb : ¬ IsBPlusVertex D c u := fun hb ↦ hno ⟨u, hu, hb⟩
    unfold IsBPlusVertex at hnb
    push Not at hnb
    obtain ⟨j, hjne, hall⟩ := hnb
    exact ⟨⟨j, hu ▸ hjne⟩, fun v hv hadj ↦ hall v hv hadj⟩
  let nextOf : {u : V // c u = i₀} → {j : Fin k // j ≠ i₀} := fun u ↦ (hmiss u).choose
  let e := finDropEquiv i₀
  let nextCol : V → Fin (k - 1) := fun u ↦
    if hu : c u = i₀ then e (nextOf ⟨u, hu⟩) else e ⟨c u, hu⟩
  refine ⟨e, nextCol, fun r ↦ ?_, fun v hv ↦ ?_⟩
  · let j := e.symm r
    let B : Set V := {u : V | ∃ (hu : c u = i₀), nextOf ⟨u, hu⟩ = j}
    have hpre : nextCol ⁻¹' {r} = (c ⁻¹' {j.1}) ∪ B := by
      ext u
      change nextCol u = r ↔ c u = j.1 ∨ ∃ (hu : c u = i₀), nextOf ⟨u, hu⟩ = j
      by_cases hu : c u = i₀
      · dsimp only [nextCol]
        rw [dite_eq_left hu]
        refine ⟨fun hr ↦ Or.inr ⟨hu, e.injective (hr.trans (e.apply_symm_apply r).symm)⟩, ?_⟩
        rintro (huj | ⟨_, hchoose⟩)
        · exact absurd (hu.symm.trans huj) j.2.symm
        · exact (congrArg e hchoose).trans (e.apply_symm_apply r)
      · dsimp only [nextCol]
        rw [dite_eq_right hu]
        refine ⟨fun hr ↦ Or.inl (congrArg Subtype.val
          (e.injective (hr.trans (e.apply_symm_apply r).symm))), ?_⟩
        rintro (huj | ⟨hu', _⟩)
        · exact (congrArg e (Subtype.ext huj : (⟨c u, hu⟩ : {x : Fin k // x ≠ i₀}) = j)).trans
            (e.apply_symm_apply r)
        · exact absurd hu' hu
    rw [hpre]
    refine isAcyclic_union_of_no_arc_right_left (hc j.1) ?_ ?_
    · let f : B → (c ⁻¹' {i₀}) := fun x ↦ ⟨x.1, x.2.1⟩
      let φ : (D.induce B).Hom (D.induce (c ⁻¹' {i₀})) :=
        ⟨f, fun {x y} h ↦ (@Digraph.induce_adj V D (c ⁻¹' {i₀}) (f x) (f y)).mpr
          ((@Digraph.induce_adj V D B x y).mp h)⟩
      exact φ.isAcyclic_of_codomain (hc i₀)
    · rintro b ⟨hu, hchoose⟩ a ha hadj
      have hspec := (hmiss ⟨b, hu⟩).choose_spec a
      have ha' : c a = (nextOf ⟨b, hu⟩).1 := ha.trans (congrArg Subtype.val hchoose).symm
      exact hspec ha' hadj
  · dsimp only [nextCol]
    rw [dite_eq_right hv]

/-- Every acyclic `k`-coloring on a nonempty vertex type reduces to an acyclic `b`-coloring
with at most `k` colors. -/
theorem exists_bColorable_le_of_acyclic [Nonempty V] {D : Digraph V} :
    ∀ {k : ℕ}, D.AcyclicColorable k → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ BColorable D m := by
  intro k
  induction k using Nat.strong_induction_on generalizing D with
  | ind k ih =>
    rintro ⟨c, hc⟩
    have hk1 : 1 ≤ k := (c (Classical.arbitrary V)).pos
    by_cases hb : IsBColoring D c
    · exact ⟨k, hk1, le_rfl, c, hc, hb⟩
    · unfold IsBColoring at hb
      push Not at hb
      obtain ⟨i₀, hi₀⟩ := hb
      by_cases hplus : ¬ ∃ u : V, c u = i₀ ∧ IsBPlusVertex D c u
      · obtain ⟨_, c', hc', _⟩ := exists_isAcyclicColoring_pred_of_not_bPlus hc hplus
        obtain ⟨m, hm1, hmk, hbm⟩ := ih (k - 1) (Nat.sub_lt hk1 Nat.one_pos) ⟨c', hc'⟩
        exact ⟨m, hm1, by omega, hbm⟩
      · push Not at hplus
        obtain ⟨u₀, hu₀, hup⟩ := hplus
        have hminus : ¬ ∃ v : V, c v = i₀ ∧ IsBMinusVertex D c v :=
          fun ⟨v, hv, hvm⟩ ↦ hi₀ ⟨u₀, hu₀, hup⟩ v hv hvm
        have hcrev : D.reverse.IsAcyclicColoring c :=
          Digraph.isAcyclicColoring_reverse_iff.mpr hc
        obtain ⟨_, c', hc', _⟩ :=
          exists_isAcyclicColoring_pred_of_not_bPlus (D := D.reverse) hcrev hminus
        obtain ⟨m, hm1, hmk, hbm⟩ :=
          ih (k - 1) (Nat.sub_lt hk1 Nat.one_pos) (D := D.reverse) ⟨c', hc'⟩
        exact ⟨m, hm1, by omega, bColorable_reverse_iff.mp hbm⟩

/-- **Existence of acyclic $b$-colorings**: every finite loopless digraph admits an acyclic
`b`-coloring (`{k | BColorable D k}` is nonempty). -/
theorem exists_bColorable [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ k : ℕ, BColorable D k := by
  by_cases hV : IsEmpty V
  · exact ⟨0, (bColorable_of_isEmpty_iff D 0).mpr rfl⟩
  · rw [not_isEmpty_iff] at hV
    obtain ⟨m, _, _, hbm⟩ :=
      exists_bColorable_le_of_acyclic (Digraph.acyclicColorable_of_finite hD)
    exact ⟨m, hbm⟩

/-- **Equation (1), lower bound (`\label{eq1}`)**: `dc(D) ≤ dib(D)` for every finite loopless
digraph `D`. -/
theorem chromaticNumber_le_dib [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ dib D := by
  by_cases hV : IsEmpty V
  · simp
  · rw [not_isEmpty_iff] at hV
    have hne : {k : ℕ | BColorable D k}.Nonempty := exists_bColorable hD
    obtain ⟨c, hc⟩ := Nat.sSup_mem hne (bddAbove_bColorable D)
    exact (D.chromaticNumber_le_iff_acyclicColorable hD).mpr ⟨c, hc.1⟩

/-- **Equation (1), upper bound (`\label{eq1}`)**: `dib(D) ≤ dac(D)` for every finite digraph `D`.
-/
theorem dib_le_dac [Finite V] (D : Digraph V) : dib D ≤ dac D := by
  by_cases hne : {k : ℕ | BColorable D k}.Nonempty
  · refine csSup_le hne fun k hk ↦ ?_
    exact le_csSup (bddAbove_completeAcyclicColorable D) hk.completeAcyclicColorable
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dib_def, hne]

/-- **Equation (1) (`\label{eq1}`)**: `dc(D) ≤ dib(D) ≤ dac(D)` for every finite loopless digraph
`D`. -/
theorem chromaticNumber_le_dib_le_dac [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ dib D ∧ dib D ≤ dac D :=
  ⟨chromaticNumber_le_dib hD, dib_le_dac D⟩

end GreedyReductionAndEq1

/-! ### 3. Maximum Semidegree Bound: Equation (2) (`dib(D) ≤ Δ(D) + 1`) -/

section DegreeBoundEq2

variable {V : Type*}

/-- Maximum out-degree `Δ⁺(D)` of a finite digraph `D` (taking `0` when `V` is empty). -/
noncomputable def maxOutDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.outDegree

/-- Definitional unfolding of `maxOutDegree`. -/
lemma maxOutDegree_def [Fintype V] (D : Digraph V) :
    maxOutDegree D = Finset.univ.sup D.outDegree := rfl

/-- Maximum in-degree `Δ⁻(D)` of a finite digraph `D` (taking `0` when `V` is empty). -/
noncomputable def maxInDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.inDegree

/-- Definitional unfolding of `maxInDegree`. -/
lemma maxInDegree_def [Fintype V] (D : Digraph V) :
    maxInDegree D = Finset.univ.sup D.inDegree := rfl

/-- Minimum of maximum out-degree and maximum in-degree `Δ(D) = min {Δ⁺(D), Δ⁻(D)}`. -/
noncomputable def minMaxDegree [Fintype V] (D : Digraph V) : ℕ :=
  min (maxOutDegree D) (maxInDegree D)

/-- Definitional unfolding of `minMaxDegree`. -/
lemma minMaxDegree_def [Fintype V] (D : Digraph V) :
    minMaxDegree D = min (maxOutDegree D) (maxInDegree D) := rfl

/-- Every vertex's out-degree is at most `maxOutDegree D`. -/
theorem outDegree_le_maxOutDegree [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ maxOutDegree D :=
  Finset.le_sup (Finset.mem_univ v)

/-- Every vertex's in-degree is at most `maxInDegree D`. -/
theorem inDegree_le_maxInDegree [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v ≤ maxInDegree D :=
  Finset.le_sup (Finset.mem_univ v)

/-- Reversing all arcs swaps `maxOutDegree` and `maxInDegree`. -/
@[simp]
theorem maxOutDegree_reverse [Fintype V] (D : Digraph V) :
    maxOutDegree D.reverse = maxInDegree D := by
  simp only [maxOutDegree_def, maxInDegree_def]
  exact Finset.sup_congr rfl fun v _ ↦ Digraph.outDegree_reverse D v

/-- Reversing all arcs swaps `maxInDegree` and `maxOutDegree`. -/
@[simp]
theorem maxInDegree_reverse [Fintype V] (D : Digraph V) :
    maxInDegree D.reverse = maxOutDegree D := by
  simp only [maxOutDegree_def, maxInDegree_def]
  exact Finset.sup_congr rfl fun v _ ↦ Digraph.inDegree_reverse D v

/-- Reversing all arcs preserves `minMaxDegree`. -/
@[simp]
theorem minMaxDegree_reverse [Fintype V] (D : Digraph V) :
    minMaxDegree D.reverse = minMaxDegree D := by
  simp [minMaxDegree_def, min_comm]

/-- A `b⁺`-vertex in a `k`-coloring has out-degree at least `k - 1`. -/
theorem IsBPlusVertex.sub_one_le_outDegree [Fintype V] {D : Digraph V} {k : ℕ} {c : V → Fin k}
    {u : V} (hu : IsBPlusVertex D c u) : k - 1 ≤ D.outDegree u := by
  classical
  let witness : {j : Fin k // j ≠ c u} → V := fun j ↦ (hu j.2).choose
  have hsub : (Finset.univ.image witness : Set V) ⊆ D.outNeighborSet u := by
    rintro v hv
    rw [Finset.coe_image, Set.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    rw [Digraph.mem_outNeighborSet_iff]
    exact (hu j.2).choose_spec.2
  have hinj : Injective witness := by
    intro j₁ j₂ heq
    ext
    have h1 := (hu j₁.2).choose_spec.1
    have h2 := (hu j₂.2).choose_spec.1
    calc
      (j₁.1 : ℕ) = (c (witness j₁)).1 := by rw [h1]
      _ = (c (witness j₂)).1 := by rw [heq]
      _ = (j₂.1 : ℕ) := by rw [h2]
  have hcard1 : (Finset.univ.image witness).card = k - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin]
    simp
  calc
    k - 1 = (Finset.univ.image witness).card := hcard1.symm
    _ = ((Finset.univ.image witness : Set V)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (D.outNeighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = D.outDegree u := (Digraph.outDegree_def D u).symm

/-- A `b⁻`-vertex in a `k`-coloring has in-degree at least `k - 1`. -/
theorem IsBMinusVertex.sub_one_le_inDegree [Fintype V] {D : Digraph V} {k : ℕ} {c : V → Fin k}
    {v : V} (hv : IsBMinusVertex D c v) : k - 1 ≤ D.inDegree v := by
  have h := IsBPlusVertex.sub_one_le_outDegree (D := D.reverse) (isBPlusVertex_reverse_iff.mpr hv)
  rwa [Digraph.outDegree_reverse] at h

/-- Any `k`-`b`-colorable finite digraph satisfies `k ≤ Δ(D) + 1`. -/
theorem BColorable.le_minMaxDegree_add_one [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : BColorable D k) : k ≤ minMaxDegree D + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le _
  · obtain ⟨c, _, hb⟩ := hk
    let i₀ : Fin k := ⟨0, hkpos⟩
    obtain ⟨⟨u, _, hup⟩, ⟨v, _, hvm⟩⟩ := hb i₀
    have h1 : k - 1 ≤ maxOutDegree D :=
      (hup.sub_one_le_outDegree).trans (outDegree_le_maxOutDegree D u)
    have h2 : k - 1 ≤ maxInDegree D :=
      (hvm.sub_one_le_inDegree).trans (inDegree_le_maxInDegree D v)
    rw [minMaxDegree_def]
    omega

/-- **Equation (2) (`\label{eq2}`)**: `dib(D) ≤ Δ(D) + 1` for every finite digraph `D`. -/
theorem dib_le_minMaxDegree_add_one [Fintype V] (D : Digraph V) :
    dib D ≤ minMaxDegree D + 1 := by
  by_cases hne : {k : ℕ | BColorable D k}.Nonempty
  · exact csSup_le hne fun _ hk ↦ hk.le_minMaxDegree_add_one
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [dib_def, hne]

end DegreeBoundEq2

/-! ### 4. Symmetric Digraphs (`dib(G.toDigraph) = b(G)`) and Complete Digraphs (`dib(K_n) = n`) -/

section SymmetricDigraphs

variable {V : Type*}

/-- A proper `b`-coloring of a simple graph `G`: each color class is independent and contains a
vertex adjacent to at least one vertex in every other color class. -/
def SimpleGraph.IsBColoring (G : SimpleGraph V) {α : Type*} (c : V → α) : Prop :=
  (∀ ⦃u v : V⦄, c u = c v → ¬ G.Adj u v) ∧
    ∀ i : α, ∃ u : V, c u = i ∧ ∀ ⦃j : α⦄, j ≠ i → ∃ v : V, c v = j ∧ G.Adj u v

/-- The `b`-chromatic number `b(G)` of a simple graph `G`: the largest `k : ℕ` for which `G`
admits a proper `b`-coloring with `Fin k`. -/
noncomputable def SimpleGraph.bChromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ c : V → Fin k, SimpleGraph.IsBColoring G c}

/-- An acyclic coloring of the bidirected digraph `G.toDigraph` is equivalent to a proper coloring
of the simple graph `G`. -/
theorem isAcyclicColoring_toDigraph_iff (G : SimpleGraph V) {α : Type*} (c : V → α) :
    G.toDigraph.IsAcyclicColoring c ↔ ∀ ⦃u v : V⦄, c u = c v → ¬ G.Adj u v := by
  constructor
  · intro hacyc u v huv hadj
    have hvmem : v ∈ c ⁻¹' {c u} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr huv.symm)
    have h2 : TransGen (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨u, rfl⟩ := by
      have hadj1 : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, hvmem⟩ :=
        (@Digraph.induce_adj V G.toDigraph (c ⁻¹' {c u}) ⟨u, rfl⟩ ⟨v, hvmem⟩).mpr
          ((SimpleGraph.toDigraph_adj G u v).mpr hadj)
      have hadj2 : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨v, hvmem⟩ ⟨u, rfl⟩ :=
        (@Digraph.induce_adj V G.toDigraph (c ⁻¹' {c u}) ⟨v, hvmem⟩ ⟨u, rfl⟩).mpr
          ((SimpleGraph.toDigraph_adj G v u).mpr hadj.symm)
      exact (TransGen.single hadj1).tail hadj2
    exact hacyc (c u) ⟨u, rfl⟩ h2
  · intro hprop a x hxx
    obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hadj : G.Adj x.1 y.1 :=
      (SimpleGraph.toDigraph_adj G x.1 y.1).mp (Digraph.induce_adj.mp hxy)
    exact hprop (x.2.trans y.2.symm) hadj

/-- **Symmetric digraph equivalence (Section 1, line 74)**: `dib(G.toDigraph) = b(G)` for every
simple graph `G`. -/
theorem dib_toDigraph_eq_bChromaticNumber (G : SimpleGraph V) :
    dib G.toDigraph = SimpleGraph.bChromaticNumber G := by
  have hset : {k : ℕ | BColorable G.toDigraph k} =
      {k : ℕ | ∃ c : V → Fin k, SimpleGraph.IsBColoring G c} := by
    ext k
    simp only [Set.mem_ofPred_eq, bColorable_iff, isAcyclicBColoring_iff,
      isAcyclicColoring_toDigraph_iff, isBColoring_iff, isBPlusVertex_iff, isBMinusVertex_iff,
      SimpleGraph.toDigraph_adj, SimpleGraph.IsBColoring]
    refine ⟨fun ⟨c, hprop, hb⟩ ↦ ⟨c, hprop, fun i ↦ ?_⟩,
      fun ⟨c, hprop, hb⟩ ↦ ⟨c, hprop, fun i ↦ ?_⟩⟩
    · obtain ⟨⟨u, rfl, hup⟩, -⟩ := hb i
      exact ⟨u, rfl, fun j hj ↦ hup hj⟩
    · obtain ⟨u, rfl, hu⟩ := hb i
      refine ⟨⟨u, rfl, fun j hj ↦ hu hj⟩, ⟨u, rfl, fun j hj ↦ ?_⟩⟩
      obtain ⟨v, hv, huv⟩ := hu hj
      exact ⟨v, hv, huv.symm⟩
  rw [dib_def, SimpleGraph.bChromaticNumber, hset]

/-- **Complete symmetric digraph $K_n$ (Section 1, line 76)**:
`dib((⊤ : SimpleGraph (Fin n)).toDigraph) = n`. -/
theorem dib_completeSymmetric_eq (n : ℕ) :
    dib (⊤ : SimpleGraph (Fin n)).toDigraph = n := by
  apply le_antisymm
  · simpa using dib_le_natCard (⊤ : SimpleGraph (Fin n)).toDigraph
  · refine le_csSup (bddAbove_bColorable _) ⟨id, ?_, fun i ↦ ?_⟩
    · rw [isAcyclicColoring_toDigraph_iff]
      intro u v huv hadj
      exact hadj huv
    · refine ⟨⟨i, rfl, fun j hj ↦ ⟨j, rfl, hj.symm⟩⟩, ⟨i, rfl, fun j hj ↦ ⟨j, rfl, hj⟩⟩⟩

end SymmetricDigraphs

/-! ### 5. Counterexample to Equation (3) (`dib(H) ≤ dib(D)` for Induced Subdigraphs) -/

section Equation3Counterexample

/-- Adjacency predicate for the 8-vertex bipartite graph `K_{4,4} - M_3` on `Fin 8`. -/
def irvingManloveAdj (u v : Fin 8) : Prop :=
  (u.1 < 3 ∧ 4 ≤ v.1 ∧ v.1 < 7 ∧ u.1 + 4 ≠ v.1) ∨
  (v.1 < 3 ∧ 4 ≤ u.1 ∧ u.1 < 7 ∧ v.1 + 4 ≠ u.1) ∨
  (u.1 = 3 ∧ 4 ≤ v.1) ∨
  (v.1 = 3 ∧ 4 ≤ u.1) ∨
  (u.1 = 7 ∧ v.1 < 4) ∨
  (v.1 = 7 ∧ u.1 < 4)

instance instDecidableRelIrvingManloveAdj : DecidableRel irvingManloveAdj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- The 8-vertex bipartite graph `K_{4,4} - M_3` on `Fin 8` (parts `{0, 1, 2, 3}` and
`{4, 5, 6, 7}`, with edges `{i, 4 + j}` for `i, j < 3` with `i ≠ j`, plus `3` joined to
`{4, 5, 6, 7}` and `7` joined to `{0, 1, 2, 3}`). -/
def irvingManloveGraph : SimpleGraph (Fin 8) where
  Adj := irvingManloveAdj
  symm := ⟨fun _ _ h ↦ by unfold irvingManloveAdj at h ⊢; omega⟩
  loopless := ⟨fun _ h ↦ by unfold irvingManloveAdj at h; omega⟩

/-- The symmetric loopless digraph on `Fin 8` associated to `irvingManloveGraph`. -/
def irvingManloveDigraph : Digraph (Fin 8) := irvingManloveGraph.toDigraph

/-- The 6-vertex induced subdigraph of `irvingManloveDigraph` on `{0, 1, 2, 4, 5, 6}`, which is
isomorphic to the bidirected 6-cycle `C_6`. -/
def irvingManloveSubdigraph : Digraph ({x : Fin 8 | x.1 ≠ 3 ∧ x.1 ≠ 7}) :=
  irvingManloveDigraph.induce {x : Fin 8 | x.1 ≠ 3 ∧ x.1 ≠ 7}

/-- `irvingManloveDigraph` is loopless. -/
theorem isLoopless_irvingManloveDigraph : irvingManloveDigraph.IsLoopless :=
  SimpleGraph.isLoopless_toDigraph irvingManloveGraph

/-- `irvingManloveDigraph` is symmetric. -/
theorem isSymmetric_irvingManloveDigraph : irvingManloveDigraph.IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph irvingManloveGraph

private lemma irvingManloveDigraph_adj_iff (u v : Fin 8) :
    irvingManloveDigraph.Adj u v ↔ irvingManloveAdj u v :=
  SimpleGraph.toDigraph_adj irvingManloveGraph u v

/-- The 6-vertex induced subdigraph `irvingManloveSubdigraph` has `dib = 3` (since `C_6` admits a
proper `3`-`b`-coloring pairing opposite cycle vertices `{0, 4}`, `{1, 5}`, `{2, 6}`). -/
theorem three_le_dib_irvingManloveSubdigraph : 3 ≤ dib irvingManloveSubdigraph := by
  let S := {x : Fin 8 | x.1 ≠ 3 ∧ x.1 ≠ 7}
  let c : S → Fin 3 := fun x ↦ ⟨x.1.1 % 4, by have := x.1.2; have := x.2.1; have := x.2.2; omega⟩
  refine le_csSup (bddAbove_bColorable irvingManloveSubdigraph) ⟨c, fun a x hxx ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hsub : irvingManloveSubdigraph.Adj x.1 y.1 :=
      (@Digraph.induce_adj _ irvingManloveSubdigraph (c ⁻¹' {a}) x y).mp hxy
    have hadj : irvingManloveAdj x.1.1 y.1.1 :=
      (irvingManloveDigraph_adj_iff x.1.1 y.1.1).mp
        ((@Digraph.induce_adj _ irvingManloveDigraph S x.1 y.1).mp hsub)
    have hcol : x.1.1.1 % 4 = y.1.1.1 % 4 := by
      have h1 : x.1.1.1 % 4 = a.1 := congrArg Fin.val x.2
      have h2 : y.1.1.1 % 4 = a.1 := congrArg Fin.val y.2
      omega
    have hxlt : x.1.1.1 < 8 := x.1.1.2
    have hylt : y.1.1.1 < 8 := y.1.1.2
    have hx3 : x.1.1.1 ≠ 3 := x.1.2.1
    have hx7 : x.1.1.1 ≠ 7 := x.1.2.2
    have hy3 : y.1.1.1 ≠ 3 := y.1.2.1
    have hy7 : y.1.1.1 ≠ 7 := y.1.2.2
    unfold irvingManloveAdj at hadj
    omega
  · fin_cases i <;> dsimp only
    · let u0 : S := ⟨0, by decide⟩
      let v5 : S := ⟨5, by decide⟩
      let v6 : S := ⟨6, by decide⟩
      refine ⟨⟨u0, by decide, fun j hj ↦ ?_⟩, ⟨u0, by decide, fun j hj ↦ ?_⟩⟩
      · fin_cases j <;> dsimp only
        · exact absurd rfl hj
        · exact ⟨v5, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S u0 v5).mpr
            ((irvingManloveDigraph_adj_iff 0 5).mpr (by decide))⟩
        · exact ⟨v6, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S u0 v6).mpr
            ((irvingManloveDigraph_adj_iff 0 6).mpr (by decide))⟩
      · fin_cases j <;> dsimp only
        · exact absurd rfl hj
        · exact ⟨v5, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S v5 u0).mpr
            ((irvingManloveDigraph_adj_iff 5 0).mpr (by decide))⟩
        · exact ⟨v6, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S v6 u0).mpr
            ((irvingManloveDigraph_adj_iff 6 0).mpr (by decide))⟩
    · let u1 : S := ⟨1, by decide⟩
      let v4 : S := ⟨4, by decide⟩
      let v6 : S := ⟨6, by decide⟩
      refine ⟨⟨u1, by decide, fun j hj ↦ ?_⟩, ⟨u1, by decide, fun j hj ↦ ?_⟩⟩
      · fin_cases j <;> dsimp only
        · exact ⟨v4, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S u1 v4).mpr
            ((irvingManloveDigraph_adj_iff 1 4).mpr (by decide))⟩
        · exact absurd rfl hj
        · exact ⟨v6, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S u1 v6).mpr
            ((irvingManloveDigraph_adj_iff 1 6).mpr (by decide))⟩
      · fin_cases j <;> dsimp only
        · exact ⟨v4, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S v4 u1).mpr
            ((irvingManloveDigraph_adj_iff 4 1).mpr (by decide))⟩
        · exact absurd rfl hj
        · exact ⟨v6, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S v6 u1).mpr
            ((irvingManloveDigraph_adj_iff 6 1).mpr (by decide))⟩
    · let u2 : S := ⟨2, by decide⟩
      let v4 : S := ⟨4, by decide⟩
      let v5 : S := ⟨5, by decide⟩
      refine ⟨⟨u2, by decide, fun j hj ↦ ?_⟩, ⟨u2, by decide, fun j hj ↦ ?_⟩⟩
      · fin_cases j <;> dsimp only
        · exact ⟨v4, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S u2 v4).mpr
            ((irvingManloveDigraph_adj_iff 2 4).mpr (by decide))⟩
        · exact ⟨v5, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S u2 v5).mpr
            ((irvingManloveDigraph_adj_iff 2 5).mpr (by decide))⟩
        · exact absurd rfl hj
      · fin_cases j <;> dsimp only
        · exact ⟨v4, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S v4 u2).mpr
            ((irvingManloveDigraph_adj_iff 4 2).mpr (by decide))⟩
        · exact ⟨v5, by decide, (@Digraph.induce_adj _ irvingManloveDigraph S v5 u2).mpr
            ((irvingManloveDigraph_adj_iff 5 2).mpr (by decide))⟩
        · exact absurd rfl hj

/-- `dib irvingManloveSubdigraph = 3`. -/
theorem dib_irvingManloveSubdigraph : dib irvingManloveSubdigraph = 3 := by
  classical
  refine le_antisymm ?_ three_le_dib_irvingManloveSubdigraph
  have hbound : ∀ x : {x : Fin 8 | x.1 ≠ 3 ∧ x.1 ≠ 7},
      (Finset.univ.filter fun y : {x : Fin 8 | x.1 ≠ 3 ∧ x.1 ≠ 7} ↦
        irvingManloveAdj x.1 y.1).card ≤ 2 := by decide
  have hdeg : minMaxDegree irvingManloveSubdigraph ≤ 2 := by
    rw [minMaxDegree_def]
    refine (min_le_left _ _).trans ?_
    rw [maxOutDegree_def, Finset.sup_le_iff]
    intro x _
    rw [Digraph.outDegree_eq_card_filter]
    refine le_trans (Finset.card_le_card (t := Finset.univ.filter fun y ↦
        irvingManloveAdj x.1 y.1) ?_) (hbound x)
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (irvingManloveDigraph_adj_iff x.1 y.1).mp
      ((@Digraph.induce_adj _ irvingManloveDigraph _ x y).mp hy)
  exact (dib_le_minMaxDegree_add_one irvingManloveSubdigraph).trans (by omega)

/-- `irvingManloveDigraph` is `2`-`b`-colorable by coloring `{0, 1, 2, 3}` with `0` and
`{4, 5, 6, 7}` with `1`. -/
private theorem bColorable_irvingManloveDigraph_two : BColorable irvingManloveDigraph 2 := by
  let c : Fin 8 → Fin 2 := fun x ↦ if x.1 < 4 then 0 else 1
  refine ⟨c, ?_, fun i ↦ ?_⟩
  · change irvingManloveGraph.toDigraph.IsAcyclicColoring c
    rw [isAcyclicColoring_toDigraph_iff]
    intro u v huv hadj
    simp only [c, Fin.ext_iff] at huv
    change irvingManloveAdj u v at hadj
    unfold irvingManloveAdj at hadj
    split_ifs at huv with hu hv <;> omega
  · fin_cases i
    · refine ⟨⟨3, rfl, fun j hj ↦ ?_⟩, ⟨3, rfl, fun j hj ↦ ?_⟩⟩
      · fin_cases j
        · exact absurd rfl hj
        · exact ⟨4, rfl, (irvingManloveDigraph_adj_iff 3 4).mpr (by decide)⟩
      · fin_cases j
        · exact absurd rfl hj
        · exact ⟨4, rfl, (irvingManloveDigraph_adj_iff 4 3).mpr (by decide)⟩
    · refine ⟨⟨7, rfl, fun j hj ↦ ?_⟩, ⟨7, rfl, fun j hj ↦ ?_⟩⟩
      · fin_cases j
        · exact ⟨0, rfl, (irvingManloveDigraph_adj_iff 7 0).mpr (by decide)⟩
        · exact absurd rfl hj
      · fin_cases j
        · exact ⟨0, rfl, (irvingManloveDigraph_adj_iff 0 7).mpr (by decide)⟩
        · exact absurd rfl hj

/-- The 8-vertex symmetric digraph `irvingManloveDigraph` has `dib = 2`. -/
theorem dib_irvingManloveDigraph : dib irvingManloveDigraph = 2 := by
  apply le_antisymm
  · refine csSup_le ⟨2, bColorable_irvingManloveDigraph_two⟩ fun k hk ↦ ?_
    by_contra hgt
    have hk3 : 3 ≤ k := by omega
    obtain ⟨c, hacyc, hb⟩ := hk
    have hprop : ∀ ⦃u v : Fin 8⦄, c u = c v → ¬ irvingManloveAdj u v := by
      change irvingManloveGraph.toDigraph.IsAcyclicColoring c at hacyc
      exact (isAcyclicColoring_toDigraph_iff irvingManloveGraph c).mp hacyc
    let cA := c 3
    let cB := c 7
    have hcAB : cA ≠ cB := fun h ↦ hprop h (by decide)
    have hc_not_A : ∀ y : Fin 8, 4 ≤ y.1 → c y ≠ cA := fun y hy heq ↦
      hprop heq (by unfold irvingManloveAdj; omega)
    have hc_not_B : ∀ x : Fin 8, x.1 < 4 → c x ≠ cB := fun x hx heq ↦
      hprop heq (by unfold irvingManloveAdj; omega)
    have hex_r : ∃ r : Fin k, r ≠ cA ∧ r ≠ cB := by
      have hcard : ({cA, cB} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      have hlt : ({cA, cB} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨r, hr.1, hr.2⟩
    obtain ⟨r, hrA, hrB⟩ := hex_r
    obtain ⟨⟨z, hz_col, hupR⟩, -⟩ := hb r
    by_cases hz_lt : z.1 < 4
    · obtain ⟨w, hw_col, hzw⟩ := hupR (hz_col ▸ hrA.symm)
      have hw_ge : 4 ≤ w.1 := by
        have hadj : irvingManloveAdj z w := (irvingManloveDigraph_adj_iff z w).mp hzw
        unfold irvingManloveAdj at hadj; omega
      exact hc_not_A w hw_ge hw_col
    · obtain ⟨w, hw_col, hzw⟩ := hupR (hz_col ▸ hrB.symm)
      have hw_lt : w.1 < 4 := by
        have hadj : irvingManloveAdj z w := (irvingManloveDigraph_adj_iff z w).mp hzw
        unfold irvingManloveAdj at hadj; omega
      exact hc_not_B w hw_lt hw_col
  · exact le_csSup (bddAbove_bColorable irvingManloveDigraph) bColorable_irvingManloveDigraph_two

/-- **Refutation of Equation (3) (`\label{eq3}`)**: induced subdigraphs do not in general satisfy
`dib(D.induce S) ≤ dib(D)`, even for finite loopless symmetric digraphs. -/
theorem not_forall_dib_induce_le :
    ¬ ∀ (D : Digraph (Fin 8)) (S : Set (Fin 8)),
      D.IsLoopless → D.IsSymmetric → dib (D.induce S) ≤ dib D := by
  intro hall
  have hle := hall irvingManloveDigraph {x : Fin 8 | x.1 ≠ 3 ∧ x.1 ≠ 7}
    isLoopless_irvingManloveDigraph isSymmetric_irvingManloveDigraph
  change dib irvingManloveSubdigraph ≤ dib irvingManloveDigraph at hle
  rw [dib_irvingManloveSubdigraph, dib_irvingManloveDigraph] at hle
  omega

end Equation3Counterexample

end Papers.arxiv_2411_14248
