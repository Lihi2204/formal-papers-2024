module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.CliquesGadget
public import Papers.arxiv_2405_00429.PartiteGadget
public import Papers.arxiv_2405_00429.DenseGadgetOpt
public import Papers.arxiv_2405_00429.NaiveSearchAndUnweighted

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for Bounded Clique-Free and Partite-Free $t$-Matchings

This module constructs concrete, non-degenerate finite simple graphs (`SimpleGraph (Fin n)`) and
non-constant nonnegative vertex-induced edge weights verifying that the standing hypotheses of all
three main problem families in Paluch and Wasylkiewicz (`arXiv:2405.00429v1`) are jointly
satisfiable on genuine intended-domain instances, and instantiates the resulting optimality,
complement duality, and unweighted speedup theorems:

1. **Bounded restricted `t`-matching (`t = 3`, `witnessRestrictedGraph : SimpleGraph (Fin 11)`)**:
   combines two overlapping `K_4` subgraphs (`{0, 1, 2, 3}` and `{0, 1, 2, 4}`) with a `K_4`
   inside a `K_{3,3}` (`{5, 6, 8, 9} ⊆ {5, 6, 7} ∪ {8, 9, 10}`) while maintaining `degree v ≤ 4`
   everywhere and attaining exact degree `4 = 3 + 1`, with non-constant nonnegative restricted
   vertex-induced weights `witnessRestrictedWeight` and `unitEdgeWeight (Fin 11)`.
2. **Bounded `K^p_q`-free `t`-matching for `q ≥ 3` (`p = 3`, `q = 3`, `t = 6`,
   `witnessPartiteGraph : SimpleGraph (Fin 10)`)**:
   admits overlapping `K^3_3` subgraphs (`{{0, 1, 2}, {3, 4, 5}, {6, 7, 8}}` and
   `{{0, 1, 9}, {3, 4, 5}, {6, 7, 8}}`), attains exact degree `7 = 6 + 1` on `{3, ..., 8}`, and
   instantiates `exists_maxWeight_partiteFreeTMatching` with non-constant `witnessPartiteWeight`
   and `partite_unweighted_speedup` with `unitEdgeWeight (Fin 10)`.
3. **Dense `K^p_2`-free `t`-matching for `q = 2` (`p = 3`, `q = 2`, `t = 4`,
   `witnessDenseGraph : SimpleGraph (Fin 6)`)**:
   realizes `K_6 \ {s(4, 5)}` as a `4`-bounded graph in which `Finset.univ` is a dense set with
   core `{0, 1, 2, 3}` (degree `5 = 4 + 1`) and non-core class `{4, 5}`, exercising both an
   active non-constant weight (`witnessDenseActiveWeight`, center potential `≥ 1`), an inactive
   non-constant nonnegative weight (`witnessDenseInactiveWeight`, center potential `-1 < 0`), and
   `unitEdgeWeight (Fin 6)`.

## Main declarations

- `Papers.arxiv_2405_00429.witnessRestrictedGraph`,
  `Papers.arxiv_2405_00429.witnessRestrictedWeight`,
  `Papers.arxiv_2405_00429.witnessRestricted_jointly_satisfiable`,
  `Papers.arxiv_2405_00429.witnessRestricted_weighted_optimality`,
  `Papers.arxiv_2405_00429.witnessRestricted_unweighted_speedup`.
- `Papers.arxiv_2405_00429.witnessPartiteGraph`,
  `Papers.arxiv_2405_00429.witnessPartiteWeight`,
  `Papers.arxiv_2405_00429.witnessPartite_jointly_satisfiable`,
  `Papers.arxiv_2405_00429.witnessPartite_weighted_optimality`,
  `Papers.arxiv_2405_00429.witnessPartite_unweighted_speedup`.
- `Papers.arxiv_2405_00429.witnessDenseGraph`,
  `Papers.arxiv_2405_00429.witnessDenseActiveWeight`,
  `Papers.arxiv_2405_00429.witnessDenseInactiveWeight`,
  `Papers.arxiv_2405_00429.witnessDense_jointly_satisfiable`,
  `Papers.arxiv_2405_00429.witnessDense_active_optimality`,
  `Papers.arxiv_2405_00429.witnessDense_inactive_optimality`,
  `Papers.arxiv_2405_00429.witnessDense_unweighted_optimality`.

## Source correspondence

Exercises the main theorems of Sections 4–6 of Paluch and Wasylkiewicz (`arXiv:2405.00429v1`).
All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset

/-! ### 1. Restricted $t$-Matching Witness ($t = 3$, Overlapping $K_4$s and $K_4 \subseteq K_{3,3}$)
-/

section RestrictedWitness

/-- `3`-bounded simple graph on `Fin 11` combining two overlapping `K_4`s on `{0, 1, 2, 3}` and
`{0, 1, 2, 4}` with a `K_{3,3}` on `{5, 6, 7} ∪ {8, 9, 10}` containing the `K_4` `{5, 6, 8, 9}`.
-/
def witnessRestrictedGraph : SimpleGraph (Fin 11) where
  Adj u v :=
    (u.1 < 5 ∧ v.1 < 5 ∧ u ≠ v ∧ s(u, v) ≠ s(3, 4)) ∨
    (5 ≤ u.1 ∧ 5 ≤ v.1 ∧
      (((u.1 < 8) ≠ (v.1 < 8)) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(8, 9)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨h2, h1, by rwa [Sym2.eq_swap, ne_comm] at h3⟩⟩
  loopless := ⟨fun u h ↦ by
    fin_cases u <;> simp_all⟩

/-- Definitional unfolding of adjacency in `witnessRestrictedGraph`. -/
theorem witnessRestrictedGraph_adj (u v : Fin 11) :
    witnessRestrictedGraph.Adj u v ↔
      (u.1 < 5 ∧ v.1 < 5 ∧ u ≠ v ∧ s(u, v) ≠ s(3, 4)) ∨
      (5 ≤ u.1 ∧ 5 ≤ v.1 ∧
        (((u.1 < 8) ≠ (v.1 < 8)) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(8, 9))) := by rfl

/-- Decidable adjacency on `witnessRestrictedGraph`. -/
instance instDecidableRelWitnessRestrictedGraphAdj :
    DecidableRel witnessRestrictedGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (witnessRestrictedGraph_adj u v).symm

/-- First `K_4` subgraph `{0, 1, 2, 3}` inside `witnessRestrictedGraph`. -/
def witnessRestrictedK4Left : witnessRestrictedGraph.EquipartiteSubgraph 4 1 :=
  mkEquipartiteSubgraph {{0}, {1}, {2}, {3}} (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl | rfl <;>
        rcases hc₂ with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

/-- Second `K_4` subgraph `{0, 1, 2, 4}` overlapping `witnessRestrictedK4Left` in `{0, 1, 2}`. -/
def witnessRestrictedK4Right : witnessRestrictedGraph.EquipartiteSubgraph 4 1 :=
  mkEquipartiteSubgraph {{0}, {1}, {2}, {4}} (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl | rfl <;>
        rcases hc₂ with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

/-- `K_4` subgraph `{5, 6, 8, 9}` contained inside `witnessRestrictedK33`. -/
def witnessRestrictedK4InK33 : witnessRestrictedGraph.EquipartiteSubgraph 4 1 :=
  mkEquipartiteSubgraph {{5}, {6}, {8}, {9}} (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl | rfl <;>
        rcases hc₂ with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

/-- `K_{3,3}` subgraph between `{5, 6, 7}` and `{8, 9, 10}` inside `witnessRestrictedGraph`. -/
def witnessRestrictedK33 : witnessRestrictedGraph.EquipartiteSubgraph 2 3 :=
  mkEquipartiteSubgraph {{5, 6, 7}, {8, 9, 10}} (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

/-- Strict positive vertex potential on `Fin 11` inducing `witnessRestrictedWeight`. -/
def restrictedPotential (v : Fin 11) : ℝ := (v.1 : ℝ) + 1

/-- Definitional unfolding of `restrictedPotential`. -/
theorem restrictedPotential_def :
    restrictedPotential = fun v : Fin 11 ↦ (v.1 : ℝ) + 1 := by rfl

/-- Evaluation of `restrictedPotential`. -/
@[simp] theorem restrictedPotential_apply (v : Fin 11) :
    restrictedPotential v = (v.1 : ℝ) + 1 := by rfl

/-- Non-constant nonnegative vertex-induced edge weight `w(s(u, v)) = r u + r v` on `Fin 11`. -/
def witnessRestrictedWeight : Sym2 (Fin 11) → ℝ :=
  Sym2.lift ⟨fun u v ↦ restrictedPotential u + restrictedPotential v, fun _ _ ↦ add_comm _ _⟩

/-- Definitional unfolding of `witnessRestrictedWeight`. -/
theorem witnessRestrictedWeight_def :
    witnessRestrictedWeight =
      Sym2.lift ⟨fun u v ↦ restrictedPotential u + restrictedPotential v,
        fun _ _ ↦ add_comm _ _⟩ := by rfl

/-- Evaluation of `witnessRestrictedWeight` on unordered pairs. -/
@[simp] theorem witnessRestrictedWeight_apply (u v : Fin 11) :
    witnessRestrictedWeight s(u, v) = restrictedPotential u + restrictedPotential v := by rfl

/-- `witnessRestrictedGraph` is `3`-bounded (`∀ v, degree v ≤ 3 + 1`). -/
theorem witnessRestricted_isBounded : IsBoundedGraph witnessRestrictedGraph 3 := by
  rw [isBoundedGraph_iff]
  decide

/-- `witnessRestrictedWeight` is nonnegative on all edges of `witnessRestrictedGraph`. -/
theorem witnessRestrictedWeight_nonneg :
    IsNonnegWeight witnessRestrictedGraph witnessRestrictedWeight := by
  intro e _
  induction e using Sym2.ind with | _ u v =>
    rw [witnessRestrictedWeight_apply, restrictedPotential_apply, restrictedPotential_apply]
    positivity

/-- `witnessRestrictedWeight` is restricted vertex-induced on `witnessRestrictedGraph` for
`t = 3`. -/
theorem witnessRestrictedWeight_vertexInduced :
    IsRestrictedVertexInduced witnessRestrictedGraph 3 witnessRestrictedWeight :=
  ⟨fun _ ↦ (EquipartiteSubgraph.isVertexInduced_iff _ _).mpr
      ⟨restrictedPotential, (EquipartiteSubgraph.isPotential_iff _ _ _).mpr
        fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩,
   fun _ ↦ (EquipartiteSubgraph.isVertexInduced_iff _ _).mpr
      ⟨restrictedPotential, (EquipartiteSubgraph.isPotential_iff _ _ _).mpr
        fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩⟩

/-- Standing-hypothesis and non-degeneracy witness for the restricted `t`-matching problem
(`t = 3`): `3 ≤ 3`, `IsBoundedGraph`, exact degree `4 = 3 + 1` vertices, overlapping `K_4`s
sharing `{0, 1, 2}`, an overlapping `(K_4, K_{3,3})` pair with `K_4.verts ⊆ K_{3,3}.verts`,
and non-constant nonnegative restricted vertex-induced weights. -/
theorem witnessRestricted_jointly_satisfiable :
    (3 : ℕ) ≤ 3 ∧
      IsBoundedGraph witnessRestrictedGraph 3 ∧
      (∃ v : Fin 11, witnessRestrictedGraph.degree v = 3 + 1) ∧
      witnessRestrictedK4Left ≠ witnessRestrictedK4Right ∧
      witnessRestrictedK4Left.verts ∩ witnessRestrictedK4Right.verts = {0, 1, 2} ∧
      (witnessRestrictedK4InK33.verts ∩ witnessRestrictedK33.verts).Nonempty ∧
      witnessRestrictedK4InK33.verts ⊆ witnessRestrictedK33.verts ∧
      IsNonnegWeight witnessRestrictedGraph witnessRestrictedWeight ∧
      IsRestrictedVertexInduced witnessRestrictedGraph 3 witnessRestrictedWeight ∧
      ∃ e₁ ∈ witnessRestrictedGraph.edgeSet, ∃ e₂ ∈ witnessRestrictedGraph.edgeSet,
        witnessRestrictedWeight e₁ ≠ witnessRestrictedWeight e₂ := by
  refine ⟨le_rfl, witnessRestricted_isBounded, ⟨0, by decide⟩, by decide,
    by simp only [EquipartiteSubgraph.verts_eq_biUnion]; decide,
    by simp only [EquipartiteSubgraph.verts_eq_biUnion]; decide,
    by simp only [EquipartiteSubgraph.verts_eq_biUnion]; decide,
    witnessRestrictedWeight_nonneg, witnessRestrictedWeight_vertexInduced,
    ⟨s(0, 1), by decide, s(1, 2), by decide, by norm_num⟩⟩

/-- Non-vacuous weighted optimality and complement duality corollary for
`exists_maxWeight_restrictedTMatching` on `(witnessRestrictedGraph, 3, witnessRestrictedWeight)`.
-/
theorem witnessRestricted_weighted_optimality :
    let Fprob := problematicRestrictedFinset witnessRestrictedGraph 3 witnessRestrictedWeight
    ∃ (M' : Finset E(cliquesAuxGraph witnessRestrictedGraph 3 Fprob))
      (Mbar : Finset (Sym2 (Fin 11))),
      IsMinWeightIntervalMatching (cliquesAuxGraph witnessRestrictedGraph 3 Fprob)
        (cliquesLower witnessRestrictedGraph 3 Fprob)
        (cliquesUpper witnessRestrictedGraph 3 Fprob)
        (cliquesCanonicalWeight witnessRestrictedGraph 3 witnessRestrictedWeight Fprob) M' ∧
      IsMinWeightCoveringCoTMatching witnessRestrictedGraph 3 witnessRestrictedWeight Mbar ∧
      SimpleGraph.edgeSetWeight witnessRestrictedWeight Mbar =
        (cliquesAuxGraph witnessRestrictedGraph 3 Fprob).edgeWeightSum
          (cliquesCanonicalWeight witnessRestrictedGraph 3 witnessRestrictedWeight Fprob) M' ∧
      IsMaxWeightRestrictedTMatching witnessRestrictedGraph 3 witnessRestrictedWeight
        (witnessRestrictedGraph.edgeFinset \ Mbar) :=
  exists_maxWeight_restrictedTMatching (by decide) witnessRestricted_isBounded
    witnessRestrictedWeight_nonneg witnessRestrictedWeight_vertexInduced

/-- Non-vacuous unweighted `O(\sqrt{n} m)` speedup corollary for `cliques_unweighted_speedup` on
`(witnessRestrictedGraph, 3)` with `unitEdgeWeight (Fin 11)`. -/
theorem witnessRestricted_unweighted_speedup :
    let Fprob := problematicRestrictedFinset witnessRestrictedGraph 3 (unitEdgeWeight (Fin 11))
    let G' := cliquesAuxGraph witnessRestrictedGraph 3 Fprob
    let l := cliquesLower witnessRestrictedGraph 3 Fprob
    let b := cliquesUpper witnessRestrictedGraph 3 Fprob
    ∃ M'_init : Finset E(G'), G'.IsIntervalMatching l b M'_init ∧
      M'_init.card ≤ 2 * Fintype.card (Fin 11) ∧
      gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤
        6 * Real.sqrt (Fintype.card (Fin 11) : ℝ) *
          (witnessRestrictedGraph.edgeFinset.card : ℝ) ∧
      (∃ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' ∧
        ∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) ∧
      ∀ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' →
        (∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) →
        ∃ Mbar : Finset (Sym2 (Fin 11)),
          witnessRestrictedGraph.IsCoveringCoTMatching 3 Mbar ∧
          witnessRestrictedGraph.IsRestrictedTMatching 3
            (witnessRestrictedGraph.edgeFinset \ Mbar) ∧
          ∀ K : Finset (Sym2 (Fin 11)), witnessRestrictedGraph.IsRestrictedTMatching 3 K →
            K.card ≤ (witnessRestrictedGraph.edgeFinset \ Mbar).card :=
  cliques_unweighted_speedup (by decide) witnessRestricted_isBounded

end RestrictedWitness

/-! ### 2. $K^p_q$-Free $t$-Matching Witness for $q \ge 3$ ($p = 3$, $q = 3$, $t = 6$) -/

section PartiteWitness

/-- `6`-bounded simple graph on `Fin 10` obtained from complete tripartite `K_{4,3,3}` with parts
`{0, 1, 2, 9}`, `{3, 4, 5}`, `{6, 7, 8}`, containing overlapping `K^3_3` subgraphs and exact
degree `7 = 6 + 1` vertices `{3, ..., 8}`. -/
def witnessPartiteGraph : SimpleGraph (Fin 10) where
  Adj u v := (u.1 / 3) % 3 ≠ (v.1 / 3) % 3
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of adjacency in `witnessPartiteGraph`. -/
theorem witnessPartiteGraph_adj (u v : Fin 10) :
    witnessPartiteGraph.Adj u v ↔ (u.1 / 3) % 3 ≠ (v.1 / 3) % 3 := by rfl

/-- Decidable adjacency on `witnessPartiteGraph`. -/
instance instDecidableRelWitnessPartiteGraphAdj :
    DecidableRel witnessPartiteGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (witnessPartiteGraph_adj u v).symm

/-- First `K^3_3` subgraph `{{0, 1, 2}, {3, 4, 5}, {6, 7, 8}}` in `witnessPartiteGraph`. -/
def witnessPartiteK33A : witnessPartiteGraph.EquipartiteSubgraph 3 3 :=
  mkEquipartiteSubgraph {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}} (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

/-- Second `K^3_3` subgraph `{{0, 1, 9}, {3, 4, 5}, {6, 7, 8}}` overlapping
`witnessPartiteK33A` in eight vertices. -/
def witnessPartiteK33B : witnessPartiteGraph.EquipartiteSubgraph 3 3 :=
  mkEquipartiteSubgraph {{0, 1, 9}, {3, 4, 5}, {6, 7, 8}} (by decide) (by decide) (by decide)
    (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> decide)
    (fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (revert u hu v hv; decide))

/-- Strict positive vertex potential on `Fin 10` inducing `witnessPartiteWeight`. -/
def partitePotential (v : Fin 10) : ℝ := (v.1 : ℝ) + 1

/-- Definitional unfolding of `partitePotential`. -/
theorem partitePotential_def :
    partitePotential = fun v : Fin 10 ↦ (v.1 : ℝ) + 1 := by rfl

/-- Evaluation of `partitePotential`. -/
@[simp] theorem partitePotential_apply (v : Fin 10) :
    partitePotential v = (v.1 : ℝ) + 1 := by rfl

/-- Non-constant nonnegative vertex-induced edge weight `w(s(u, v)) = r u + r v` on `Fin 10`. -/
def witnessPartiteWeight : Sym2 (Fin 10) → ℝ :=
  Sym2.lift ⟨fun u v ↦ partitePotential u + partitePotential v, fun _ _ ↦ add_comm _ _⟩

/-- Definitional unfolding of `witnessPartiteWeight`. -/
theorem witnessPartiteWeight_def :
    witnessPartiteWeight =
      Sym2.lift ⟨fun u v ↦ partitePotential u + partitePotential v,
        fun _ _ ↦ add_comm _ _⟩ := by rfl

/-- Evaluation of `witnessPartiteWeight` on unordered pairs. -/
@[simp] theorem witnessPartiteWeight_apply (u v : Fin 10) :
    witnessPartiteWeight s(u, v) = partitePotential u + partitePotential v := by rfl

/-- `witnessPartiteGraph` is `((3 - 1) * 3)`-bounded (`degree v ≤ 7`). -/
theorem witnessPartite_isBounded : IsBoundedGraph witnessPartiteGraph ((3 - 1) * 3) := by
  rw [isBoundedGraph_iff]
  decide

/-- `witnessPartiteWeight` is nonnegative on all edges of `witnessPartiteGraph`. -/
theorem witnessPartiteWeight_nonneg :
    IsNonnegWeight witnessPartiteGraph witnessPartiteWeight := by
  intro e _
  induction e using Sym2.ind with | _ u v =>
    rw [witnessPartiteWeight_apply, partitePotential_apply, partitePotential_apply]
    positivity

/-- `witnessPartiteWeight` is vertex-induced on every `K^3_3` subgraph of `witnessPartiteGraph`.
-/
theorem witnessPartiteWeight_vertexInduced :
    IsPartiteVertexInduced witnessPartiteGraph 3 3 witnessPartiteWeight :=
  fun _ ↦ (EquipartiteSubgraph.isVertexInduced_iff _ _).mpr
    ⟨partitePotential, (EquipartiteSubgraph.isPotential_iff _ _ _).mpr
      fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- Standing-hypothesis and non-degeneracy witness for `K^p_q`-free `t`-matchings with `q ≥ 3`
(`p = 3`, `q = 3`, `t = 6`): `3 ≤ p`, `3 ≤ q`, `IsBoundedGraph`, exact degree `7 = 6 + 1`
vertices, distinct overlapping `K^3_3`s sharing `{0, 1, 3, 4, 5, 6, 7, 8}`, and non-constant
nonnegative `K^3_3`-vertex-induced weights. -/
theorem witnessPartite_jointly_satisfiable :
    (3 : ℕ) ≤ 3 ∧
      IsBoundedGraph witnessPartiteGraph ((3 - 1) * 3) ∧
      (∃ v : Fin 10, witnessPartiteGraph.degree v = (3 - 1) * 3 + 1) ∧
      witnessPartiteK33A ≠ witnessPartiteK33B ∧
      (witnessPartiteK33A.verts ∩ witnessPartiteK33B.verts).Nonempty ∧
      witnessPartiteK33A.verts ∩ witnessPartiteK33B.verts = {0, 1, 3, 4, 5, 6, 7, 8} ∧
      IsNonnegWeight witnessPartiteGraph witnessPartiteWeight ∧
      IsPartiteVertexInduced witnessPartiteGraph 3 3 witnessPartiteWeight ∧
      ∃ e₁ ∈ witnessPartiteGraph.edgeSet, ∃ e₂ ∈ witnessPartiteGraph.edgeSet,
        witnessPartiteWeight e₁ ≠ witnessPartiteWeight e₂ := by
  refine ⟨le_rfl, witnessPartite_isBounded, ⟨3, by decide⟩, by decide,
    by simp only [EquipartiteSubgraph.verts_eq_biUnion]; decide,
    by simp only [EquipartiteSubgraph.verts_eq_biUnion]; decide,
    witnessPartiteWeight_nonneg, witnessPartiteWeight_vertexInduced,
    ⟨s(0, 3), by decide, s(1, 3), by decide, by norm_num⟩⟩

/-- Non-vacuous weighted optimality and complement duality corollary for
`exists_maxWeight_partiteFreeTMatching` on `(witnessPartiteGraph, 3, 3, witnessPartiteWeight)`.
-/
theorem witnessPartite_weighted_optimality :
    let Hprob := problematicPartiteFinset witnessPartiteGraph 3 3 witnessPartiteWeight
    ∃ (M' : Finset E(partiteAuxGraph witnessPartiteGraph 3 3 Hprob))
      (Mbar : Finset (Sym2 (Fin 10))),
      IsMinWeightIntervalMatching (partiteAuxGraph witnessPartiteGraph 3 3 Hprob)
        (partiteLower witnessPartiteGraph 3 3 Hprob)
        (partiteUpper witnessPartiteGraph 3 3 Hprob)
        (partiteCanonicalWeight witnessPartiteGraph 3 3 witnessPartiteWeight Hprob) M' ∧
      IsMinWeightPartiteCoveringCoTMatching witnessPartiteGraph 3 3 ((3 - 1) * 3)
        witnessPartiteWeight Mbar ∧
      SimpleGraph.edgeSetWeight witnessPartiteWeight Mbar =
        (partiteAuxGraph witnessPartiteGraph 3 3 Hprob).edgeWeightSum
          (partiteCanonicalWeight witnessPartiteGraph 3 3 witnessPartiteWeight Hprob) M' ∧
      IsMaxWeightPartiteFreeTMatching witnessPartiteGraph 3 3 ((3 - 1) * 3)
        witnessPartiteWeight (witnessPartiteGraph.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight witnessPartiteWeight (witnessPartiteGraph.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight witnessPartiteWeight witnessPartiteGraph.edgeFinset -
          (partiteAuxGraph witnessPartiteGraph 3 3 Hprob).edgeWeightSum
            (partiteCanonicalWeight witnessPartiteGraph 3 3 witnessPartiteWeight Hprob) M' :=
  exists_maxWeight_partiteFreeTMatching (by decide) (by decide) witnessPartite_isBounded
    witnessPartiteWeight_nonneg witnessPartiteWeight_vertexInduced

/-- Non-vacuous unweighted `O(\sqrt{n} m)` speedup corollary for `partite_unweighted_speedup` on
`(witnessPartiteGraph, 3, 3)` with `unitEdgeWeight (Fin 10)`. -/
theorem witnessPartite_unweighted_speedup :
    let Hprob := problematicPartiteFinset witnessPartiteGraph 3 3 (unitEdgeWeight (Fin 10))
    let G' := partiteAuxGraph witnessPartiteGraph 3 3 Hprob
    let l := partiteLower witnessPartiteGraph 3 3 Hprob
    let b := partiteUpper witnessPartiteGraph 3 3 Hprob
    ∃ M'_init : Finset E(G'), G'.IsIntervalMatching l b M'_init ∧
      M'_init.card ≤ 2 * Fintype.card (Fin 10) ∧
      gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤
        6 * Real.sqrt (Fintype.card (Fin 10) : ℝ) *
          (witnessPartiteGraph.edgeFinset.card : ℝ) ∧
      (∃ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' ∧
        ∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) ∧
      ∀ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' →
        (∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) →
        ∃ Mbar : Finset (Sym2 (Fin 10)),
          witnessPartiteGraph.IsPartiteCoveringCoTMatching 3 3 ((3 - 1) * 3) Mbar ∧
          witnessPartiteGraph.IsPartiteFreeTMatching 3 3 ((3 - 1) * 3)
            (witnessPartiteGraph.edgeFinset \ Mbar) ∧
          ∀ K : Finset (Sym2 (Fin 10)),
            witnessPartiteGraph.IsPartiteFreeTMatching 3 3 ((3 - 1) * 3) K →
            K.card ≤ (witnessPartiteGraph.edgeFinset \ Mbar).card :=
  partite_unweighted_speedup (by decide) (by decide) witnessPartite_isBounded

end PartiteWitness

/-! ### 3. Dense $K^p_2$-Free $t$-Matching Witness for $q = 2$ ($p = 3$, $t = 4$, Active & Inactive)
-/

section DenseWitness

/-- `4`-bounded dense witness graph `K_6 \ {s(4, 5)}` on `Fin 6`: vertices `{0, 1, 2, 3}` form
the core of degree `5 = 2 * 3 - 1` (`4 + 1`), while `{4, 5}` form the non-core color class of
degree `4`. -/
def witnessDenseGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(4, 5)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `witnessDenseGraph`. -/
theorem witnessDenseGraph_adj (u v : Fin 6) :
    witnessDenseGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(4, 5) := by rfl

/-- Decidable adjacency on `witnessDenseGraph`. -/
instance instDecidableRelWitnessDenseGraphAdj : DecidableRel witnessDenseGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (witnessDenseGraph_adj u v).symm

/-- First spanning `K^3_2` subgraph `{{0, 1}, {2, 3}, {4, 5}}` in `witnessDenseGraph`. -/
def witnessDenseK32A : witnessDenseGraph.EquipartiteSubgraph 3 2 :=
  mkEquipartiteSubgraph {{0, 1}, {2, 3}, {4, 5}} (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Second spanning `K^3_2` subgraph `{{0, 2}, {1, 3}, {4, 5}}` in `witnessDenseGraph`. -/
def witnessDenseK32B : witnessDenseGraph.EquipartiteSubgraph 3 2 :=
  mkEquipartiteSubgraph {{0, 2}, {1, 3}, {4, 5}} (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `witnessDenseGraph` is `(2 * 3 - 2)`-bounded (`degree v ≤ 5`). -/
theorem witnessDense_isBounded : IsBoundedGraph witnessDenseGraph (2 * 3 - 2) := by
  rw [isBoundedGraph_iff]
  decide

/-- `Finset.univ` is a dense vertex set for `p = 3` in `witnessDenseGraph`. -/
theorem witnessDense_isDenseSet : IsDenseSet witnessDenseGraph 3 Finset.univ :=
  ⟨by decide, witnessDenseK32A, witnessDenseK32B, by decide,
    by rw [EquipartiteSubgraph.verts_eq_biUnion]; decide,
    by rw [EquipartiteSubgraph.verts_eq_biUnion]; decide⟩

/-- The dense core of `Finset.univ` in `witnessDenseGraph` is `{0, 1, 2, 3}`. -/
theorem witnessDense_denseCore_eq :
    denseCore witnessDenseGraph 3 Finset.univ = {0, 1, 2, 3} := by
  decide

/-- The unique non-core color class of `Finset.univ` in `witnessDenseGraph` is `{4, 5}`. -/
theorem witnessDense_nonCoreClasses_eq :
    denseNonCoreClasses witnessDenseGraph 3 Finset.univ = {{4, 5}} := by
  rw [denseNonCoreClasses_eq_of_verts_eq witnessDense_isBounded witnessDense_isDenseSet
    (H := witnessDenseK32A) (by rw [EquipartiteSubgraph.verts_eq_biUnion]; decide),
    witnessDense_denseCore_eq]
  decide

/-- Strict positive vertex potential on `Fin 6` inducing `witnessDenseActiveWeight`. -/
def denseActivePotential (v : Fin 6) : ℝ := (v.1 : ℝ) + 1

/-- Definitional unfolding of `denseActivePotential`. -/
theorem denseActivePotential_def :
    denseActivePotential = fun v : Fin 6 ↦ (v.1 : ℝ) + 1 := by rfl

/-- Evaluation of `denseActivePotential`. -/
@[simp] theorem denseActivePotential_apply (v : Fin 6) :
    denseActivePotential v = (v.1 : ℝ) + 1 := by rfl

/-- Non-constant nonnegative vertex-induced active edge weight on `Fin 6`. -/
def witnessDenseActiveWeight : Sym2 (Fin 6) → ℝ :=
  Sym2.lift ⟨fun u v ↦ denseActivePotential u + denseActivePotential v, fun _ _ ↦ add_comm _ _⟩

/-- Definitional unfolding of `witnessDenseActiveWeight`. -/
theorem witnessDenseActiveWeight_def :
    witnessDenseActiveWeight =
      Sym2.lift ⟨fun u v ↦ denseActivePotential u + denseActivePotential v,
        fun _ _ ↦ add_comm _ _⟩ := by rfl

/-- Evaluation of `witnessDenseActiveWeight` on unordered pairs. -/
@[simp] theorem witnessDenseActiveWeight_apply (u v : Fin 6) :
    witnessDenseActiveWeight s(u, v) = denseActivePotential u + denseActivePotential v := by rfl

/-- `witnessDenseActiveWeight` is nonnegative on `witnessDenseGraph`. -/
theorem witnessDenseActiveWeight_nonneg :
    IsNonnegWeight witnessDenseGraph witnessDenseActiveWeight := by
  intro e _
  induction e using Sym2.ind with | _ u v =>
    rw [witnessDenseActiveWeight_apply, denseActivePotential_apply, denseActivePotential_apply]
    positivity

/-- `witnessDenseActiveWeight` is vertex-induced on all `K^3_2` subgraphs of `witnessDenseGraph`.
-/
theorem witnessDenseActiveWeight_vertexInduced :
    IsPartiteVertexInduced witnessDenseGraph 3 2 witnessDenseActiveWeight :=
  fun _ ↦ (EquipartiteSubgraph.isVertexInduced_iff _ _).mpr
    ⟨denseActivePotential, (EquipartiteSubgraph.isPotential_iff _ _ _).mpr
      fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- `Finset.univ` is an **active** dense set (`0 ≤ densePotential ... c_H`) under
`witnessDenseActiveWeight`. -/
theorem witnessDense_univ_mem_activeDenseSets :
    Finset.univ ∈ activeDenseSets witnessDenseGraph 3 witnessDenseActiveWeight := by
  refine mem_activeDenseSets_iff.mpr ⟨witnessDense_isDenseSet, ?_⟩
  have hne : (denseCore witnessDenseGraph 3 Finset.univ).Nonempty := by
    rw [witnessDense_denseCore_eq]
    exact ⟨0, by decide⟩
  refine ⟨hne, ?_⟩
  have hpot : witnessDenseK32A.IsPotential witnessDenseActiveWeight denseActivePotential :=
    (EquipartiteSubgraph.isPotential_iff _ _ _).mpr fun _ _ _ _ _ _ _ _ _ ↦ rfl
  have heq := eq_densePotential_of_isPotential (by decide)
    witnessDenseActiveWeight_vertexInduced witnessDense_isDenseSet (H := witnessDenseK32A)
    (by rw [EquipartiteSubgraph.verts_eq_biUnion]; decide) hpot
    (Finset.mem_univ (denseCenter witnessDenseGraph 3 witnessDenseActiveWeight
      Finset.univ hne))
  rw [← heq, denseActivePotential_apply]
  positivity

/-- Vertex potential `![(-1), 1, 1, 1, 2, 2]` on `Fin 6` yielding nonnegative edge weights on
`witnessDenseGraph` while making `0` a center of negative potential `-1 < 0`. -/
def denseInactivePotential (v : Fin 6) : ℝ :=
  match v.1 with
  | 0 => -1
  | 1 | 2 | 3 => 1
  | _ => 2

/-- Definitional unfolding of `denseInactivePotential`. -/
theorem denseInactivePotential_def :
    denseInactivePotential = fun v : Fin 6 ↦
      match v.1 with
      | 0 => -1
      | 1 | 2 | 3 => 1
      | _ => 2 := by rfl

/-- Evaluation of `denseInactivePotential` at `0`. -/
@[simp] theorem denseInactivePotential_zero : denseInactivePotential 0 = -1 := by rfl

/-- Non-constant nonnegative vertex-induced inactive edge weight on `Fin 6`. -/
def witnessDenseInactiveWeight : Sym2 (Fin 6) → ℝ :=
  Sym2.lift ⟨fun u v ↦ denseInactivePotential u + denseInactivePotential v,
    fun _ _ ↦ add_comm _ _⟩

/-- Definitional unfolding of `witnessDenseInactiveWeight`. -/
theorem witnessDenseInactiveWeight_def :
    witnessDenseInactiveWeight =
      Sym2.lift ⟨fun u v ↦ denseInactivePotential u + denseInactivePotential v,
        fun _ _ ↦ add_comm _ _⟩ := by rfl

/-- Evaluation of `witnessDenseInactiveWeight` on unordered pairs. -/
@[simp] theorem witnessDenseInactiveWeight_apply (u v : Fin 6) :
    witnessDenseInactiveWeight s(u, v) =
      denseInactivePotential u + denseInactivePotential v := by rfl

/-- `witnessDenseInactiveWeight` is nonnegative on every edge of `witnessDenseGraph` (since
`u ≠ v` implies at most one endpoint can be `0`, where `r 0 = -1` and `r v ≥ 1`). -/
theorem witnessDenseInactiveWeight_nonneg :
    IsNonnegWeight witnessDenseGraph witnessDenseInactiveWeight := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := witnessDenseGraph.ne_of_adj he
    rw [witnessDenseInactiveWeight_apply, denseInactivePotential_def]
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl huv | norm_num

/-- `witnessDenseInactiveWeight` is vertex-induced on all `K^3_2` subgraphs of
`witnessDenseGraph`. -/
theorem witnessDenseInactiveWeight_vertexInduced :
    IsPartiteVertexInduced witnessDenseGraph 3 2 witnessDenseInactiveWeight :=
  fun _ ↦ (EquipartiteSubgraph.isVertexInduced_iff _ _).mpr
    ⟨denseInactivePotential, (EquipartiteSubgraph.isPotential_iff _ _ _).mpr
      fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- `Finset.univ` is an **inactive** dense set (`densePotential ... c_H < 0`) under
`witnessDenseInactiveWeight`. -/
theorem witnessDense_univ_notMem_activeDenseSets :
    Finset.univ ∉ activeDenseSets witnessDenseGraph 3 witnessDenseInactiveWeight ∧
      ∃ hne : (denseCore witnessDenseGraph 3 Finset.univ).Nonempty,
        densePotential witnessDenseGraph 3 witnessDenseInactiveWeight Finset.univ
          (denseCenter witnessDenseGraph 3 witnessDenseInactiveWeight Finset.univ hne) < 0 := by
  have h0 : (0 : Fin 6) ∈ denseCore witnessDenseGraph 3 Finset.univ := by
    rw [witnessDense_denseCore_eq]
    decide
  have hne : (denseCore witnessDenseGraph 3 Finset.univ).Nonempty := ⟨0, h0⟩
  have hpot : witnessDenseK32A.IsPotential witnessDenseInactiveWeight denseInactivePotential :=
    (EquipartiteSubgraph.isPotential_iff _ _ _).mpr fun _ _ _ _ _ _ _ _ _ ↦ rfl
  have heq := eq_densePotential_of_isPotential (by decide)
    witnessDenseInactiveWeight_vertexInduced witnessDense_isDenseSet (H := witnessDenseK32A)
    (by rw [EquipartiteSubgraph.verts_eq_biUnion]; decide) hpot (Finset.mem_univ (0 : Fin 6))
  have hlt : densePotential witnessDenseGraph 3 witnessDenseInactiveWeight Finset.univ
      (denseCenter witnessDenseGraph 3 witnessDenseInactiveWeight Finset.univ hne) < 0 := by
    have hle := densePotential_denseCenter_le (G := witnessDenseGraph) (p := 3)
      (w := witnessDenseInactiveWeight) hne h0
    rw [← heq, denseInactivePotential_zero] at hle
    linarith
  refine ⟨fun hmem ↦ ?_, hne, hlt⟩
  obtain ⟨_, hne', hnonneg⟩ := mem_activeDenseSets_iff.mp hmem
  have hc_eq : denseCenter witnessDenseGraph 3 witnessDenseInactiveWeight Finset.univ hne' =
      denseCenter witnessDenseGraph 3 witnessDenseInactiveWeight Finset.univ hne := rfl
  rw [hc_eq] at hnonneg
  linarith

/-- Standing-hypothesis and non-degeneracy witness for `q = 2` (`p = 3`, `t = 4`): `3 ≤ p`,
`IsBoundedGraph`, exact core degrees `5 = 4 + 1`, dense set `Finset.univ` with core `{0,1,2,3}`
and non-core class `{4, 5}`, active non-constant weight, and inactive non-constant weight. -/
theorem witnessDense_jointly_satisfiable :
    (3 : ℕ) ≤ 3 ∧
      IsBoundedGraph witnessDenseGraph (2 * 3 - 2) ∧
      (∃ v : Fin 6, witnessDenseGraph.degree v = (2 * 3 - 2) + 1) ∧
      IsDenseSet witnessDenseGraph 3 Finset.univ ∧
      denseCore witnessDenseGraph 3 Finset.univ = {0, 1, 2, 3} ∧
      denseNonCoreClasses witnessDenseGraph 3 Finset.univ = {{4, 5}} ∧
      IsNonnegWeight witnessDenseGraph witnessDenseActiveWeight ∧
      IsPartiteVertexInduced witnessDenseGraph 3 2 witnessDenseActiveWeight ∧
      (∃ e₁ ∈ witnessDenseGraph.edgeSet, ∃ e₂ ∈ witnessDenseGraph.edgeSet,
        witnessDenseActiveWeight e₁ ≠ witnessDenseActiveWeight e₂) ∧
      Finset.univ ∈ activeDenseSets witnessDenseGraph 3 witnessDenseActiveWeight ∧
      IsNonnegWeight witnessDenseGraph witnessDenseInactiveWeight ∧
      IsPartiteVertexInduced witnessDenseGraph 3 2 witnessDenseInactiveWeight ∧
      (∃ e₁ ∈ witnessDenseGraph.edgeSet, ∃ e₂ ∈ witnessDenseGraph.edgeSet,
        witnessDenseInactiveWeight e₁ ≠ witnessDenseInactiveWeight e₂) ∧
      Finset.univ ∉ activeDenseSets witnessDenseGraph 3 witnessDenseInactiveWeight := by
  refine ⟨le_rfl, witnessDense_isBounded, ⟨0, by decide⟩, witnessDense_isDenseSet,
    witnessDense_denseCore_eq, witnessDense_nonCoreClasses_eq, witnessDenseActiveWeight_nonneg,
    witnessDenseActiveWeight_vertexInduced,
    ⟨s(0, 1), by decide, s(1, 2), by decide, by norm_num⟩,
    witnessDense_univ_mem_activeDenseSets, witnessDenseInactiveWeight_nonneg,
    witnessDenseInactiveWeight_vertexInduced,
    ⟨s(0, 1), by decide, s(1, 4), by decide, ?_⟩,
    witnessDense_univ_notMem_activeDenseSets.1⟩
  rw [witnessDenseInactiveWeight_apply, witnessDenseInactiveWeight_apply,
    denseInactivePotential_def]
  norm_num

/-- Non-vacuous weighted optimality and complement duality corollary for
`exists_maxWeight_partiteTwoFreeTMatching` on `(witnessDenseGraph, 3)` in the **active**
dense regime (`witnessDenseActiveWeight`). -/
theorem witnessDense_active_optimality :
    ∃ (M' : Finset E(denseAuxGraph witnessDenseGraph 3 witnessDenseActiveWeight))
      (Mbar : Finset (Sym2 (Fin 6))),
      IsMinWeightIntervalMatching (denseAuxGraph witnessDenseGraph 3 witnessDenseActiveWeight)
        (denseLower witnessDenseGraph 3 witnessDenseActiveWeight)
        (denseUpper witnessDenseGraph 3 witnessDenseActiveWeight)
        (denseWeight witnessDenseGraph 3 witnessDenseActiveWeight) M' ∧
      IsMinWeightPartiteCoveringCoTMatching witnessDenseGraph 3 2 (2 * 3 - 2)
        witnessDenseActiveWeight Mbar ∧
      SimpleGraph.edgeSetWeight witnessDenseActiveWeight Mbar =
        (denseAuxGraph witnessDenseGraph 3 witnessDenseActiveWeight).edgeWeightSum
          (denseWeight witnessDenseGraph 3 witnessDenseActiveWeight) M' ∧
      IsMaxWeightPartiteFreeTMatching witnessDenseGraph 3 2 (2 * 3 - 2)
        witnessDenseActiveWeight (witnessDenseGraph.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight witnessDenseActiveWeight (witnessDenseGraph.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight witnessDenseActiveWeight witnessDenseGraph.edgeFinset -
          (denseAuxGraph witnessDenseGraph 3 witnessDenseActiveWeight).edgeWeightSum
            (denseWeight witnessDenseGraph 3 witnessDenseActiveWeight) M' :=
  exists_maxWeight_partiteTwoFreeTMatching (by decide) witnessDense_isBounded
    witnessDenseActiveWeight_nonneg witnessDenseActiveWeight_vertexInduced

/-- Non-vacuous weighted optimality and complement duality corollary for
`exists_maxWeight_partiteTwoFreeTMatching` on `(witnessDenseGraph, 3)` in the **inactive**
dense regime (`witnessDenseInactiveWeight`, where `densePotential ... c_H < 0`). -/
theorem witnessDense_inactive_optimality :
    ∃ (M' : Finset E(denseAuxGraph witnessDenseGraph 3 witnessDenseInactiveWeight))
      (Mbar : Finset (Sym2 (Fin 6))),
      IsMinWeightIntervalMatching (denseAuxGraph witnessDenseGraph 3 witnessDenseInactiveWeight)
        (denseLower witnessDenseGraph 3 witnessDenseInactiveWeight)
        (denseUpper witnessDenseGraph 3 witnessDenseInactiveWeight)
        (denseWeight witnessDenseGraph 3 witnessDenseInactiveWeight) M' ∧
      IsMinWeightPartiteCoveringCoTMatching witnessDenseGraph 3 2 (2 * 3 - 2)
        witnessDenseInactiveWeight Mbar ∧
      SimpleGraph.edgeSetWeight witnessDenseInactiveWeight Mbar =
        (denseAuxGraph witnessDenseGraph 3 witnessDenseInactiveWeight).edgeWeightSum
          (denseWeight witnessDenseGraph 3 witnessDenseInactiveWeight) M' ∧
      IsMaxWeightPartiteFreeTMatching witnessDenseGraph 3 2 (2 * 3 - 2)
        witnessDenseInactiveWeight (witnessDenseGraph.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight witnessDenseInactiveWeight
          (witnessDenseGraph.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight witnessDenseInactiveWeight witnessDenseGraph.edgeFinset -
          (denseAuxGraph witnessDenseGraph 3 witnessDenseInactiveWeight).edgeWeightSum
            (denseWeight witnessDenseGraph 3 witnessDenseInactiveWeight) M' :=
  exists_maxWeight_partiteTwoFreeTMatching (by decide) witnessDense_isBounded
    witnessDenseInactiveWeight_nonneg witnessDenseInactiveWeight_vertexInduced

/-- Non-vacuous unweighted dense optimality and active-set characterization for
`(witnessDenseGraph, 3)` under `unitEdgeWeight (Fin 6)`. -/
theorem witnessDense_unweighted_optimality :
    Finset.univ ∈ activeDenseSets witnessDenseGraph 3 (unitEdgeWeight (Fin 6)) ∧
      ∃ (M' : Finset E(denseAuxGraph witnessDenseGraph 3 (unitEdgeWeight (Fin 6))))
        (Mbar : Finset (Sym2 (Fin 6))),
        (∀ N' : Finset E(denseAuxGraph witnessDenseGraph 3 (unitEdgeWeight (Fin 6))),
          (denseAuxGraph witnessDenseGraph 3 (unitEdgeWeight (Fin 6))).IsIntervalMatching
            (denseLower witnessDenseGraph 3 (unitEdgeWeight (Fin 6)))
            (denseUpper witnessDenseGraph 3 (unitEdgeWeight (Fin 6))) N' →
          M'.card ≤ N'.card) ∧
        IsMinWeightPartiteCoveringCoTMatching witnessDenseGraph 3 2 (2 * 3 - 2)
          (unitEdgeWeight (Fin 6)) Mbar ∧
        IsMaxWeightPartiteFreeTMatching witnessDenseGraph 3 2 (2 * 3 - 2)
          (unitEdgeWeight (Fin 6)) (witnessDenseGraph.edgeFinset \ Mbar) := by
  have hact : Finset.univ ∈ activeDenseSets witnessDenseGraph 3 (unitEdgeWeight (Fin 6)) := by
    rw [activeDenseSets_eq_denseSets_of_unit_weight (by decide) witnessDense_isBounded
      (fun _ _ ↦ unitEdgeWeight_apply _), mem_denseSets_iff]
    exact witnessDense_isDenseSet
  obtain ⟨M', Mbar, hM', hmin, _, hmax, _⟩ := exists_maxWeight_partiteTwoFreeTMatching
    (by decide) witnessDense_isBounded (isNonnegWeight_unitEdgeWeight witnessDenseGraph)
    (isPartiteVertexInduced_unitEdgeWeight witnessDenseGraph 3 2)
  have hminC := (dense_isMinWeightIntervalMatching_iff_minCard (by decide) witnessDense_isBounded
    (fun _ _ ↦ unitEdgeWeight_apply _) (M' := M')).mp hM'
  exact ⟨hact, M', Mbar, hminC.2, hmin, hmax⟩

end DenseWitness

end Papers.arxiv_2405_00429
