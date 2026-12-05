module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.WordRAMAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Counterexamples, Graph-Class Separations, and Non-Vacuity Witnesses

This module formalizes the concrete graph examples, graph-class separation claims, and joint
non-vacuity witnesses from Section 1 (`main.tex:152`), Section 2 (Figure 1, `main.tex:224-229`),
Section 4 (Figure 3, `main.tex:527-536`), and Appendix B (Figure 4, `main.tex:571-589`) of Biedl
and Gokhale, "Finding maximum matchings in RDV graphs efficiently" (`arXiv:2406.03632`).

## Main definitions

* `IsDirectedPathGraph`: directed path graphs (`main.tex:235-236, 528`).
* `fourTrampoline`, `star4Tree`, `fourTrampolineRootedRep`, `fourTrampolineBoundedLeafRep`: the
  8-vertex 4-trampoline of Figure 3 (`main.tex:529-535`) and its 2-leaf rooted clique-tree.
* `rdvSeparationGraph`, `rdvSepTree`, `rdvSepRep`: the 7-vertex RDV graph of Figures 1 and 4
  (`main.tex:152, 224-229, 571-589`) and its explicit RDV representation.
* `IsAsteroidalTriple`: asteroidal triples (`main.tex:585-586`).
* `IsComparabilityGraph`, `IsPermutationGraph`: comparability and permutation graphs
  (`main.tex:151, 582-583`).
* `ClosedCircularArc`, `IsCircularArcGraphOn`, `IsCircularArcGraph`: circular-arc representations
  on circularly ordered sets and on `Real.Angle` (`main.tex:151, 588`).

## Main results

* `fourTrampoline_isDirectedPathGraph`, `fourTrampoline_not_isStronglyChordal`,
  `fourTrampoline_not_isRDVGraph`: the 4-trampoline is a directed path graph with `Δ = 2` leaves
  per subtree, but is neither strongly chordal nor an RDV graph (`main.tex:529-530`).
* `fourTrampoline_greedyMatching_card`, `fourTrampoline_greedyMatching_not_isMaximum`: on the
  Figure 3 bottom-up enumeration, Algorithm 1 returns a matching of size `3` leaving `v₄, v₇`
  unmatched, whereas a perfect matching of size `4` exists (`main.tex:534`).
* `isRDVGraph_rdvSeparationGraph`, `rdvSeparationGraph_isAsteroidalTriple`,
  `rdvSeparationGraph_delete_v2_not_comparability`, `rdvSeparationGraph_not_permutation`,
  `rdvSeparationGraph_not_circularArcOn`, `rdvSeparationGraph_not_circularArc`,
  `isCircularArcGraph_rdvSeparationGraph_delete_v2`: Appendix B separation theorems showing that
  the Figure 1/4 graph is an RDV graph with asteroidal triple `{v₁, v₃, v₇}`, neither a
  permutation graph nor a circular-arc graph, while `G \ {v₂}` is circular-arc (`main.tex:571-589`).
* `cycleGraph_four_isPermutationGraph`, `cycleGraph_four_isCircularArcGraph`,
  `cycleGraph_four_not_isRDVGraph`: opposite separation showing `C₄` is both a permutation graph
  and a circular-arc graph, but not an RDV graph (`main.tex:152`).
* `theorem1_joint_witness`, `theorem2_obs1_joint_witness`, `theorem3_wordRAM_joint_witness`,
  `theorem4_wordRAM_joint_witness`: unconditional non-degenerate joint witnesses inhabiting all
  hypotheses of Theorems 1–4 and Observation 1.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.WordRAM

/-! ## Helper: finite rooted trees from parent maps -/

section ParentTree

private theorem getVert_injective_of_isCycle {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have hnod : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hget : ∀ k (hk : k < c.length), c.support.tail[k]'(by omega) = c.getVert (k + 1) :=
    fun k hk ↦ by rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
  have hget0 : c.support.tail[c.length - 1]'(by have := hc.three_le_length; omega) =
      c.getVert 0 := by
    have h3 := hc.three_le_length
    rw [hget (c.length - 1) (by omega), show c.length - 1 + 1 = c.length by omega,
      Walk.getVert_length, Walk.getVert_zero]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · rw [hi0, hj0]
  · subst hi0
    have h3 := hc.three_le_length
    have heq' : c.support.tail[c.length - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [hget0, hget (j - 1) (by omega), show j - 1 + 1 = j by omega, heq]
    have hinj := (List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨c.length - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) heq'
    have := congrArg Fin.val hinj; dsimp only at this; omega
  · subst hj0
    have h3 := hc.three_le_length
    have heq' : c.support.tail[i - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
      rw [hget0, hget (i - 1) (by omega), show i - 1 + 1 = i by omega, heq]
    have hinj := (List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨c.length - 1, by omega⟩) heq'
    have := congrArg Fin.val hinj; dsimp only at this; omega
  · have heq' : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [hget (i - 1) (by omega), hget (j - 1) (by omega),
        show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega, heq]
    have hinj := (List.nodup_iff_injective_getElem.mp hnod)
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) heq'
    have := congrArg Fin.val hinj; dsimp only at this; omega

private theorem isTree_of_parent {m : ℕ} (hm : 0 < m) (par : Fin m → Fin m)
    (hpar : ∀ u : Fin m, u.1 ≠ 0 → (par u).1 < u.1) (T : SimpleGraph (Fin m))
    (hadj : ∀ u v : Fin m, T.Adj u v ↔ (u.1 ≠ 0 ∧ par u = v) ∨ (v.1 ≠ 0 ∧ par v = u)) :
    T.IsTree := by
  have hreach : ∀ u : Fin m, T.Reachable u ⟨0, hm⟩ := by
    intro u
    induction hk : u.1 using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      by_cases h0 : u.1 = 0
      · exact (Fin.ext h0 : u = ⟨0, hm⟩) ▸ Reachable.refl _
      · have hlt : (par u).1 < k := hk ▸ hpar u h0
        have ha : T.Adj u (par u) := (hadj u (par u)).mpr (Or.inl ⟨h0, rfl⟩)
        exact ha.reachable.trans (ih (par u).1 hlt (par u) rfl)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩, fun v c hc ↦ ?_⟩
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h0len : c.getVert 0 = c.getVert c.length :=
    (Walk.getVert_zero c).trans (Walk.getVert_length c).symm
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin c.length ↦
    (c.getVert i.1).1) hne
  let iPrev : Fin c.length := ⟨(k.1 + c.length - 1) % c.length, Nat.mod_lt _ (by omega)⟩
  let iNext : Fin c.length := ⟨(k.1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hnext_adj : T.Adj (c.getVert k.1) (c.getVert iNext.1) := by
    by_cases hlast : k.1 + 1 < c.length
    · have hiN : iNext.1 = k.1 + 1 := Nat.mod_eq_of_lt hlast
      rw [hiN]; exact c.adj_getVert_succ k.2
    · have hk_eq : k.1 + 1 = c.length := by omega
      have hiN : iNext.1 = 0 := by dsimp only [iNext]; rw [hk_eq, Nat.mod_self]
      have hadj_k := c.adj_getVert_succ k.2
      rw [hk_eq] at hadj_k
      rwa [hiN, h0len]
  have hprev_adj : T.Adj (c.getVert k.1) (c.getVert iPrev.1) := by
    by_cases hk0 : k.1 = 0
    · have hiP : iPrev.1 = c.length - 1 := by
        dsimp only [iPrev]; rw [hk0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hiP, hk0, h0len, show c.length = c.length - 1 + 1 by omega]
      exact (c.adj_getVert_succ (by omega)).symm
    · have hiP : iPrev.1 = k.1 - 1 := by
        dsimp only [iPrev]
        rw [show k.1 + c.length - 1 = (k.1 - 1) + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hiP]
      have ha := c.adj_getVert_succ (i := k.1 - 1) (by omega)
      rw [show k.1 - 1 + 1 = k.1 by omega] at ha
      exact ha.symm
  have hlt_of_adj : ∀ j : Fin c.length, T.Adj (c.getVert k.1) (c.getVert j.1) →
      par (c.getVert k.1) = c.getVert j.1 := fun j haj ↦ by
    have hle : (c.getVert j.1).1 ≤ (c.getVert k.1).1 := hkmax j (Finset.mem_univ j)
    have hne' : c.getVert k.1 ≠ c.getVert j.1 := T.ne_of_adj haj
    have hlt : (c.getVert j.1).1 < (c.getVert k.1).1 :=
      lt_of_le_of_ne hle (fun h ↦ hne' (Fin.ext h).symm)
    rcases (hadj _ _).mp haj with ⟨_, hpk⟩ | ⟨hj0, hpj⟩
    · exact hpk
    · have := hpar (c.getVert j.1) hj0; rw [hpj] at this; omega
  have hpeq : c.getVert iPrev.1 = c.getVert iNext.1 :=
    (hlt_of_adj iPrev hprev_adj).symm.trans (hlt_of_adj iNext hnext_adj)
  have hieq : iPrev.1 = iNext.1 := getVert_injective_of_isCycle hc iPrev.2 iNext.2 hpeq
  dsimp only [iPrev, iNext] at hieq
  have hmod_ne : (k.1 + c.length - 1) % c.length ≠ (k.1 + 1) % c.length := by
    by_cases hk0 : k.1 = 0
    · rw [hk0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hkl : k.1 + 1 < c.length
      · rw [show k.1 + c.length - 1 = (k.1 - 1) + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hkl]; omega
      · have hk_eq : k.1 + 1 = c.length := by omega
        rw [show k.1 + c.length - 1 = (k.1 - 1) + c.length by omega,
          Nat.add_mod_right, hk_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  exact hmod_ne hieq

private theorem not_isRDVGraph_of_no_simpleVertex {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hno : ∀ v : V, ¬ IsSimpleVertex G v) : ¬ IsRDVGraph G := by
  intro h
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨U, T, root, ⟨R⟩⟩ := isRDVGraph_iff.mp h
  obtain ⟨v₁, _, hv₁⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun v ↦ T.dist root (R.top v)) Finset.univ_nonempty
  have hmax : ∀ w : V, T.dist root (R.topNode w) ≤ T.dist root (R.topNode v₁) := fun w ↦ by
    simpa only [RDVRep.top_eq_topNode] using hv₁ w (Finset.mem_univ w)
  exact hno v₁ (rdv_max_top_depth_isSimpleVertex R hmax)

end ParentTree

/-! ## Section 4 / Figure 3: The 4-trampoline (`main.tex:527-536`) -/

section FourTrampoline

/-- **Directed path graphs (`main.tex:235-236, 528`)**: graphs admitting a clique-tree `(T, T(v))`
together with an orientation `dir` of the edges of `T` such that every vertex subtree `T(v)` is
the vertex set of a directed path in `(T, dir)`. -/
def IsDirectedPathGraph.{u} {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (U : Type u) (T : SimpleGraph U) (R : CliqueTreeRep G T) (dir : U → U → Prop),
    (∀ u v, dir u v → T.Adj u v) ∧
    (∀ u v, T.Adj u v → dir u v ∨ dir v u) ∧
    (∀ u v, dir u v → ¬dir v u) ∧
    ∀ v : V, ∃ l : List U, l ≠ [] ∧ l.Nodup ∧ l.IsChain dir ∧
      ∀ u : U, u ∈ R.subtree v ↔ u ∈ l

/-- Adjacency predicate for the 8-vertex 4-trampoline of Figure 3 (`main.tex:529-535`).
Vertices `0, 1, 2, 3` correspond to outer vertices `v₁, v₂, v₃, v₄`, and `4, 5, 6, 7` correspond
to the inner 4-clique `v₅, v₆, v₇, v₈`, with `0 ~ {5, 6}`, `1 ~ {4, 6}`, `2 ~ {4, 7}`,
`3 ~ {5, 7}`. -/
private def fourTrampolineAdj (u v : Fin 8) : Bool :=
  (4 ≤ u.1 && 4 ≤ v.1 && u != v) ||
  (u.1 == 0 && (v.1 == 5 || v.1 == 6)) || (v.1 == 0 && (u.1 == 5 || u.1 == 6)) ||
  (u.1 == 1 && (v.1 == 4 || v.1 == 6)) || (v.1 == 1 && (u.1 == 4 || u.1 == 6)) ||
  (u.1 == 2 && (v.1 == 4 || v.1 == 7)) || (v.1 == 2 && (u.1 == 4 || u.1 == 7)) ||
  (u.1 == 3 && (v.1 == 5 || v.1 == 7)) || (v.1 == 3 && (u.1 == 5 || u.1 == 7))

/-- The 8-vertex 4-trampoline of Figure 3 (`main.tex:529-535`). -/
def fourTrampoline : SimpleGraph (Fin 8) where
  Adj u v := fourTrampolineAdj u v = true
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all [fourTrampolineAdj]⟩
  loopless := ⟨by intro u; fin_cases u <;> simp [fourTrampolineAdj]⟩

private local instance instDecidableRelFourTrampolineAdj : DecidableRel fourTrampoline.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fourTrampolineAdj u v = true))

/-- The 5-node star host tree `K_{1,4}` rooted at `0` with leaves `1, 2, 3, 4` (Figure 3). -/
def star4Tree : SimpleGraph (Fin 5) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

theorem star4Tree_isTree : star4Tree.IsTree :=
  isTree_of_parent (by decide) (fun _ ↦ 0) (fun u hu ↦ by omega) star4Tree fun u v ↦ by
    change ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)) ↔
      (u.1 ≠ 0 ∧ (0 : Fin 5) = v) ∨ (v.1 ≠ 0 ∧ (0 : Fin 5) = u)
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact Or.inr ⟨hv, Fin.ext hu.symm⟩
      · exact Or.inl ⟨hu, Fin.ext hv.symm⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact Or.inr ⟨by rw [← hv]; rfl, hu⟩
      · exact Or.inl ⟨by rw [← hu]; rfl, hv⟩

private theorem star4Tree_isAncestor_iff (u v : Fin 5) :
    star4Tree_isTree.IsAncestor (0 : Fin 5) u v ↔ u = 0 ∨ u = v := by
  constructor
  · intro h
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · by_cases hv0 : v = 0
      · subst hv0
        exact Or.inl (star4Tree_isTree.isAncestor_antisymm h
          (star4Tree_isTree.isAncestor_root 0 u))
      · have h0v : star4Tree.Adj 0 v := Or.inl ⟨rfl, fun h' ↦ hv0 (Fin.ext h')⟩
        have hpath : star4Tree_isTree.uniquePath 0 v = Walk.cons h0v Walk.nil :=
          (star4Tree_isTree.uniquePath_eq_of_isPath
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [Ne.symm hv0]))).symm
        have hmem : u ∈ (star4Tree_isTree.uniquePath 0 v).support := h
        rw [hpath] at hmem
        simpa [Walk.support_cons, Walk.support_nil] using hmem
  · rintro (rfl | rfl)
    · exact star4Tree_isTree.isAncestor_root 0 v
    · exact star4Tree_isTree.isAncestor_refl 0 u

private theorem star4Tree_dist_zero (u : Fin 5) :
    star4Tree.dist 0 u = if u = 0 then 0 else 1 := by
  split_ifs with h0
  · subst h0; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, fun h ↦ h0 (Fin.ext h)⟩)

private def fourTrampolineLeaves : Fin 8 → Finset (Fin 5)
  | 0 => {1}
  | 1 => {3}
  | 2 => {2}
  | 3 => {4}
  | 4 => {2, 3}
  | 5 => {1, 4}
  | 6 => {1, 3}
  | 7 => {2, 4}

private def fourTrampolineSubtree (v : Fin 8) : Set (Fin 5) :=
  if v.1 < 4 then (fourTrampolineLeaves v : Set (Fin 5))
  else insert 0 (fourTrampolineLeaves v : Set (Fin 5))

private def fourTrampolineTop : Fin 8 → Fin 5
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 4
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0

private theorem star4_connected_singleton (a : Fin 5) :
    (star4Tree.induce ({a} : Set (Fin 5))).Connected := by
  have : Nonempty ({a} : Set (Fin 5)) := ⟨⟨a, rfl⟩⟩
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact Reachable.refl _⟩

private theorem star4_connected_of_zero_mem {S : Set (Fin 5)} (h0 : (0 : Fin 5) ∈ S) :
    (star4Tree.induce S).Connected := by
  have : Nonempty S := ⟨⟨0, h0⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hto0 : ∀ z : S, (star4Tree.induce S).Reachable z ⟨0, h0⟩ := fun z ↦ by
    by_cases hz : z.1 = 0
    · exact (Subtype.ext hz : z = ⟨0, h0⟩) ▸ Reachable.refl _
    · exact (SimpleGraph.induce_adj.mpr (Or.inr ⟨rfl, fun h ↦ hz (Fin.ext h)⟩)).reachable
  exact (hto0 x).trans (hto0 y).symm

/-- Rooted clique-tree representation of `fourTrampoline` on `star4Tree` (Figure 3). -/
def fourTrampolineRootedRep : RootedCliqueTreeRep fourTrampoline star4Tree 0 where
  isTree := star4Tree_isTree
  subtree := fourTrampolineSubtree
  subtree_connected
    | 0 => by rw [show fourTrampolineSubtree 0 = {1} by
        simp [fourTrampolineSubtree, fourTrampolineLeaves]]; exact star4_connected_singleton 1
    | 1 => by rw [show fourTrampolineSubtree 1 = {3} by
        simp [fourTrampolineSubtree, fourTrampolineLeaves]]; exact star4_connected_singleton 3
    | 2 => by rw [show fourTrampolineSubtree 2 = {2} by
        simp [fourTrampolineSubtree, fourTrampolineLeaves]]; exact star4_connected_singleton 2
    | 3 => by rw [show fourTrampolineSubtree 3 = {4} by
        simp [fourTrampolineSubtree, fourTrampolineLeaves]]; exact star4_connected_singleton 4
    | 4 => star4_connected_of_zero_mem (by simp [fourTrampolineSubtree])
    | 5 => star4_connected_of_zero_mem (by simp [fourTrampolineSubtree])
    | 6 => star4_connected_of_zero_mem (by simp [fourTrampolineSubtree])
    | 7 => star4_connected_of_zero_mem (by simp [fourTrampolineSubtree])
  adj_iff u v := by
    fin_cases u <;> fin_cases v <;>
      simp [fourTrampoline, fourTrampolineAdj, fourTrampolineSubtree, fourTrampolineLeaves,
        Set.Nonempty]

private theorem fourTrampolineRootedRep_top (v : Fin 8) :
    fourTrampolineRootedRep.top v = fourTrampolineTop v := by
  symm
  apply fourTrampolineRootedRep.eq_top_of_mem_of_isAncestor v
  · fin_cases v <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves,
      fourTrampolineTop]
  · intro u hu
    change star4Tree_isTree.IsAncestor 0 (fourTrampolineTop v) u
    rw [star4Tree_isAncestor_iff]
    fin_cases v <;>
      simp_all [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves,
        fourTrampolineTop]

/-- The 2-leaf rooted clique-tree representation of `fourTrampoline` on `star4Tree`
(`main.tex:529-535`). -/
def fourTrampolineBoundedLeafRep :
    BoundedLeafCliqueTreeRep fourTrampoline star4Tree 0 2 where
  toRootedCliqueTreeRep := fourTrampolineRootedRep
  leaves := fourTrampolineLeaves
  leaves_nonempty v := by fin_cases v <;> simp [fourTrampolineLeaves]
  leaves_card_le v := by fin_cases v <;> decide
  leaves_subset v := by
    fin_cases v <;> intro x hx <;>
      simp_all [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]
  subtree_eq_biUnion_paths v := by
    ext u
    simp only [Set.mem_iUnion, mem_downwardPath_iff, fourTrampolineRootedRep_top]
    dsimp only [fourTrampolineRootedRep]
    simp only [star4Tree_isAncestor_iff]
    fin_cases v <;> fin_cases u <;>
      simp [fourTrampolineSubtree, fourTrampolineLeaves, fourTrampolineTop]

/-- The identity ordering `v₁, …, v₈` is a bottom-up enumeration of `fourTrampolineBoundedLeafRep`
(depths `1, 1, 1, 1, 0, 0, 0, 0`, `main.tex:534`). -/
theorem fourTrampoline_bottomUp :
    fourTrampolineBoundedLeafRep.IsBottomUpOrder (Equiv.refl (Fin 8)) := by
  rw [RootedCliqueTreeRep.isBottomUpOrder_iff]
  intro i j hij
  change star4Tree.dist 0 (fourTrampolineRootedRep.top j) ≤
    star4Tree.dist 0 (fourTrampolineRootedRep.top i)
  rw [fourTrampolineRootedRep_top, fourTrampolineRootedRep_top, star4Tree_dist_zero,
    star4Tree_dist_zero]
  fin_cases i <;> fin_cases j <;> simp_all [fourTrampolineTop]

/-- **Section 4 (`main.tex:529`)**: The 4-trampoline is a directed path graph (orienting `star4Tree`
as `1 → 0`, `2 → 0`, `0 → 3`, `0 → 4`). -/
theorem fourTrampoline_isDirectedPathGraph : IsDirectedPathGraph fourTrampoline := by
  let dir : Fin 5 → Fin 5 → Prop := fun a b ↦
    (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4)
  refine ⟨Fin 5, star4Tree, fourTrampolineRootedRep.toCliqueTreeRep, dir, ?_, ?_, ?_, ?_⟩
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [dir, star4Tree]
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [dir, star4Tree]
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [dir]
  · intro v
    fin_cases v
    · exact ⟨[1], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[3], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[2], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[4], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[2, 0, 3], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[1, 0, 4], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[1, 0, 3], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩
    · exact ⟨[2, 0, 4], by decide, by decide, by simp [dir], fun u ↦ by
        fin_cases u <;> simp [fourTrampolineRootedRep, fourTrampolineSubtree, fourTrampolineLeaves]⟩

/-- Exact greedy matching pairs on `fourTrampoline` under the Figure 3 bottom-up order:
`{(v₁, v₆), (v₂, v₅), (v₃, v₈)}` (`{(0, 5), (1, 4), (2, 7)}`), leaving `v₄` and `v₇` unmatched
(`main.tex:534`). -/
theorem fourTrampoline_greedyPairsOn_eq :
    greedyPairsOn fourTrampoline (List.finRange 8) = {(0, 5), (1, 4), (2, 7)} := by
  have hrange : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hrange]
  have hf0 : firstAdj fourTrampoline 0 [1, 2, 3, 4, 5, 6, 7] = some 5 :=
    firstAdj_eq_some_iff.mpr ⟨[1, 2, 3, 4], [6, 7], rfl,
      by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl | rfl | rfl <;> decide, by decide⟩
  rw [greedyPairsOn_cons_some fourTrampoline 0 5 [1, 2, 3, 4, 5, 6, 7]
    (by decide) (by decide) hf0]
  have he1 : ([1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).erase 5 = [1, 2, 3, 4, 6, 7] := by decide
  rw [he1]
  have hf1 : firstAdj fourTrampoline 1 [2, 3, 4, 6, 7] = some 4 :=
    firstAdj_eq_some_iff.mpr ⟨[2, 3], [6, 7], rfl,
      by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl <;> decide, by decide⟩
  rw [greedyPairsOn_cons_some fourTrampoline 1 4 [2, 3, 4, 6, 7] (by decide) (by decide) hf1]
  have he2 : ([2, 3, 4, 6, 7] : List (Fin 8)).erase 4 = [2, 3, 6, 7] := by decide
  rw [he2]
  have hf2 : firstAdj fourTrampoline 2 [3, 6, 7] = some 7 :=
    firstAdj_eq_some_iff.mpr ⟨[3, 6], [], rfl,
      by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl <;> decide, by decide⟩
  rw [greedyPairsOn_cons_some fourTrampoline 2 7 [3, 6, 7] (by decide) (by decide) hf2]
  have he3 : ([3, 6, 7] : List (Fin 8)).erase 7 = [3, 6] := by decide
  rw [he3]
  rw [greedyPairsOn_cons_none fourTrampoline 3 [6]
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; decide)]
  rw [greedyPairsOn_cons_none fourTrampoline 6 [] (by simp)]
  have hnil : greedyPairsOn fourTrampoline [] = ∅ := by
    rw [← delayedGreedyPairsOn_eq_greedyPairsOn _ [] List.Pairwise.nil,
      delayedGreedyPairsOn_eq_fold_fst, delayedGreedyFold_nil]
  rw [hnil]
  ext p; simp

/-- **Figure 3 (`main.tex:534`)**: Algorithm 1 on `fourTrampoline` with the Figure 3 bottom-up
enumeration returns a matching of cardinality `3`, leaving `v₄` (`3`) and `v₇` (`6`) unmatched. -/
theorem fourTrampoline_greedyMatching_card :
    (greedyMatching fourTrampoline (Equiv.refl (Fin 8))).edgeSet.ncard = 3 := by
  rw [ncard_edgeSet_greedyMatching]
  have hcomap : fourTrampoline.comap (Equiv.refl (Fin 8)) = fourTrampoline := by
    ext u v; rfl
  rw [hcomap, fourTrampoline_greedyPairsOn_eq]
  decide

/-- The perfect matching `{(v₁, v₆), (v₂, v₇), (v₃, v₅), (v₄, v₈)}` of size `4` in the
4-trampoline (`main.tex:534`). -/
def fourTrampolinePerfectMatching : fourTrampoline.Subgraph :=
  subgraphOfPairs fourTrampoline {(0, 5), (1, 6), (2, 4), (3, 7)} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide)

theorem fourTrampolinePerfectMatching_isMatching : fourTrampolinePerfectMatching.IsMatching := by
  have hmp : IsMatchingPairs fourTrampoline {(0, 5), (1, 6), (2, 4), (3, 7)} := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    · intro p hp q hq hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  exact hmp.isMatching

theorem fourTrampolinePerfectMatching_card :
    fourTrampolinePerfectMatching.edgeSet.ncard = 4 := by
  have hmp : IsMatchingPairs fourTrampoline {(0, 5), (1, 6), (2, 4), (3, 7)} := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    · intro p hp q hq hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  rw [fourTrampolinePerfectMatching, hmp.ncard_edgeSet]
  decide

/-- **Section 4 / Figure 3 (`main.tex:530, 534`)**: On the 4-trampoline with its Figure 3 bottom-up
enumeration, the greedy algorithm fails to return a maximum matching. -/
theorem fourTrampoline_greedyMatching_not_isMaximum :
    ¬ (greedyMatching fourTrampoline (Equiv.refl (Fin 8))).IsMaximumMatching := by
  intro hmax
  have hle := hmax.2 fourTrampolinePerfectMatching fourTrampolinePerfectMatching_isMatching
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    fourTrampoline_greedyMatching_card, fourTrampolinePerfectMatching_card] at hle
  norm_cast at hle

/-- No vertex of the 4-trampoline is simple (`Farber 1983`, `main.tex:529`). -/
theorem fourTrampoline_no_simpleVertex (v : Fin 8) : ¬ IsSimpleVertex fourTrampoline v := by
  intro hv
  fin_cases v
  · rcases hv.comparable (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 0 5)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 0 6))) with h56 | h65
    · have := h56 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 5 3)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
    · have := h65 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 6 1)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
  · rcases hv.comparable (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 1 4)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 1 6))) with h46 | h64
    · have := h46 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 4 2)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
    · have := h64 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 6 0)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
  · rcases hv.comparable (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 2 4)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 2 7))) with h47 | h74
    · have := h47 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 4 1)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
    · have := h74 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 7 3)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
  · rcases hv.comparable (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 3 5)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 3 7))) with h57 | h75
    · have := h57 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 5 0)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
    · have := h75 (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 7 2)))
      rcases mem_closedNeighborSet.mp this with h | h <;> exact absurd h (by decide)
  · have hcl := hv.isClique_closedNeighborSet
    have := hcl (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 4 1)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 4 2))) (by decide)
    exact absurd this (by decide)
  · have hcl := hv.isClique_closedNeighborSet
    have := hcl (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 5 0)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 5 3))) (by decide)
    exact absurd this (by decide)
  · have hcl := hv.isClique_closedNeighborSet
    have := hcl (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 6 0)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 6 1))) (by decide)
    exact absurd this (by decide)
  · have hcl := hv.isClique_closedNeighborSet
    have := hcl (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 7 2)))
      (mem_closedNeighborSet.mpr (Or.inr (by decide : fourTrampoline.Adj 7 3))) (by decide)
    exact absurd this (by decide)

/-- **Section 4 (`main.tex:529`)**: The 4-trampoline is not strongly chordal (its outer-inner
8-cycle `v₁-v₆-v₄-v₈-v₃-v₅-v₂-v₇-v₁` has no odd chord). -/
theorem fourTrampoline_not_isStronglyChordal : ¬ IsStronglyChordal fourTrampoline := by
  intro hsc
  let c : fourTrampoline.Walk 0 0 :=
    Walk.cons (by decide : fourTrampoline.Adj 0 5)
      (Walk.cons (by decide : fourTrampoline.Adj 5 3)
        (Walk.cons (by decide : fourTrampoline.Adj 3 7)
          (Walk.cons (by decide : fourTrampoline.Adj 7 2)
            (Walk.cons (by decide : fourTrampoline.Adj 2 4)
              (Walk.cons (by decide : fourTrampoline.Adj 4 1)
                (Walk.cons (by decide : fourTrampoline.Adj 1 6)
                  (Walk.cons (by decide : fourTrampoline.Adj 6 0) Walk.nil)))))))
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by decide⟩, by simp [c], by decide⟩
  have hodd : HasOddChord c := hsc.hasOddChord_of_isCycle hcyc ⟨4, rfl⟩ (by simp [c])
  obtain ⟨i, j, hij, hj, ⟨k, hk⟩, hadj, hne⟩ := hasOddChord_iff.mp hodd
  have hlen : c.length = 8 := rfl
  rw [hlen] at hj
  have hi : i < 8 := Nat.lt_trans hij hj
  interval_cases i <;> interval_cases j <;>
    first
    | omega
    | (exfalso; revert hadj hne; decide)

/-- **Section 4 (`main.tex:529`)**: The 4-trampoline is not an RDV graph. -/
theorem fourTrampoline_not_isRDVGraph : ¬ IsRDVGraph fourTrampoline :=
  not_isRDVGraph_of_no_simpleVertex fourTrampoline_no_simpleVertex

end FourTrampoline

/-! ## Appendix B & Figures 1, 4: Graph-class separations (`main.tex:152, 571-589`) -/

section GraphClassSeparations

/-- Adjacency predicate for the 7-vertex RDV graph of Figures 1 and 4 (`main.tex:224-229, 576-589`).
Vertices `0..6` correspond to `v₁..v₇`, with triangle `{3, 4, 5}` (`v₄, v₅, v₆`), pendants `0-3`,
`2-4`, `6-5`, and tail edge `0-1` (`v₁-v₂`). -/
private def rdvSepAdj (u v : Fin 7) : Bool :=
  (u.1 == 0 && (v.1 == 1 || v.1 == 3)) || (v.1 == 0 && (u.1 == 1 || u.1 == 3)) ||
  (u.1 == 2 && v.1 == 4) || (v.1 == 2 && u.1 == 4) ||
  (u.1 == 6 && v.1 == 5) || (v.1 == 6 && u.1 == 5) ||
  (3 ≤ u.1 && u.1 ≤ 5 && 3 ≤ v.1 && v.1 ≤ 5 && u != v)

/-- The 7-vertex RDV graph of Figures 1 and 4 (`main.tex:152, 224-229, 571-589`). -/
def rdvSeparationGraph : SimpleGraph (Fin 7) where
  Adj u v := rdvSepAdj u v = true
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all [rdvSepAdj]⟩
  loopless := ⟨by intro u; fin_cases u <;> simp [rdvSepAdj]⟩

private local instance instDecidableRelRdvSepAdj : DecidableRel rdvSeparationGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (rdvSepAdj u v = true))

private def rdvSepPar : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1

/-- The 5-node rooted host tree for `rdvSeparationGraph`: root `0`, children `1, 2, 3`, and
child `4` of `1`. -/
def rdvSepTree : SimpleGraph (Fin 5) where
  Adj u v := (u.1 ≠ 0 ∧ rdvSepPar u = v) ∨ (v.1 ≠ 0 ∧ rdvSepPar v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by intro u; fin_cases u <;> simp [rdvSepPar]⟩

theorem rdvSepTree_isTree : rdvSepTree.IsTree :=
  isTree_of_parent (by decide) rdvSepPar (by intro u hu; fin_cases u <;> simp_all [rdvSepPar])
    rdvSepTree (fun _ _ ↦ Iff.rfl)

private theorem rdvSepTree_isAncestor_iff (u v : Fin 5) :
    rdvSepTree_isTree.IsAncestor (0 : Fin 5) u v ↔
      u = 0 ∨ u = v ∨ (u = 1 ∧ v = 4) := by
  have hpath : ∀ w : Fin 5, (rdvSepTree_isTree.uniquePath 0 w).support =
      match w with | 0 => [0] | 1 => [0, 1] | 2 => [0, 2] | 3 => [0, 3] | 4 => [0, 1, 4]
    | 0 => by rw [(rdvSepTree_isTree.uniquePath_eq_of_isPath Walk.IsPath.nil).symm]; rfl
    | 1 => by
      rw [(rdvSepTree_isTree.uniquePath_eq_of_isPath
        (Walk.IsPath.cons Walk.IsPath.nil (by decide : (0 : Fin 5) ∉ (Walk.nil (G := rdvSepTree)
          (u := 1)).support) (h := Or.inr ⟨by decide, rfl⟩))).symm]; rfl
    | 2 => by
      rw [(rdvSepTree_isTree.uniquePath_eq_of_isPath
        (Walk.IsPath.cons Walk.IsPath.nil (by decide : (0 : Fin 5) ∉ (Walk.nil (G := rdvSepTree)
          (u := 2)).support) (h := Or.inr ⟨by decide, rfl⟩))).symm]; rfl
    | 3 => by
      rw [(rdvSepTree_isTree.uniquePath_eq_of_isPath
        (Walk.IsPath.cons Walk.IsPath.nil (by decide : (0 : Fin 5) ∉ (Walk.nil (G := rdvSepTree)
          (u := 3)).support) (h := Or.inr ⟨by decide, rfl⟩))).symm]; rfl
    | 4 => by
      let p : rdvSepTree.Walk 0 4 :=
        Walk.cons (Or.inr ⟨by decide, rfl⟩) (Walk.cons (Or.inr ⟨by decide, rfl⟩) Walk.nil)
      have hp : p.IsPath :=
        Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by decide)) (by decide)
      rw [(rdvSepTree_isTree.uniquePath_eq_of_isPath hp).symm]; rfl
  rw [IsTree.isAncestor_def, hpath v]
  fin_cases v <;> fin_cases u <;> simp

private theorem rdvSepTree_dist_zero :
    ∀ u : Fin 5, rdvSepTree.dist 0 u = match u with | 0 => 0 | 4 => 2 | _ => 1
  | 0 => SimpleGraph.dist_self
  | 1 => SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨by decide, rfl⟩)
  | 2 => SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨by decide, rfl⟩)
  | 3 => SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨by decide, rfl⟩)
  | 4 => by
    change rdvSepTree.dist 0 4 = 2
    apply le_antisymm
    · let p : rdvSepTree.Walk 0 4 :=
        Walk.cons (Or.inr ⟨by decide, rfl⟩) (Walk.cons (Or.inr ⟨by decide, rfl⟩) Walk.nil)
      exact SimpleGraph.dist_le p
    · by_contra hlt
      push Not at hlt
      have hreach : rdvSepTree.Reachable 0 4 := rdvSepTree_isTree.1 0 4
      have hpos : 0 < rdvSepTree.dist 0 4 :=
        Nat.pos_of_ne_zero fun h0 ↦ absurd ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
          h0).resolve_right (not_not.mpr hreach)) (by decide)
      have h1 : rdvSepTree.dist 0 4 = 1 := by omega
      have hadj : rdvSepTree.Adj 0 4 := SimpleGraph.dist_eq_one_iff_adj.mp h1
      rcases hadj with ⟨h0, _⟩ | ⟨_, hpar⟩
      · exact h0 rfl
      · exact absurd hpar (by decide)

private def rdvSepTop : Fin 7 → Fin 5
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 3

private def rdvSepBot : Fin 7 → Fin 5
  | 0 => 4
  | 1 => 4
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 3

/-- Explicit RDV representation of `rdvSeparationGraph` on `rdvSepTree` (Figure 1). -/
def rdvSepRep : RDVRep rdvSeparationGraph rdvSepTree 0 :=
  RDVRep.ofTopBot rdvSepTree_isTree 0 rdvSepTop rdvSepBot
    (fun v ↦ by
      rw [rdvSepTree_isAncestor_iff]
      fin_cases v <;> simp [rdvSepTop, rdvSepBot])
    (fun u v ↦ by
      simp only [Set.Nonempty, Set.mem_inter_iff, mem_downwardPath_iff, rdvSepTree_isAncestor_iff]
      fin_cases u <;> fin_cases v <;>
        (simp only [rdvSeparationGraph, rdvSepAdj, rdvSepTop, rdvSepBot]; decide))

/-- **Figure 1 (`main.tex:227`)**: `rdvSeparationGraph` is an RDV graph. -/
theorem isRDVGraph_rdvSeparationGraph : IsRDVGraph rdvSeparationGraph :=
  isRDVGraph_iff.mpr ⟨Fin 5, rdvSepTree, 0, ⟨rdvSepRep⟩⟩

/-- **Asteroidal triple (`main.tex:585-586`)**: three pairwise distinct vertices `x, y, z` such
that any two can be joined by a walk avoiding the closed neighborhood of the third. -/
def IsAsteroidalTriple {V : Type*} (G : SimpleGraph V) (x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
  (∃ p : G.Walk x y, ∀ w ∈ p.support, w ∉ closedNeighborSet G z) ∧
  (∃ p : G.Walk y z, ∀ w ∈ p.support, w ∉ closedNeighborSet G x) ∧
  (∃ p : G.Walk z x, ∀ w ∈ p.support, w ∉ closedNeighborSet G y)

/-- **Appendix B (`main.tex:585-586`)**: `{v₁, v₃, v₇}` (`{0, 2, 6}`) is an asteroidal triple in
`rdvSeparationGraph`. -/
theorem rdvSeparationGraph_isAsteroidalTriple :
    IsAsteroidalTriple rdvSeparationGraph 0 2 6 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨Walk.cons (by decide : rdvSeparationGraph.Adj 0 3)
      (Walk.cons (by decide : rdvSeparationGraph.Adj 3 4)
        (Walk.cons (by decide : rdvSeparationGraph.Adj 4 2) Walk.nil)), fun w hw hmem ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases mem_closedNeighborSet.mp hmem with rfl | hadj
    · rcases hw with h | h | h | h <;> exact absurd h (by decide)
    · rcases hw with rfl | rfl | rfl | rfl <;> exact absurd hadj (by decide)
  · refine ⟨Walk.cons (by decide : rdvSeparationGraph.Adj 2 4)
      (Walk.cons (by decide : rdvSeparationGraph.Adj 4 5)
        (Walk.cons (by decide : rdvSeparationGraph.Adj 5 6) Walk.nil)), fun w hw hmem ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases mem_closedNeighborSet.mp hmem with rfl | hadj
    · rcases hw with h | h | h | h <;> exact absurd h (by decide)
    · rcases hw with rfl | rfl | rfl | rfl <;> exact absurd hadj (by decide)
  · refine ⟨Walk.cons (by decide : rdvSeparationGraph.Adj 6 5)
      (Walk.cons (by decide : rdvSeparationGraph.Adj 5 3)
        (Walk.cons (by decide : rdvSeparationGraph.Adj 3 0) Walk.nil)), fun w hw hmem ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases mem_closedNeighborSet.mp hmem with rfl | hadj
    · rcases hw with h | h | h | h <;> exact absurd h (by decide)
    · rcases hw with rfl | rfl | rfl | rfl <;> exact absurd hadj (by decide)

/-! ### Comparability and permutation graphs (`main.tex:151, 582-583`) -/

/-- A graph `G` is a *comparability graph* (`main.tex:582`) if it is the comparability graph of a
partial order on its vertex set. -/
def IsComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ po : PartialOrder V, ∀ u v : V, G.Adj u v ↔ @LT.lt V po.toLT u v ∨ @LT.lt V po.toLT v u

/-- A graph `G` is a *permutation graph* (`main.tex:151, 583`) if its edges are the inversions
between two linear orders on its vertex set. -/
def IsPermutationGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ lo₁ lo₂ : LinearOrder V, ∀ u v : V,
    G.Adj u v ↔ (@LT.lt V lo₁.toLT u v ∧ @LT.lt V lo₂.toLT v u) ∨
      (@LT.lt V lo₁.toLT v u ∧ @LT.lt V lo₂.toLT u v)

/-- Every permutation graph is a comparability graph (`main.tex:583`). -/
theorem IsPermutationGraph.isComparabilityGraph {V : Type*} {G : SimpleGraph V}
    (h : IsPermutationGraph G) : IsComparabilityGraph G := by
  obtain ⟨lo₁, lo₂, hadj⟩ := h
  let lt' : V → V → Prop := fun u v ↦ @LT.lt V lo₁.toLT u v ∧ @LT.lt V lo₂.toLT v u
  let le' : V → V → Prop := fun u v ↦ u = v ∨ lt' u v
  let po : PartialOrder V :=
    { le := le'
      lt := lt'
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | ⟨h1, h2⟩
        · exact hbc
        · rcases hbc with rfl | ⟨h3, h4⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨@lt_trans V lo₁.toPreorder _ _ _ h1 h3,
              @lt_trans V lo₂.toPreorder _ _ _ h4 h2⟩
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro hab
          refine ⟨Or.inr hab, ?_⟩
          rintro (rfl | hba)
          · exact @lt_irrefl V lo₁.toPreorder _ hab.1
          · exact @lt_asymm V lo₁.toPreorder _ _ hab.1 hba.1
        · rintro ⟨rfl | hab, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · exact hab
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | h1
        · rfl
        · rcases hba with rfl | h2
          · rfl
          · exact (@lt_asymm V lo₁.toPreorder _ _ h1.1 h2.1).elim }
  exact ⟨po, hadj⟩

/-- Comparability graphs are hereditary (closed under induced subgraphs, `main.tex:583`). -/
theorem IsComparabilityGraph.induce {V : Type*} {G : SimpleGraph V} (S : Set V)
    (h : IsComparabilityGraph G) : IsComparabilityGraph (G.induce S) := by
  obtain ⟨po, hadj⟩ := h
  exact ⟨@Subtype.partialOrder V po (· ∈ S), fun u v ↦ hadj u.1 v.1⟩

/-- **Appendix B (`main.tex:582`, Golumbic Fig. 5.1)**: `G \ {v₂}` is not a comparability graph. -/
theorem rdvSeparationGraph_delete_v2_not_comparability :
    ¬ IsComparabilityGraph (rdvSeparationGraph.induce {v : Fin 7 | v ≠ 1}) := by
  rintro ⟨po, hadj⟩
  let lt' := @LT.lt {v : Fin 7 // v ≠ 1} po.toLT
  have hirr : ∀ x, ¬ lt' x x := @lt_irrefl _ po.toPreorder
  have htr : ∀ x y z, lt' x y → lt' y z → lt' x z := @lt_trans _ po.toPreorder
  have hasym : ∀ x y, lt' x y → ¬ lt' y x := @lt_asymm _ po.toPreorder
  have hP3 : ∀ x y z : {v : Fin 7 // v ≠ 1},
      rdvSeparationGraph.Adj x.1 y.1 → rdvSeparationGraph.Adj y.1 z.1 →
      ¬ rdvSeparationGraph.Adj x.1 z.1 → (lt' x y ↔ lt' z y) := by
    intro x y z hxy hyz hnxz
    have h1 := (hadj x y).mp hxy
    have h2 := (hadj y z).mp hyz
    have h3 : ¬ (lt' x z ∨ lt' z x) := fun h ↦ hnxz ((hadj x z).mpr h)
    constructor
    · intro hlt
      rcases h2 with hyz' | hzy'
      · exact (h3 (Or.inl (htr x y z hlt hyz'))).elim
      · exact hzy'
    · intro hlt
      rcases h1 with hxy' | hyx'
      · exact hxy'
      · exact (h3 (Or.inr (htr z y x hlt hyx'))).elim
  let v0 : {v : Fin 7 // v ≠ 1} := ⟨0, by decide⟩
  let v2 : {v : Fin 7 // v ≠ 1} := ⟨2, by decide⟩
  let v3 : {v : Fin 7 // v ≠ 1} := ⟨3, by decide⟩
  let v4 : {v : Fin 7 // v ≠ 1} := ⟨4, by decide⟩
  let v5 : {v : Fin 7 // v ≠ 1} := ⟨5, by decide⟩
  let v6 : {v : Fin 7 // v ≠ 1} := ⟨6, by decide⟩
  have h3_eq : lt' v4 v3 ↔ lt' v5 v3 :=
    (hP3 v0 v3 v4 (by decide) (by decide) (by decide)).symm.trans
      (hP3 v0 v3 v5 (by decide) (by decide) (by decide))
  have h4_eq : lt' v3 v4 ↔ lt' v5 v4 :=
    (hP3 v2 v4 v3 (by decide) (by decide) (by decide)).symm.trans
      (hP3 v2 v4 v5 (by decide) (by decide) (by decide))
  have h5_eq : lt' v3 v5 ↔ lt' v4 v5 :=
    (hP3 v6 v5 v3 (by decide) (by decide) (by decide)).symm.trans
      (hP3 v6 v5 v4 (by decide) (by decide) (by decide))
  have h34 : lt' v3 v4 ∨ lt' v4 v3 := (hadj v3 v4).mp (by decide)
  have h45 : lt' v4 v5 ∨ lt' v5 v4 := (hadj v4 v5).mp (by decide)
  have h35 : lt' v3 v5 ∨ lt' v5 v3 := (hadj v3 v5).mp (by decide)
  rcases h34 with h34 | h43
  · have h54 : lt' v5 v4 := h4_eq.mp h34
    have h45' : ¬ lt' v4 v5 := hasym _ _ h54
    have h35' : ¬ lt' v3 v5 := fun h ↦ h45' (h5_eq.mp h)
    have h53 : lt' v5 v3 := h35.resolve_left h35'
    exact hasym _ _ h34 (h3_eq.mpr h53)
  · have h53 : lt' v5 v3 := h3_eq.mp h43
    have h35' : ¬ lt' v3 v5 := hasym _ _ h53
    have h45' : ¬ lt' v4 v5 := fun h ↦ h35' (h5_eq.mpr h)
    have h54 : lt' v5 v4 := h45.resolve_left h45'
    exact hasym _ _ h43 (h4_eq.mpr h54)

/-- **Appendix B (`main.tex:582-583`)**: `rdvSeparationGraph` is not a comparability graph. -/
theorem rdvSeparationGraph_not_comparability : ¬ IsComparabilityGraph rdvSeparationGraph :=
  fun h ↦ rdvSeparationGraph_delete_v2_not_comparability (h.induce _)

/-- **Appendix B (`main.tex:152, 583`)**: `rdvSeparationGraph` is not a permutation graph. -/
theorem rdvSeparationGraph_not_permutation : ¬ IsPermutationGraph rdvSeparationGraph :=
  fun h ↦ rdvSeparationGraph_not_comparability h.isComparabilityGraph

/-! ### Circular-arc graphs (`main.tex:151, 588`) -/

/-- A nonempty closed arc on a circularly ordered set `S`: either a singleton `{a}`, a proper
closed circular interval `Set.cIcc a b` (`a ≠ b`), or the full circle `Set.univ`. -/
inductive ClosedCircularArc (S : Type*) where
  | singleton (a : S)
  | proper (a b : S) (hne : a ≠ b)
  | full

/-- The underlying point set of a `ClosedCircularArc`. -/
def ClosedCircularArc.carrier {S : Type*} [CircularOrder S] : ClosedCircularArc S → Set S
  | .singleton a => {a}
  | .proper a b _ => Set.cIcc a b
  | .full => Set.univ

theorem ClosedCircularArc.carrier_nonempty {S : Type*} [CircularOrder S] [Nonempty S]
    (A : ClosedCircularArc S) : A.carrier.Nonempty := by
  cases A with
  | singleton a => exact ⟨a, rfl⟩
  | proper a b _ => exact ⟨a, Set.left_mem_cIcc a b⟩
  | full => exact Set.univ_nonempty

/-- A graph `G` is a *circular-arc graph on `S`* if it is the intersection graph of nonempty
closed circular arcs in `(S, CircularOrder)`. -/
def IsCircularArcGraphOn {V : Type*} (G : SimpleGraph V) (S : Type*) [CircularOrder S] : Prop :=
  ∃ X : V → ClosedCircularArc S, ∀ u v : V,
    G.Adj u v ↔ u ≠ v ∧ ((X u).carrier ∩ (X v).carrier).Nonempty

/-- A graph `G` is a *circular-arc graph* (`main.tex:151, 588`) if it admits a circular-arc
representation on the standard circle `Real.Angle` (`ℝ / 2πℤ`). -/
abbrev IsCircularArcGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsCircularArcGraphOn G Real.Angle

/-- Cutting a circular order `S` at a basepoint `q` defines a linear order on `{x : S // x ≠ q}`
via `x < y ↔ sbtw q x y`. -/
@[instance_reducible]
private noncomputable def cutLinearOrder {S : Type*} [CircularOrder S] (q : S) :
    LinearOrder {x : S // x ≠ q} :=
  let lt' : {x : S // x ≠ q} → {x : S // x ≠ q} → Prop := fun x y ↦ sbtw q x.1 y.1
  let le' : {x : S // x ≠ q} → {x : S // x ≠ q} → Prop := fun x y ↦ x = y ∨ sbtw q x.1 y.1
  { le := le'
    lt := lt'
    le_refl := fun _ ↦ Or.inl rfl
    le_trans := fun a b c hab hbc ↦ by
      rcases hab with rfl | h1
      · exact hbc
      · rcases hbc with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (h1.trans_right h2)
    lt_iff_le_not_ge := fun a b ↦ by
      constructor
      · intro hab
        refine ⟨Or.inr hab, ?_⟩
        rintro (rfl | hba)
        · exact sbtw_irrefl_right hab
        · exact hab.not_sbtw hba.cyclic_left
      · rintro ⟨rfl | hab, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact hab
    le_antisymm := fun a b hab hba ↦ by
      rcases hab with rfl | h1
      · rfl
      · rcases hba with rfl | h2
        · rfl
        · exact (h1.not_sbtw h2.cyclic_left).elim
    le_total := fun a b ↦ by
      by_cases hab : a = b
      · exact Or.inl (Or.inl hab)
      · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        rcases btw_total q a.1 b.1 with h1 | h2
        · refine Or.inl (Or.inr (h1.sbtw_of_not_btw fun hrev ↦ ?_))
          rcases h1.antisymm hrev with h | h | h
          · exact a.2 h.symm
          · exact hne h
          · exact b.2 h
        · refine Or.inr (Or.inr (h2.cyclic_left.cyclic_left.sbtw_of_not_btw fun hrev ↦ ?_))
          rcases h2.antisymm hrev.cyclic_right with h | h | h
          · exact hne h.symm
          · exact a.2 h
          · exact b.2 h.symm
    toDecidableLE := Classical.decRel le' }

private theorem mem_cIcc_of_not_mem_cut {S : Type*} [CircularOrder S] {q a b : S} (hab : a ≠ b)
    (hq : q ∉ Set.cIcc a b) :
    ∃ (ha : a ≠ q) (hb : b ≠ q),
      let _ := cutLinearOrder q
      (⟨a, ha⟩ : {x : S // x ≠ q}) ≤ ⟨b, hb⟩ ∧
      ∀ (x : {x : S // x ≠ q}),
        x.1 ∈ Set.cIcc a b ↔
          (⟨a, ha⟩ : {x : S // x ≠ q}) ≤ x ∧ x ≤ ⟨b, hb⟩ := by
  have ha : a ≠ q := fun h ↦ hq (h ▸ Set.left_mem_cIcc a b)
  have hb : b ≠ q := fun h ↦ hq (h ▸ Set.right_mem_cIcc a b)
  have hbaq : sbtw b q a := by
    have hnb : ¬ btw a q b := hq
    rcases btw_total a q b with h | h
    · exact (hnb h).elim
    · exact h.sbtw_of_not_btw hnb
  have hqab : sbtw q a b := hbaq.cyclic_left
  let _ := cutLinearOrder q
  refine ⟨ha, hb, Or.inr hqab, fun x ↦ ?_⟩
  constructor
  · intro hx
    have hx_btw : btw a x.1 b := hx
    by_cases hxa : x.1 = a
    · exact ⟨Or.inl (Subtype.ext hxa.symm), Or.inr (hxa ▸ hqab)⟩
    · by_cases hxb : x.1 = b
      · exact ⟨Or.inr (hxb ▸ hqab), Or.inl (Subtype.ext hxb)⟩
      · have hsaxb : sbtw a x.1 b := hx_btw.sbtw_of_not_btw fun hrev ↦ by
          rcases hx_btw.antisymm hrev with h | h | h
          · exact hxa h.symm
          · exact hxb h
          · exact hab h.symm
        have hqax : sbtw q a x.1 := (hsaxb.cyclic_left.trans_left hbaq).cyclic_left
        have hqxb : sbtw q x.1 b := hqab.trans_left hsaxb
        exact ⟨Or.inr hqax, Or.inr hqxb⟩
  · rintro ⟨hl, hr⟩
    rcases hl with h1 | h1
    · have : x.1 = a := congrArg Subtype.val h1.symm
      exact this ▸ Set.left_mem_cIcc a b
    · rcases hr with h2 | h2
      · have : x.1 = b := congrArg Subtype.val h2
        exact this ▸ Set.right_mem_cIcc a b
      · exact ((h2.cyclic_left.trans_right h1.cyclic_right).cyclic_right).btw

/-- In any linear order, among three pairwise-intersecting closed intervals `[l_i, r_i]`, one is
contained in the union of the other two. -/
private theorem linear_three_intervals_cover {α : Type*} [LinearOrder α]
    {l₁ r₁ l₂ r₂ l₃ r₃ : α}
    (h12 : ∃ x, l₁ ≤ x ∧ x ≤ r₁ ∧ l₂ ≤ x ∧ x ≤ r₂)
    (h23 : ∃ x, l₂ ≤ x ∧ x ≤ r₂ ∧ l₃ ≤ x ∧ x ≤ r₃)
    (h13 : ∃ x, l₁ ≤ x ∧ x ≤ r₁ ∧ l₃ ≤ x ∧ x ≤ r₃) :
    (∀ x, l₁ ≤ x ∧ x ≤ r₁ → (l₂ ≤ x ∧ x ≤ r₂) ∨ (l₃ ≤ x ∧ x ≤ r₃)) ∨
    (∀ x, l₂ ≤ x ∧ x ≤ r₂ → (l₁ ≤ x ∧ x ≤ r₁) ∨ (l₃ ≤ x ∧ x ≤ r₃)) ∨
    (∀ x, l₃ ≤ x ∧ x ≤ r₃ → (l₁ ≤ x ∧ x ≤ r₁) ∨ (l₂ ≤ x ∧ x ≤ r₂)) := by
  obtain ⟨x12, hl1_12, hr1_12, hl2_12, hr2_12⟩ := h12
  obtain ⟨x23, hl2_23, hr2_23, hl3_23, hr3_23⟩ := h23
  obtain ⟨x13, hl1_13, hr1_13, hl3_13, hr3_13⟩ := h13
  have hle12 : l₁ ≤ r₂ := hl1_12.trans hr2_12
  have hle21 : l₂ ≤ r₁ := hl2_12.trans hr1_12
  have hle23 : l₂ ≤ r₃ := hl2_23.trans hr3_23
  have hle32 : l₃ ≤ r₂ := hl3_23.trans hr2_23
  have hle13 : l₁ ≤ r₃ := hl1_13.trans hr3_13
  have hle31 : l₃ ≤ r₁ := hl3_13.trans hr1_13
  have aux : ∀ {la ra lb rb lc rc : α}, lc ≤ ra → la ≤ lb → rb ≤ rc →
      ∀ x, lb ≤ x ∧ x ≤ rb → (la ≤ x ∧ x ≤ ra) ∨ (lc ≤ x ∧ x ≤ rc) := fun hca hlab hrbc x hx ↦
    (le_total x _).imp (fun h ↦ ⟨hlab.trans hx.1, h⟩) (fun h ↦ ⟨hca.trans h, hx.2.trans hrbc⟩)
  rcases le_total l₁ l₂ with h12l | h21l
  · rcases le_total l₁ l₃ with h13l | h31l
    · rcases le_total r₂ r₃ with h23r | h32r
      · exact Or.inr (Or.inl (aux hle31 h12l h23r))
      · exact Or.inr (Or.inr (aux hle21 h13l h32r))
    · rcases le_total r₁ r₂ with h12r | h21r
      · exact Or.inl fun x hx ↦ (aux hle23 h31l h12r x hx).symm
      · exact Or.inr (Or.inl fun x hx ↦ (aux hle13 (h31l.trans h12l) h21r x hx).symm)
  · rcases le_total l₂ l₃ with h23l | h32l
    · rcases le_total r₁ r₃ with h13r | h31r
      · exact Or.inl (aux hle32 h21l h13r)
      · exact Or.inr (Or.inr fun x hx ↦ (aux hle12 h23l h31r x hx).symm)
    · rcases le_total r₁ r₂ with h12r | h21r
      · exact Or.inl fun x hx ↦ (aux hle23 (h32l.trans h21l) h12r x hx).symm
      · exact Or.inr (Or.inl fun x hx ↦ (aux hle13 h32l h21r x hx).symm)

/-- **Appendix B (`main.tex:588`)**: `rdvSeparationGraph` is not a circular-arc graph on any
circularly ordered set `S`. -/
theorem rdvSeparationGraph_not_circularArcOn (S : Type*) [CircularOrder S] :
    ¬ IsCircularArcGraphOn rdvSeparationGraph S := by
  rintro ⟨X, hadj⟩
  have h10 : ((X 1).carrier ∩ (X 0).carrier).Nonempty := ((hadj 1 0).mp (by decide)).2
  obtain ⟨q, hq1, _⟩ := h10
  have hq_not : ∀ u : Fin 7, u ∈ ({3, 4, 5} : Finset (Fin 7)) → q ∉ (X u).carrier := by
    intro u hu hqu
    have h1u : rdvSeparationGraph.Adj 1 u := (hadj 1 u).mpr
      ⟨by fin_cases u <;> simp_all, ⟨q, hq1, hqu⟩⟩
    fin_cases u <;> first | exact absurd h1u (by decide) | simp_all
  let _ := cutLinearOrder q
  have toIcc : ∀ u : Fin 7, q ∉ (X u).carrier →
      ∃ l r : {x : S // x ≠ q},
        ∀ x : {x : S // x ≠ q}, x.1 ∈ (X u).carrier ↔ l ≤ x ∧ x ≤ r := by
    intro u hqu
    cases hXu : X u with
    | full => exact (hqu (by simp [hXu, ClosedCircularArc.carrier])).elim
    | singleton a =>
      have ha : a ≠ q := fun h ↦ hqu (by simp [hXu, ClosedCircularArc.carrier, h])
      refine ⟨⟨a, ha⟩, ⟨a, ha⟩, fun x ↦ ?_⟩
      simp only [ClosedCircularArc.carrier, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by have : x = ⟨a, ha⟩ := Subtype.ext h; subst this; exact ⟨le_rfl, le_rfl⟩,
        fun ⟨h1, h2⟩ ↦ congrArg Subtype.val (le_antisymm h2 h1)⟩
    | proper a b hab =>
      have hqb : q ∉ Set.cIcc a b := by simpa [hXu, ClosedCircularArc.carrier] using hqu
      obtain ⟨ha, hb, _, hiff⟩ := mem_cIcc_of_not_mem_cut hab hqb
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun x ↦ by simpa [hXu, ClosedCircularArc.carrier] using hiff x⟩
  obtain ⟨l3, r3, hI3⟩ := toIcc 3 (hq_not 3 (by decide))
  obtain ⟨l4, r4, hI4⟩ := toIcc 4 (hq_not 4 (by decide))
  obtain ⟨l5, r5, hI5⟩ := toIcc 5 (hq_not 5 (by decide))
  have liftInter : ∀ {u v : Fin 7} {lu ru lv rv : {x : S // x ≠ q}},
      rdvSeparationGraph.Adj u v → q ∉ (X u).carrier →
      (∀ x : {x : S // x ≠ q}, x.1 ∈ (X u).carrier ↔ lu ≤ x ∧ x ≤ ru) →
      (∀ x : {x : S // x ≠ q}, x.1 ∈ (X v).carrier ↔ lv ≤ x ∧ x ≤ rv) →
      ∃ x : {x : S // x ≠ q}, lu ≤ x ∧ x ≤ ru ∧ lv ≤ x ∧ x ≤ rv := by
    intro u v lu ru lv rv huv hqu hIu hIv
    obtain ⟨w, hwu, hwv⟩ := ((hadj u v).mp huv).2
    have hwq : w ≠ q := fun h ↦ hqu (h ▸ hwu)
    exact ⟨⟨w, hwq⟩, (hIu ⟨w, hwq⟩).mp hwu |>.1, (hIu ⟨w, hwq⟩).mp hwu |>.2,
      (hIv ⟨w, hwq⟩).mp hwv |>.1, (hIv ⟨w, hwq⟩).mp hwv |>.2⟩
  have h34 := liftInter (by decide : rdvSeparationGraph.Adj 3 4) (hq_not 3 (by decide)) hI3 hI4
  have h45 := liftInter (by decide : rdvSeparationGraph.Adj 4 5) (hq_not 4 (by decide)) hI4 hI5
  have h35 := liftInter (by decide : rdvSeparationGraph.Adj 3 5) (hq_not 3 (by decide)) hI3 hI5
  rcases linear_three_intervals_cover h34 h45 h35 with hc3 | hc4 | hc5
  · obtain ⟨w, hw0, hw3⟩ := ((hadj 0 3).mp (by decide)).2
    have hwq : w ≠ q := fun h ↦ hq_not 3 (by decide) (h ▸ hw3)
    rcases hc3 ⟨w, hwq⟩ ((hI3 ⟨w, hwq⟩).mp hw3) with hw4 | hw5
    · have : rdvSeparationGraph.Adj 0 4 :=
        (hadj 0 4).mpr ⟨by decide, ⟨w, hw0, (hI4 ⟨w, hwq⟩).mpr hw4⟩⟩
      exact absurd this (by decide)
    · have : rdvSeparationGraph.Adj 0 5 :=
        (hadj 0 5).mpr ⟨by decide, ⟨w, hw0, (hI5 ⟨w, hwq⟩).mpr hw5⟩⟩
      exact absurd this (by decide)
  · obtain ⟨w, hw2, hw4⟩ := ((hadj 2 4).mp (by decide)).2
    have hwq : w ≠ q := fun h ↦ hq_not 4 (by decide) (h ▸ hw4)
    rcases hc4 ⟨w, hwq⟩ ((hI4 ⟨w, hwq⟩).mp hw4) with hw3 | hw5
    · have : rdvSeparationGraph.Adj 2 3 :=
        (hadj 2 3).mpr ⟨by decide, ⟨w, hw2, (hI3 ⟨w, hwq⟩).mpr hw3⟩⟩
      exact absurd this (by decide)
    · have : rdvSeparationGraph.Adj 2 5 :=
        (hadj 2 5).mpr ⟨by decide, ⟨w, hw2, (hI5 ⟨w, hwq⟩).mpr hw5⟩⟩
      exact absurd this (by decide)
  · obtain ⟨w, hw6, hw5⟩ := ((hadj 6 5).mp (by decide)).2
    have hwq : w ≠ q := fun h ↦ hq_not 5 (by decide) (h ▸ hw5)
    rcases hc5 ⟨w, hwq⟩ ((hI5 ⟨w, hwq⟩).mp hw5) with hw3 | hw4
    · have : rdvSeparationGraph.Adj 6 3 :=
        (hadj 6 3).mpr ⟨by decide, ⟨w, hw6, (hI3 ⟨w, hwq⟩).mpr hw3⟩⟩
      exact absurd this (by decide)
    · have : rdvSeparationGraph.Adj 6 4 :=
        (hadj 6 4).mpr ⟨by decide, ⟨w, hw6, (hI4 ⟨w, hwq⟩).mpr hw4⟩⟩
      exact absurd this (by decide)

/-- **Appendix B (`main.tex:152, 588`)**: `rdvSeparationGraph` is not a circular-arc graph. -/
theorem rdvSeparationGraph_not_circularArc : ¬ IsCircularArcGraph rdvSeparationGraph :=
  rdvSeparationGraph_not_circularArcOn Real.Angle

/-! ### Explicit circular-arc constructions on `Real.Angle` -/

private noncomputable def angle6 (k : Fin 6) : Real.Angle :=
  ((k.1 : ℝ) * (Real.pi / 3) : ℝ)

private theorem angle6_injective : Function.Injective angle6 := by
  intro a b h
  rw [angle6, angle6, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨z, hz⟩ := h
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmul : ((a.1 : ℝ) - (b.1 : ℝ)) = 6 * (z : ℝ) := by
    have : ((a.1 : ℝ) - (b.1 : ℝ)) * (Real.pi / 3) = (6 * (z : ℝ)) * (Real.pi / 3) := by linarith
    exact mul_right_cancel₀ (by positivity) this
  have hint : (a.1 : ℤ) - (b.1 : ℤ) = 6 * z := by
    exact_mod_cast hmul
  omega

private theorem inter_cIcc_nonempty_imp {S : Type*} [CircularOrder S] {a b c d : S}
    (h : (Set.cIcc a b ∩ Set.cIcc c d).Nonempty) :
    a ∈ Set.cIcc c d ∨ c ∈ Set.cIcc a b := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ha, hc⟩ := hnot
  obtain ⟨x, hx1, hx2⟩ := h
  have hs1 : sbtw b c a := by
    rcases btw_total a c b with hb | hb
    · exact (hc hb).elim
    · exact hb.sbtw_of_not_btw hc
  have hs2 : sbtw d a c := by
    rcases btw_total c a d with hb | hb
    · exact (ha hb).elim
    · exact hb.sbtw_of_not_btw ha
  have hxca : sbtw x c a := by
    by_cases hxa : x = a
    · exact (ha (hxa ▸ hx2)).elim
    · by_cases hxb : x = b
      · exact hxb ▸ hs1
      · have hsaxb : sbtw a x b := hx1.sbtw_of_not_btw fun hrev ↦ by
          rcases hx1.antisymm hrev with h | h | h
          · exact hxa h.symm
          · exact hxb h
          · exact sbtw_irrefl_left_right (h ▸ hs1)
        exact hsaxb.cyclic_left.trans_left hs1
  have hxac : sbtw x a c := by
    by_cases hxc : x = c
    · exact (hc (hxc ▸ hx1)).elim
    · by_cases hxd : x = d
      · exact hxd ▸ hs2
      · have hscxd : sbtw c x d := hx2.sbtw_of_not_btw fun hrev ↦ by
          rcases hx2.antisymm hrev with h | h | h
          · exact hxc h.symm
          · exact hxd h
          · exact sbtw_irrefl_left_right (h ▸ hs2)
        exact hscxd.cyclic_left.trans_left hs2
  exact hxca.not_sbtw hxac.cyclic_left

private theorem btw_angle6_iff (a b c : Fin 6) :
    btw (angle6 a) (angle6 b) (angle6 c) ↔
      (b.1 + 6 - a.1) % 6 ≤ (c.1 + 6 - a.1) % 6 ∨ c = a := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
  rw [show btw (angle6 a) (angle6 b) (angle6 c) ↔
      toIcoMod hp 0 ((b.1 : ℝ) * (Real.pi / 3) - (a.1 : ℝ) * (Real.pi / 3)) ≤
        toIocMod hp 0 ((c.1 : ℝ) * (Real.pi / 3) - (a.1 : ℝ) * (Real.pi / 3)) from
    QuotientAddGroup.btw_coe_iff']
  have hshift_eq : ∀ x y : Fin 6, y.1 < x.1 →
      (y.1 : ℝ) * (Real.pi / 3) - (x.1 : ℝ) * (Real.pi / 3) + (1 : ℤ) • (2 * Real.pi) =
        (((y.1 + 6 - x.1 : ℕ) : ℝ)) * (Real.pi / 3) := fun x y hlt ↦ by
    rw [one_zsmul]
    have hcast : ((y.1 + 6 - x.1 : ℕ) : ℝ) = (y.1 : ℝ) + 6 - (x.1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; norm_num
    rw [hcast]; ring
  have hIco : ∀ x y : Fin 6,
      toIcoMod hp 0 ((y.1 : ℝ) * (Real.pi / 3) - (x.1 : ℝ) * (Real.pi / 3)) =
        (((y.1 + 6 - x.1) % 6 : ℕ) : ℝ) * (Real.pi / 3) := fun x y ↦ by
    by_cases hle : x.1 ≤ y.1
    · rw [show (y.1 + 6 - x.1) % 6 = y.1 - x.1 by omega, Nat.cast_sub hle, sub_mul]
      exact (toIcoMod_eq_self hp).mpr ⟨by
        have : (x.1 : ℝ) ≤ (y.1 : ℝ) := by exact_mod_cast hle
        nlinarith, by
        have hy : (y.1 : ℝ) < 6 := by exact_mod_cast y.2
        have hx : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
        nlinarith⟩
    · rw [show (y.1 + 6 - x.1) % 6 = y.1 + 6 - x.1 by omega, ← toIcoMod_add_zsmul hp 0 _ 1,
        hshift_eq x y (by omega)]
      exact (toIcoMod_eq_self hp).mpr ⟨by positivity, by
        have hlt6 : ((y.1 + 6 - x.1 : ℕ) : ℝ) < 6 := by
          exact_mod_cast (show y.1 + 6 - x.1 < 6 by omega)
        nlinarith⟩
  have hIoc : ∀ x y : Fin 6,
      toIocMod hp 0 ((y.1 : ℝ) * (Real.pi / 3) - (x.1 : ℝ) * (Real.pi / 3)) =
        (if y = x then (6 : ℝ) else (((y.1 + 6 - x.1) % 6 : ℕ) : ℝ)) * (Real.pi / 3) :=
    fun x y ↦ by
    by_cases heq : y = x
    · subst heq
      simp only [↓reduceIte, sub_self]
      rw [← toIocMod_add_zsmul hp 0 0 1, one_zsmul, zero_add,
        (toIocMod_eq_self hp).mpr ⟨by linarith, by linarith⟩]; ring
    · simp only [heq, ↓reduceIte]
      have hne : y.1 ≠ x.1 := fun h ↦ heq (Fin.ext h)
      by_cases hle : x.1 < y.1
      · rw [show (y.1 + 6 - x.1) % 6 = y.1 - x.1 by omega, Nat.cast_sub (le_of_lt hle), sub_mul]
        exact (toIocMod_eq_self hp).mpr ⟨by
          have : (x.1 : ℝ) < (y.1 : ℝ) := by exact_mod_cast hle
          nlinarith, by
          have hy : (y.1 : ℝ) ≤ 6 := by exact_mod_cast le_of_lt y.2
          have hx : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
          nlinarith⟩
      · rw [show (y.1 + 6 - x.1) % 6 = y.1 + 6 - x.1 by omega, ← toIocMod_add_zsmul hp 0 _ 1,
          hshift_eq x y (by omega)]
        exact (toIocMod_eq_self hp).mpr ⟨by
          have hpos : (0 : ℝ) < ((y.1 + 6 - x.1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < y.1 + 6 - x.1 by omega)
          nlinarith, by
          have hle6 : ((y.1 + 6 - x.1 : ℕ) : ℝ) ≤ 6 := by
            exact_mod_cast (show y.1 + 6 - x.1 ≤ 6 by omega)
          nlinarith⟩
  rw [hIco a b, hIoc a c]
  have hpi3 : (0 : ℝ) < Real.pi / 3 := by positivity
  rw [mul_le_mul_iff_left₀ hpi3]
  by_cases hca : c = a
  · subst hca
    simp only [↓reduceIte, or_true, iff_true]
    exact_mod_cast le_of_lt (Nat.mod_lt (b.1 + 6 - c.1) (by decide : 0 < 6))
  · simp only [hca, ↓reduceIte, or_false]
    exact Nat.cast_le

/-- **Appendix B / Figure 4 right (`main.tex:578-580`)**: `G \ {v₂}` admits a circular-arc
representation on `Real.Angle`. -/
theorem isCircularArcGraph_rdvSeparationGraph_delete_v2 :
    IsCircularArcGraph (rdvSeparationGraph.induce {v : Fin 7 | v ≠ 1}) := by
  let X : {v : Fin 7 // v ≠ 1} → ClosedCircularArc Real.Angle := fun v ↦
    match v.1 with
    | 0 => .singleton (angle6 1)
    | 2 => .singleton (angle6 3)
    | 3 => .proper (angle6 0) (angle6 2) (fun h ↦ absurd (angle6_injective h) (by decide))
    | 4 => .proper (angle6 2) (angle6 4) (fun h ↦ absurd (angle6_injective h) (by decide))
    | 5 => .proper (angle6 4) (angle6 0) (fun h ↦ absurd (angle6_injective h) (by decide))
    | 6 => .singleton (angle6 5)
    | 1 => .singleton (angle6 0)
  refine ⟨X, fun u v ↦ ?_⟩
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  change rdvSeparationGraph.Adj u v ↔
    (⟨u, hu⟩ : {w : Fin 7 // w ≠ 1}) ≠ ⟨v, hv⟩ ∧
      ((X ⟨u, hu⟩).carrier ∩ (X ⟨v, hv⟩).carrier).Nonempty
  fin_cases u <;> fin_cases v
  all_goals try exact (hu rfl).elim
  all_goals try exact (hv rfl).elim
  all_goals
    simp only [rdvSeparationGraph, rdvSepAdj, X, ClosedCircularArc.carrier, ne_eq, Subtype.mk.injEq]
    constructor
    · intro h
      first
      | (exfalso; revert h; decide)
      | (refine ⟨by decide, ⟨angle6 1, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 3, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 5, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 2, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 4, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 0, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
    · rintro ⟨hne, ⟨x, hx1, hx2⟩⟩
      first
      | decide
      | (exfalso; revert hne; decide)
      | (simp only [Set.mem_singleton_iff] at hx1 hx2
         first
         | (subst hx1; exact absurd (angle6_injective hx2) (by decide))
         | (subst hx1; simp only [Set.mem_cIcc, btw_angle6_iff] at hx2; revert hx2; decide)
         | (subst hx2; simp only [Set.mem_cIcc, btw_angle6_iff] at hx1; revert hx1; decide))

/-- **Section 1 (`main.tex:152`, opposite separation)**: `C₄` is a permutation graph. -/
theorem cycleGraph_four_isPermutationGraph : IsPermutationGraph (cycleGraph 4) := by
  let f₁ : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  let f₂ : Fin 4 → Fin 4 := ![2, 0, 3, 1]
  have hf₁ : Function.Injective f₁ := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [f₁]
  have hf₂ : Function.Injective f₂ := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [f₂]
  refine ⟨LinearOrder.lift' f₁ hf₁, LinearOrder.lift' f₂ hf₂, fun u v ↦ ?_⟩
  change (cycleGraph 4).Adj u v ↔
    (f₁ u < f₁ v ∧ f₂ v < f₂ u) ∨ (f₁ v < f₁ u ∧ f₂ u < f₂ v)
  rw [SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- **Section 1 (`main.tex:152`, opposite separation)**: `C₄` is a circular-arc graph on
`Real.Angle`. -/
theorem cycleGraph_four_isCircularArcGraph : IsCircularArcGraph (cycleGraph 4) := by
  let X : Fin 4 → ClosedCircularArc Real.Angle
    | 0 => .proper (angle6 0) (angle6 1) (fun h ↦ absurd (angle6_injective h) (by decide))
    | 1 => .proper (angle6 1) (angle6 3) (fun h ↦ absurd (angle6_injective h) (by decide))
    | 2 => .proper (angle6 3) (angle6 4) (fun h ↦ absurd (angle6_injective h) (by decide))
    | 3 => .proper (angle6 4) (angle6 0) (fun h ↦ absurd (angle6_injective h) (by decide))
  refine ⟨X, fun u v ↦ ?_⟩
  rw [SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v
  all_goals
    simp only [X, ClosedCircularArc.carrier]
    constructor
    · intro h
      first
      | (exfalso; revert h; decide)
      | (refine ⟨by decide, ⟨angle6 1, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 3, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 4, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
      | (refine ⟨by decide, ⟨angle6 0, ?_⟩⟩
         simp only [Set.mem_inter_iff, Set.mem_cIcc, btw_angle6_iff]; decide)
    · rintro ⟨hne, hne'⟩
      first
      | decide
      | exact (hne rfl).elim
      | (rcases inter_cIcc_nonempty_imp hne' with h | h <;>
           simp [Set.mem_cIcc, btw_angle6_iff] at h)

/-- **Section 1 (`main.tex:152`, opposite separation)**: `C₄` is not an RDV graph (no vertex has a
clique neighborhood, so no vertex is simple). -/
theorem cycleGraph_four_not_isRDVGraph : ¬ IsRDVGraph (cycleGraph 4) := by
  refine not_isRDVGraph_of_no_simpleVertex fun v hv ↦ ?_
  have hcl := hv.isClique_closedNeighborSet
  fin_cases v
  · exact absurd (hcl
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (by decide : (1 : Fin 4) ≠ 3))
      (by rw [SimpleGraph.cycleGraph_adj]; decide)
  · exact absurd (hcl
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (by decide : (0 : Fin 4) ≠ 2))
      (by rw [SimpleGraph.cycleGraph_adj]; decide)
  · exact absurd (hcl
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (by decide : (1 : Fin 4) ≠ 3))
      (by rw [SimpleGraph.cycleGraph_adj]; decide)
  · exact absurd (hcl
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (mem_closedNeighborSet.mpr (Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)))
      (by decide : (0 : Fin 4) ≠ 2))
      (by rw [SimpleGraph.cycleGraph_adj]; decide)

end GraphClassSeparations

/-! ## Unconditional Joint Non-Vacuity Witnesses for Theorems 1–4 and Observation 1 -/

section NonVacuityWitnesses

attribute [local instance] instDecidableRelRdvSepAdj

/-- Bottom-up enumeration `v₂, v₁, v₃, v₇, v₄, v₅, v₆` (`![1, 0, 2, 6, 3, 4, 5]`) of `rdvSepRep`
(depths `2, 1, 1, 1, 0, 0, 0`). -/
def rdvSepOrder : Fin 7 ≃ Fin 7 where
  toFun := ![1, 0, 2, 6, 3, 4, 5]
  invFun := ![1, 0, 2, 4, 5, 6, 3]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

theorem rdvSepOrder_isBottomUp : rdvSepRep.IsBottomUpOrder rdvSepOrder := by
  rw [RootedCliqueTreeRep.isBottomUpOrder_iff]
  intro i j hij
  simp only [RDVRep.top_eq_topNode, rdvSepRep, RDVRep.ofTopBot_topNode, rdvSepTree_dist_zero]
  fin_cases i <;> fin_cases j <;> simp_all [rdvSepOrder, rdvSepTop]

/-- **Joint non-vacuity witness for Theorem 1 (`thm:RDVstronglyChordal`)**: on the 7-vertex
non-interval, non-permutation, non-circular-arc RDV graph `rdvSeparationGraph`, both Algorithms 1
and 2 applied to `rdvSepOrder` return a genuine maximum matching of cardinality `3`. -/
theorem theorem1_joint_witness :
    (greedyMatching rdvSeparationGraph rdvSepOrder).IsMaximumMatching ∧
    (delayedGreedyMatching rdvSeparationGraph rdvSepOrder).IsMaximumMatching ∧
    (greedyMatching rdvSeparationGraph rdvSepOrder).edgeSet.ncard = 3 := by
  have hmax := rdv_greedyMatching_isMaximumMatching rdvSepRep rdvSepOrder rdvSepOrder_isBottomUp
  have hmax2 :=
    rdv_delayedGreedyMatching_isMaximumMatching rdvSepRep rdvSepOrder rdvSepOrder_isBottomUp
  refine ⟨hmax, hmax2, ?_⟩
  rw [ncard_edgeSet_greedyMatching]
  set G' := rdvSeparationGraph.comap rdvSepOrder
  have hrange : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hrange]
  have hadj : ∀ a b : Fin 7, G'.Adj a b ↔ rdvSeparationGraph.Adj (rdvSepOrder a) (rdvSepOrder b) :=
    fun _ _ ↦ Iff.rfl
  have hf0 : firstAdj G' 0 [1, 2, 3, 4, 5, 6] = some 1 :=
    firstAdj_eq_some_iff.mpr ⟨[], [2, 3, 4, 5, 6], rfl, by simp, (hadj 0 1).mpr (by decide)⟩
  rw [greedyPairsOn_cons_some G' 0 1 [1, 2, 3, 4, 5, 6] (by decide) (by decide) hf0]
  have he1 : ([1, 2, 3, 4, 5, 6] : List (Fin 7)).erase 1 = [2, 3, 4, 5, 6] := by decide
  rw [he1]
  have hf2 : firstAdj G' 2 [3, 4, 5, 6] = some 5 :=
    firstAdj_eq_some_iff.mpr ⟨[3, 4], [6], rfl,
      by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl <;> rw [hadj] <;> decide,
      (hadj 2 5).mpr (by decide)⟩
  rw [greedyPairsOn_cons_some G' 2 5 [3, 4, 5, 6] (by decide) (by decide) hf2]
  have he2 : ([3, 4, 5, 6] : List (Fin 7)).erase 5 = [3, 4, 6] := by decide
  rw [he2]
  have hf3 : firstAdj G' 3 [4, 6] = some 6 :=
    firstAdj_eq_some_iff.mpr ⟨[4], [], rfl,
      by intro x hx; simp only [List.mem_singleton] at hx; subst hx; rw [hadj]; decide,
      (hadj 3 6).mpr (by decide)⟩
  rw [greedyPairsOn_cons_some G' 3 6 [4, 6] (by decide) (by decide) hf3]
  have he3 : ([4, 6] : List (Fin 7)).erase 6 = [4] := by decide
  rw [he3, greedyPairsOn_cons_none G' 4 [] (by simp)]
  have hnil : greedyPairsOn G' [] = ∅ := by
    rw [← delayedGreedyPairsOn_eq_greedyPairsOn _ [] List.Pairwise.nil,
      delayedGreedyPairsOn_eq_fold_fst, delayedGreedyFold_nil]
  rw [hnil]
  decide

/-- **Joint non-vacuity witness for Theorem 2 and Observation 1**: on `rdvSeparationGraph` with
`rdvSepRep` and `rdvSepOrder`, an `OrderedRootedTree` exists on which `q(v₄)` and `q⃗(v₄)` hit
`s(v₁)` while `q(v₅)` misses `s(v₁)`. -/
theorem theorem2_obs1_joint_witness :
    ∃ O : OrderedRootedTree rdvSepTree 0,
      (vertSeg O rdvSepRep (rdvSepOrder 4) ∩
        horizSeg O rdvSepRep.toRootedCliqueTreeRep (rdvSepOrder 1)).Nonempty ∧
      (upwardRay O rdvSepRep (rdvSepOrder 4) ∩
        horizSeg O rdvSepRep.toRootedCliqueTreeRep (rdvSepOrder 1)).Nonempty ∧
      ¬ (vertSeg O rdvSepRep (rdvSepOrder 5) ∩
        horizSeg O rdvSepRep.toRootedCliqueTreeRep (rdvSepOrder 1)).Nonempty := by
  obtain ⟨O⟩ := OrderedRootedTree.exists_of_isTree rdvSepTree_isTree 0
  refine ⟨O, ?_, ?_, ?_⟩
  · exact (rdv_adj_iff_vertSeg_inter_horizSeg O rdvSepRep rdvSepOrder rdvSepOrder_isBottomUp
      (by decide : (1 : Fin 7) < 4)).mp (by decide)
  · rw [rdv_upwardRay_inter_iff_vertSeg_inter O rdvSepRep rdvSepOrder rdvSepOrder_isBottomUp
      (by decide : (1 : Fin 7) < 4)]
    exact (rdv_adj_iff_vertSeg_inter_horizSeg O rdvSepRep rdvSepOrder rdvSepOrder_isBottomUp
      (by decide : (1 : Fin 7) < 4)).mp (by decide)
  · intro h
    have hadj := (rdv_adj_iff_vertSeg_inter_horizSeg O rdvSepRep rdvSepOrder rdvSepOrder_isBottomUp
      (by decide : (1 : Fin 7) < 5)).mpr h
    exact absurd hadj (by decide)

/-- **Joint non-vacuity witness for Theorem 3 (`thm:RDVmain`)**: the fixed width-blind Word-RAM
program halts on a linear-size CSR encoding of `rdvSepRep` (`m = 5`, `n = 7`, `Δ = 1`, `w = 16`)
and outputs a genuine maximum matching with exact edge set and cardinality. -/
theorem theorem3_wordRAM_joint_witness :
    ∃ (r C pc : ℕ) (prog : Program .standard r) (inst : BoundedLeafInstance)
      (y : Data r) (steps : ℕ) (M : inst.G.Subgraph),
      ¬prog.ReadsWidth ∧ inst.m = 5 ∧ inst.n = 7 ∧ inst.Δ = 1 ∧
      M.IsMaximumMatching ∧
      Runs 16 prog (State.init (encodeBoundedLeafInput inst)) ⟨pc, y⟩ steps ∧
      step 16 prog ⟨pc, y⟩ = .halt M.edgeSet.ncard ∧
      y.mem (outCountAddr inst.m inst.n inst.L) = M.edgeSet.ncard ∧
      readMatchingEdgeSet inst.m inst.n inst.L y.mem = M.edgeSet ∧
      steps + 1 ≤ C * (5 + 7 * (Nat.clog 2 8 + 1) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, hrun⟩ := exists_rdv_maxMatching_wordRAM_program
  obtain ⟨inst, hm, hn, hΔ, hL, _, _, hexec⟩ := hrun (by decide : 1 ≤ 5) rdvSepRep
  have hfit : Fits 16 (rdvWorkspace inst.m inst.n inst.L) := by
    rw [Fits, rdvWorkspace_eq, hm, hn]; omega
  obtain ⟨y, steps, M, hmax, hruns, hhalt, hcnt, hedge, hsteps⟩ := hexec 16 hfit
  exact ⟨r, C, pc, prog, inst, y, steps, M, hnw, hm, hn, hΔ, hmax, hruns, hhalt, hcnt, hedge,
    hsteps⟩

/-- **Joint non-vacuity witness for Theorem 4 (`main.tex:517-520`)**: the fixed width-blind Word-RAM
program halts on a CSR encoding of the 2-leaf 4-trampoline representation (`m = 5`, `n = 8`,
`Δ = 2`, `w = 16`) and outputs the exact greedy matching for a bottom-up enumeration. -/
theorem theorem4_wordRAM_joint_witness :
    ∃ (r C pc : ℕ) (prog : Program .standard r) (inst : BoundedLeafInstance)
      (y : Data r) (steps : ℕ) (σ : Fin inst.n ≃ Fin inst.n),
      ¬prog.ReadsWidth ∧ inst.m = 5 ∧ inst.n = 8 ∧ inst.Δ = 2 ∧
      inst.rep.IsBottomUpOrder σ ∧
      Runs 16 prog (State.init (encodeBoundedLeafInput inst)) ⟨pc, y⟩ steps ∧
      step 16 prog ⟨pc, y⟩ = .halt (greedyMatching inst.G σ).edgeSet.ncard ∧
      y.mem (outCountAddr inst.m inst.n inst.L) = (greedyMatching inst.G σ).edgeSet.ncard ∧
      readMatchingEdgeSet inst.m inst.n inst.L y.mem = (greedyMatching inst.G σ).edgeSet ∧
      steps + 1 ≤ C * (5 + 3 * 8 * (Nat.clog 2 9 + 1) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, hrun⟩ := exists_boundedLeaf_greedy_wordRAM_program
  obtain ⟨inst, hm, hn, hΔ, _, _, _, _⟩ :=
    exists_boundedLeafInstance_of_rep (by decide : 1 ≤ 5) fourTrampolineBoundedLeafRep
  have hL : inst.L ≤ 2 * 8 := by have := inst.hL_le; rw [hΔ, hn] at this; exact this
  have hfit : Fits 16 (rdvWorkspace inst.m inst.n inst.L) := by
    rw [Fits, rdvWorkspace_eq, hm, hn]; omega
  obtain ⟨y, steps, σ, hbu, hruns, hhalt, hcnt, hedge, hsteps⟩ := hrun inst 16 hfit
  rw [hm, hn, hΔ] at hsteps
  exact ⟨r, C, pc, prog, inst, y, steps, σ, hnw, hm, hn, hΔ, hbu, hruns, hhalt, hcnt, hedge,
    hsteps⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_03632

end
