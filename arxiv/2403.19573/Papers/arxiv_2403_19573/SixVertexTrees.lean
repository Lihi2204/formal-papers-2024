module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2403_19573.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19573.TreeExamples

/-!
# The Six Non-Isomorphic Trees on Six Vertices (Figure 1)

This module formalizes Figure 1 (`fig:6-verts`) of Bajo–Beck–Vindas-Meléndez, constructing all six
non-isomorphic trees on `Fin 6`, proving each is a tree and all $\binom{6}{2} = 15$ pairs are
non-isomorphic, and proving the exact formulas in $\mathbb{Q}(q)$ for
$[6]_q! \, q^{-6} \, c_{T_i}^{\mathbf{1}}(q)$ together with pairwise distinctness of all six
leading coefficients $c_{T_i}^{\mathbf{1}}(q)$.

## Main declarations

- `tree6_1` .. `tree6_6`, `tree6`: the six 6-vertex trees from Figure 1.
- `isTree_tree6_1` .. `isTree_tree6_6`, `isTree_tree6`: `.IsTree` proofs for all six graphs.
- `isEmpty_iso_tree6`, `isEmpty_iso_tree6_1_2` .. `isEmpty_iso_tree6_5_6`: pairwise non-isomorphism.
- `Part6`, `part6Weight`: the 11 partitions of $6$ and denominator-cleared degree-15 polynomials.
- `fig6Poly_1` .. `fig6Poly_6`, `fig6Poly`: the six Figure 1 polynomials in $\mathbb{Z}[X]$.
- `qChromaticLeadCoeff_tree6_1` .. `qChromaticLeadCoeff_tree6_6`, `qChromaticLeadCoeff_tree6`,
  `qChromaticLeadCoeff_tree6_ne`: exact values and pairwise distinctness in $\mathbb{Q}(q)$.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`): Section 4,
  `fig:6-verts` (lines 848–935).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

open Polynomial (X)

section EdgeVectorGraphs

/-- Computable adjacency relation on `Fin 6` determined by a 5-element edge vector. -/
def adjEdgeVec (edges : Fin 5 → Fin 6 × Fin 6) (u v : Fin 6) : Bool :=
  u != v && (List.finRange 5).any fun i ↦
    let e := edges i; (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Definitional unfolding of `adjEdgeVec`. -/
theorem adjEdgeVec_def (edges : Fin 5 → Fin 6 × Fin 6) (u v : Fin 6) :
    adjEdgeVec edges u v =
      (u != v && (List.finRange 5).any fun i ↦
        let e := edges i; (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) := by
  unfold adjEdgeVec; rfl

private lemma adjEdgeVec_symm (edges : Fin 5 → Fin 6 × Fin 6) {u v : Fin 6}
    (h : adjEdgeVec edges u v = true) : adjEdgeVec edges v u = true := by
  simp only [adjEdgeVec_def, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨i, hi⟩ := h.2; exact ⟨Ne.symm h.1, i, Or.symm hi⟩

private lemma adjEdgeVec_irrefl (edges : Fin 5 → Fin 6 × Fin 6) (u : Fin 6) :
    ¬ adjEdgeVec edges u u = true := by
  simp [adjEdgeVec_def]

private lemma adjEdgeVec_eq_true_iff (edges : Fin 5 → Fin 6 × Fin 6)
    (hnoloop : ∀ i : Fin 5, (edges i).1 ≠ (edges i).2) (u v : Fin 6) :
    adjEdgeVec edges u v = true ↔ ∃ i : Fin 5, s(u, v) = s((edges i).1, (edges i).2) := by
  simp only [adjEdgeVec_def, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩;
      exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact ⟨hnoloop i, i, Or.inl ⟨rfl, rfl⟩⟩;
      exact ⟨(hnoloop i).symm, i, Or.inr ⟨rfl, rfl⟩⟩]

/-- Simple graph on `Fin 6` built from a 5-element edge vector `edges`. -/
def graphOfEdgeVec (edges : Fin 5 → Fin 6 × Fin 6) : SimpleGraph (Fin 6) where
  Adj u v := adjEdgeVec edges u v = true
  symm := ⟨fun _ _ h ↦ adjEdgeVec_symm edges h⟩
  loopless := ⟨fun u h ↦ adjEdgeVec_irrefl edges u h⟩

/-- Definitional characterization of adjacency in `graphOfEdgeVec`. -/
@[simp, grind =] theorem graphOfEdgeVec_adj (edges : Fin 5 → Fin 6 × Fin 6) (u v : Fin 6) :
    (graphOfEdgeVec edges).Adj u v ↔ adjEdgeVec edges u v = true :=
  Iff.rfl

/-- First 6-vertex tree $T_1 = P_6$ (`fig:6-verts`), degree sequence `[2,2,2,2,1,1]`. -/
def tree6_1 : SimpleGraph (Fin 6) := SimpleGraph.pathGraph 6
/-- Definitional unfolding of `tree6_1`. -/
theorem tree6_1_def : tree6_1 = SimpleGraph.pathGraph 6 := by unfold tree6_1; rfl

/-- Second 6-vertex tree $T_2$ (`fig:6-verts`), edges $\{0,2\},\{1,2\},\{2,3\},\{3,4\},\{4,5\}$. -/
def tree6_2 : SimpleGraph (Fin 6) := graphOfEdgeVec ![(0, 2), (1, 2), (2, 3), (3, 4), (4, 5)]
/-- Definitional unfolding of `tree6_2`. -/
theorem tree6_2_def : tree6_2 = graphOfEdgeVec ![(0, 2), (1, 2), (2, 3), (3, 4), (4, 5)] := by
  unfold tree6_2; rfl

/-- Third 6-vertex tree $T_3$ (`fig:6-verts`), edges $\{0,2\},\{1,2\},\{2,3\},\{3,4\},\{3,5\}$. -/
def tree6_3 : SimpleGraph (Fin 6) := graphOfEdgeVec ![(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]
/-- Definitional unfolding of `tree6_3`. -/
theorem tree6_3_def : tree6_3 = graphOfEdgeVec ![(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)] := by
  unfold tree6_3; rfl

/-- Fourth 6-vertex tree $T_4$ (`fig:6-verts`), edges $\{0,1\},\{1,2\},\{2,3\},\{2,4\},\{4,5\}$. -/
def tree6_4 : SimpleGraph (Fin 6) := graphOfEdgeVec ![(0, 1), (1, 2), (2, 3), (2, 4), (4, 5)]
/-- Definitional unfolding of `tree6_4`. -/
theorem tree6_4_def : tree6_4 = graphOfEdgeVec ![(0, 1), (1, 2), (2, 3), (2, 4), (4, 5)] := by
  unfold tree6_4; rfl

/-- Fifth 6-vertex tree $T_5$ (`fig:6-verts`), edges $\{0,1\},\{1,2\},\{1,3\},\{1,4\},\{4,5\}$. -/
def tree6_5 : SimpleGraph (Fin 6) := graphOfEdgeVec ![(0, 1), (1, 2), (1, 3), (1, 4), (4, 5)]
/-- Definitional unfolding of `tree6_5`. -/
theorem tree6_5_def : tree6_5 = graphOfEdgeVec ![(0, 1), (1, 2), (1, 3), (1, 4), (4, 5)] := by
  unfold tree6_5; rfl

/-- Sixth 6-vertex tree $T_6 = S_6$ (`fig:6-verts`), degree sequence `[5,1,1,1,1,1]`. -/
def tree6_6 : SimpleGraph (Fin 6) := SimpleGraph.starGraph (0 : Fin 6)
/-- Definitional unfolding of `tree6_6`. -/
theorem tree6_6_def : tree6_6 = SimpleGraph.starGraph (0 : Fin 6) := by unfold tree6_6; rfl

/-- Indexed family of the six 6-vertex trees from Figure 1 (`fig:6-verts`), rows $1 \dots 6$. -/
def tree6 : Fin 6 → SimpleGraph (Fin 6)
  | 0 => tree6_1 | 1 => tree6_2 | 2 => tree6_3
  | 3 => tree6_4 | 4 => tree6_5 | 5 => tree6_6

/-- Definitional unfolding of `tree6`. -/
theorem tree6_def (i : Fin 6) :
    tree6 i = match i with
      | 0 => tree6_1 | 1 => tree6_2 | 2 => tree6_3
      | 3 => tree6_4 | 4 => tree6_5 | 5 => tree6_6 := by
  unfold tree6; rfl

private def tree6Edges : Fin 6 → Fin 5 → Fin 6 × Fin 6
  | 0 => ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
  | 1 => ![(0, 2), (1, 2), (2, 3), (3, 4), (4, 5)]
  | 2 => ![(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]
  | 3 => ![(0, 1), (1, 2), (2, 3), (2, 4), (4, 5)]
  | 4 => ![(0, 1), (1, 2), (1, 3), (1, 4), (4, 5)]
  | 5 => ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]

private lemma tree6_1_adj (u v : Fin 6) :
    tree6_1.Adj u v ↔ adjEdgeVec (tree6Edges 0) u v = true := by
  rw [tree6_1_def]; revert u v; decide

private lemma tree6_6_adj (u v : Fin 6) :
    tree6_6.Adj u v ↔ adjEdgeVec (tree6Edges 5) u v = true := by
  rw [tree6_6_def]; revert u v; decide

private lemma tree6_adj_iff (i u v : Fin 6) :
    (tree6 i).Adj u v ↔ adjEdgeVec (tree6Edges i) u v = true := by
  fin_cases i
  exacts [tree6_1_adj u v, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, tree6_6_adj u v]

private lemma tree6Edges_noloop (i : Fin 6) (k : Fin 5) :
    (tree6Edges i k).1 ≠ (tree6Edges i k).2 := by
  revert i k; decide

private lemma tree6Edges_inj (i : Fin 6) :
    Function.Injective fun k : Fin 5 ↦ s((tree6Edges i k).1, (tree6Edges i k).2) := by
  intro k₁ k₂ h
  have hdec : ∀ (i : Fin 6) (k₁ k₂ : Fin 5),
      ((tree6Edges i k₁).1 = (tree6Edges i k₂).1 ∧ (tree6Edges i k₁).2 = (tree6Edges i k₂).2) ∨
      ((tree6Edges i k₁).1 = (tree6Edges i k₂).2 ∧ (tree6Edges i k₁).2 = (tree6Edges i k₂).1) →
      k₁ = k₂ := by decide
  rw [Sym2.eq_iff] at h; exact hdec i k₁ k₂ h

end EdgeVectorGraphs

section ReachabilityAndComponents

private structure Vec6 : Type where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

private def Vec6.get (s : Vec6) : Fin 6 → Bool
  | 0 => s.b0 | 1 => s.b1 | 2 => s.b2 | 3 => s.b3 | 4 => s.b4 | 5 => s.b5

private def Vec6.singleton (u : Fin 6) : Vec6 :=
  { b0 := u == 0, b1 := u == 1, b2 := u == 2, b3 := u == 3, b4 := u == 4, b5 := u == 5 }

private lemma Vec6.get_singleton (u v : Fin 6) :
    (Vec6.singleton u).get v = true ↔ u = v := by
  fin_cases u <;> fin_cases v <;> decide

private def reachStep (adj : Fin 6 → Fin 6 → Bool) (s : Vec6) : Vec6 :=
  let next (v : Fin 6) : Bool :=
    s.get v || (s.b0 && adj 0 v) || (s.b1 && adj 1 v) || (s.b2 && adj 2 v) ||
      (s.b3 && adj 3 v) || (s.b4 && adj 4 v) || (s.b5 && adj 5 v)
  { b0 := next 0, b1 := next 1, b2 := next 2, b3 := next 3, b4 := next 4, b5 := next 5 }

private lemma Vec6.get_reachStep (adj : Fin 6 → Fin 6 → Bool) (s : Vec6) (v : Fin 6) :
    (reachStep adj s).get v = true ↔
      s.get v = true ∨ ∃ u : Fin 6, s.get u = true ∧ adj u v = true := by
  fin_cases v <;>
    simp [reachStep, Vec6.get, Fin.exists_fin_succ, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

private def reachN (adj : Fin 6 → Fin 6 → Bool) : ℕ → Fin 6 → Vec6
  | 0, u => Vec6.singleton u
  | n + 1, u => reachStep adj (reachN adj n u)

private lemma reachN_mono (adj : Fin 6 → Fin 6 → Bool) {m n : ℕ} (hmn : m ≤ n) (u v : Fin 6)
    (h : (reachN adj m u).get v = true) : (reachN adj n u).get v = true := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact h
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with hle | rfl
    · exact (Vec6.get_reachStep adj (reachN adj n u) v).mpr (Or.inl (ih hle))
    · exact h

private lemma reachable_of_reachN {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v : Fin 6, adj u v = true → G.Adj u v) (n : ℕ) {u v : Fin 6}
    (h : (reachN adj n u).get v = true) : G.Reachable u v := by
  induction n generalizing v with
  | zero => obtain rfl := (Vec6.get_singleton u v).mp h; exact SimpleGraph.Reachable.refl u
  | succ n ih =>
    rcases (Vec6.get_reachStep adj (reachN adj n u) v).mp h with hv | ⟨w, hw, hwv⟩
    · exact ih hv
    · exact (ih hw).trans (SimpleGraph.Adj.reachable (hadj w v hwv))

private lemma walk_reachN_rev {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v : Fin 6, G.Adj u v → adj u v = true) {u v : Fin 6} (p : G.Walk u v) :
    (reachN adj p.length v).get u = true := by
  induction p with
  | nil => exact (Vec6.get_singleton _ _).mpr rfl
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (Vec6.get_reachStep adj _ a).mpr (Or.inr ⟨b, ih, hadj b a hab.symm⟩)

private lemma reach5_iff_reachable {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v : Fin 6, G.Adj u v ↔ adj u v = true) (u v : Fin 6) :
    (reachN adj 5 u).get v = true ↔ G.Reachable u v := by
  refine ⟨fun h ↦ reachable_of_reachN (fun x y hxy ↦ (hadj x y).mpr hxy) 5 h, fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.symm.exists_isPath
  have hlen : p.length ≤ 5 := Nat.lt_succ_iff.mp (by simpa using hp.length_lt)
  exact reachN_mono adj hlen u v (walk_reachN_rev (fun x y hxy ↦ (hadj x y).mp hxy) p)

end ReachabilityAndComponents

section TreeProofsAndNonIsomorphism

private lemma edgeSet_eq_range_of_edgeVec {G : SimpleGraph (Fin 6)}
    {edges : Fin 5 → Fin 6 × Fin 6} (hnoloop : ∀ k : Fin 5, (edges k).1 ≠ (edges k).2)
    (hadj : ∀ u v : Fin 6, G.Adj u v ↔ adjEdgeVec edges u v = true) :
    G.edgeSet = Set.range (fun k : Fin 5 ↦ s((edges k).1, (edges k).2)) := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, hadj u v, adjEdgeVec_eq_true_iff edges hnoloop u v, Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- Each of the six graphs `tree6 i` ($i : \mathrm{Fin}\, 6$) is a tree. -/
theorem isTree_tree6 (i : Fin 6) : (tree6 i).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · refine reachable_of_reachN (fun x y hxy ↦ (tree6_adj_iff i x y).mpr hxy) 5 ?_
    have hconn : ∀ (i u v : Fin 6), (reachN (adjEdgeVec (tree6Edges i)) 5 u).get v = true := by
      decide
    exact hconn i u v
  · rw [edgeSet_eq_range_of_edgeVec (tree6Edges_noloop i) (tree6_adj_iff i),
      Nat.card_range_of_injective (tree6Edges_inj i)]
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The graph $T_1 = P_6$ is a tree. -/
theorem isTree_tree6_1 : tree6_1.IsTree := isTree_tree6 0
/-- The graph $T_2$ is a tree. -/
theorem isTree_tree6_2 : tree6_2.IsTree := isTree_tree6 1
/-- The graph $T_3$ is a tree. -/
theorem isTree_tree6_3 : tree6_3.IsTree := isTree_tree6 2
/-- The graph $T_4$ is a tree. -/
theorem isTree_tree6_4 : tree6_4.IsTree := isTree_tree6 3
/-- The graph $T_5$ is a tree. -/
theorem isTree_tree6_5 : tree6_5.IsTree := isTree_tree6 4
/-- The graph $T_6 = S_6$ is a tree. -/
theorem isTree_tree6_6 : tree6_6.IsTree := isTree_tree6 5

private def degBool (adj : Fin 6 → Fin 6 → Bool) (v : Fin 6) : ℕ :=
  (List.finRange 6).countP fun w ↦ adj v w

private def deg1Nbrs (adj : Fin 6 → Fin 6 → Bool) (v : Fin 6) : ℕ :=
  (List.finRange 6).countP fun w ↦ adj v w && (degBool adj w == 1)

private def degSigCount (adj : Fin 6 → Fin 6 → Bool) (d e : ℕ) : ℕ :=
  (List.finRange 6).countP fun v ↦ (degBool adj v == d) && (deg1Nbrs adj v == e)

private lemma countP_finRange_eq_card (p : Fin 6 → Bool) :
    (List.finRange 6).countP p = (Finset.univ.filter fun v : Fin 6 ↦ p v = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter p)]
  congr 1; ext v; simp

private lemma countP_iso {p₁ p₂ : Fin 6 → Bool} (e : Fin 6 ≃ Fin 6)
    (he : ∀ v, p₂ (e v) = p₁ v) :
    (List.finRange 6).countP p₂ = (List.finRange 6).countP p₁ := by
  rw [countP_finRange_eq_card, countP_finRange_eq_card]
  refine Finset.card_bij (fun v _ ↦ e.symm v) (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    simpa [← he (e.symm v)] using hv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨e v, by simpa [he] using hv, by simp⟩

private lemma degBool_iso {G₁ G₂ : SimpleGraph (Fin 6)} {adj₁ adj₂ : Fin 6 → Fin 6 → Bool}
    (h₁ : ∀ u v : Fin 6, G₁.Adj u v ↔ adj₁ u v = true)
    (h₂ : ∀ u v : Fin 6, G₂.Adj u v ↔ adj₂ u v = true) (φ : G₁ ≃g G₂) (v : Fin 6) :
    degBool adj₂ (φ v) = degBool adj₁ v :=
  countP_iso φ.toEquiv fun w ↦ Bool.eq_iff_iff.mpr
    ((h₂ (φ v) (φ w)).symm.trans (φ.map_rel_iff.trans (h₁ v w)))

private lemma deg1Nbrs_iso {G₁ G₂ : SimpleGraph (Fin 6)} {adj₁ adj₂ : Fin 6 → Fin 6 → Bool}
    (h₁ : ∀ u v : Fin 6, G₁.Adj u v ↔ adj₁ u v = true)
    (h₂ : ∀ u v : Fin 6, G₂.Adj u v ↔ adj₂ u v = true) (φ : G₁ ≃g G₂) (v : Fin 6) :
    deg1Nbrs adj₂ (φ v) = deg1Nbrs adj₁ v :=
  countP_iso φ.toEquiv fun w ↦ by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    simp only [RelIso.coe_fn_toEquiv]
    exact and_congr ((h₂ (φ v) (φ w)).symm.trans (φ.map_rel_iff.trans (h₁ v w)))
      (by rw [degBool_iso h₁ h₂ φ w])

private lemma degSigCount_iso {G₁ G₂ : SimpleGraph (Fin 6)} {adj₁ adj₂ : Fin 6 → Fin 6 → Bool}
    (h₁ : ∀ u v : Fin 6, G₁.Adj u v ↔ adj₁ u v = true)
    (h₂ : ∀ u v : Fin 6, G₂.Adj u v ↔ adj₂ u v = true) (φ : G₁ ≃g G₂) (d e : ℕ) :
    degSigCount adj₁ d e = degSigCount adj₂ d e :=
  (countP_iso φ.toEquiv fun v ↦ by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      beq_iff_eq, beq_iff_eq]
    simp only [RelIso.coe_fn_toEquiv]
    rw [degBool_iso h₁ h₂ φ v, deg1Nbrs_iso h₁ h₂ φ v]).symm

private def tree6Invariant (i : Fin 6) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let adj := adjEdgeVec (tree6Edges i)
  (degSigCount adj 2 0, degSigCount adj 3 2, degSigCount adj 3 1, degSigCount adj 4 3,
    degSigCount adj 5 5)

private lemma tree6Invariant_ne :
    ∀ i j : Fin 6, i ≠ j → tree6Invariant i ≠ tree6Invariant j := by
  decide

/-- All $\binom{6}{2} = 15$ pairs of trees in `tree6` are pairwise non-isomorphic. -/
theorem isEmpty_iso_tree6 {i j : Fin 6} (hij : i ≠ j) : IsEmpty (tree6 i ≃g tree6 j) := by
  refine ⟨fun φ ↦ tree6Invariant_ne i j hij ?_⟩
  have hi := tree6_adj_iff i; have hj := tree6_adj_iff j
  simp only [tree6Invariant, Prod.mk.injEq]
  exact ⟨degSigCount_iso hi hj φ 2 0, degSigCount_iso hi hj φ 3 2, degSigCount_iso hi hj φ 3 1,
    degSigCount_iso hi hj φ 4 3, degSigCount_iso hi hj φ 5 5⟩

/-- $T_1 \not\simeq T_2$. -/
theorem isEmpty_iso_tree6_1_2 : IsEmpty (tree6_1 ≃g tree6_2) :=
  isEmpty_iso_tree6 (i := 0) (j := 1) (by decide)
/-- $T_1 \not\simeq T_3$. -/
theorem isEmpty_iso_tree6_1_3 : IsEmpty (tree6_1 ≃g tree6_3) :=
  isEmpty_iso_tree6 (i := 0) (j := 2) (by decide)
/-- $T_1 \not\simeq T_4$. -/
theorem isEmpty_iso_tree6_1_4 : IsEmpty (tree6_1 ≃g tree6_4) :=
  isEmpty_iso_tree6 (i := 0) (j := 3) (by decide)
/-- $T_1 \not\simeq T_5$. -/
theorem isEmpty_iso_tree6_1_5 : IsEmpty (tree6_1 ≃g tree6_5) :=
  isEmpty_iso_tree6 (i := 0) (j := 4) (by decide)
/-- $T_1 \not\simeq T_6$. -/
theorem isEmpty_iso_tree6_1_6 : IsEmpty (tree6_1 ≃g tree6_6) :=
  isEmpty_iso_tree6 (i := 0) (j := 5) (by decide)
/-- $T_2 \not\simeq T_3$. -/
theorem isEmpty_iso_tree6_2_3 : IsEmpty (tree6_2 ≃g tree6_3) :=
  isEmpty_iso_tree6 (i := 1) (j := 2) (by decide)
/-- $T_2 \not\simeq T_4$. -/
theorem isEmpty_iso_tree6_2_4 : IsEmpty (tree6_2 ≃g tree6_4) :=
  isEmpty_iso_tree6 (i := 1) (j := 3) (by decide)
/-- $T_2 \not\simeq T_5$. -/
theorem isEmpty_iso_tree6_2_5 : IsEmpty (tree6_2 ≃g tree6_5) :=
  isEmpty_iso_tree6 (i := 1) (j := 4) (by decide)
/-- $T_2 \not\simeq T_6$. -/
theorem isEmpty_iso_tree6_2_6 : IsEmpty (tree6_2 ≃g tree6_6) :=
  isEmpty_iso_tree6 (i := 1) (j := 5) (by decide)
/-- $T_3 \not\simeq T_4$. -/
theorem isEmpty_iso_tree6_3_4 : IsEmpty (tree6_3 ≃g tree6_4) :=
  isEmpty_iso_tree6 (i := 2) (j := 3) (by decide)
/-- $T_3 \not\simeq T_5$. -/
theorem isEmpty_iso_tree6_3_5 : IsEmpty (tree6_3 ≃g tree6_5) :=
  isEmpty_iso_tree6 (i := 2) (j := 4) (by decide)
/-- $T_3 \not\simeq T_6$. -/
theorem isEmpty_iso_tree6_3_6 : IsEmpty (tree6_3 ≃g tree6_6) :=
  isEmpty_iso_tree6 (i := 2) (j := 5) (by decide)
/-- $T_4 \not\simeq T_5$. -/
theorem isEmpty_iso_tree6_4_5 : IsEmpty (tree6_4 ≃g tree6_5) :=
  isEmpty_iso_tree6 (i := 3) (j := 4) (by decide)
/-- $T_4 \not\simeq T_6$. -/
theorem isEmpty_iso_tree6_4_6 : IsEmpty (tree6_4 ≃g tree6_6) :=
  isEmpty_iso_tree6 (i := 3) (j := 5) (by decide)
/-- $T_5 \not\simeq T_6$. -/
theorem isEmpty_iso_tree6_5_6 : IsEmpty (tree6_5 ≃g tree6_6) :=
  isEmpty_iso_tree6 (i := 4) (j := 5) (by decide)

end TreeProofsAndNonIsomorphism

section PartitionsOfSix

/-- The 11 integer partitions of $6$. -/
inductive Part6 : Type
  /-- Partition $[6]$. -/ | p6
  /-- Partition $[5, 1]$. -/ | p5_1
  /-- Partition $[4, 2]$. -/ | p4_2
  /-- Partition $[4, 1, 1]$. -/ | p4_1_1
  /-- Partition $[3, 3]$. -/ | p3_3
  /-- Partition $[3, 2, 1]$. -/ | p3_2_1
  /-- Partition $[3, 1, 1, 1]$. -/ | p3_1_1_1
  /-- Partition $[2, 2, 2]$. -/ | p2_2_2
  /-- Partition $[2, 2, 1, 1]$. -/ | p2_2_1_1
  /-- Partition $[2, 1, 1, 1, 1]$. -/ | p2_1_1_1_1
  /-- Partition $[1, 1, 1, 1, 1, 1]$. -/ | p1_1_1_1_1_1
  deriving DecidableEq, Repr

/-- The list of parts of a partition in `Part6`. -/
def Part6.parts : Part6 → List ℕ
  | .p6 => [6] | .p5_1 => [5, 1] | .p4_2 => [4, 2] | .p4_1_1 => [4, 1, 1]
  | .p3_3 => [3, 3] | .p3_2_1 => [3, 2, 1] | .p3_1_1_1 => [3, 1, 1, 1]
  | .p2_2_2 => [2, 2, 2] | .p2_2_1_1 => [2, 2, 1, 1] | .p2_1_1_1_1 => [2, 1, 1, 1, 1]
  | .p1_1_1_1_1_1 => [1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `Part6.parts`. -/
theorem Part6.parts_def (p : Part6) :
    p.parts = match p with
      | .p6 => [6] | .p5_1 => [5, 1] | .p4_2 => [4, 2] | .p4_1_1 => [4, 1, 1]
      | .p3_3 => [3, 3] | .p3_2_1 => [3, 2, 1] | .p3_1_1_1 => [3, 1, 1, 1]
      | .p2_2_2 => [2, 2, 2] | .p2_2_1_1 => [2, 2, 1, 1] | .p2_1_1_1_1 => [2, 1, 1, 1, 1]
      | .p1_1_1_1_1_1 => [1, 1, 1, 1, 1, 1] := by
  unfold Part6.parts; rfl

private def part6All : List Part6 :=
  [.p6, .p5_1, .p4_2, .p4_1_1, .p3_3, .p3_2_1, .p3_1_1_1, .p2_2_2, .p2_2_1_1, .p2_1_1_1_1,
    .p1_1_1_1_1_1]

private lemma mem_part6All (p : Part6) : p ∈ part6All := by cases p <;> simp [part6All]
private lemma nodup_part6All : part6All.Nodup := by decide

private lemma forall_part6_of_all {P : Part6 → Prop} [DecidablePred P]
    (h : part6All.all (fun p ↦ decide (P p)) = true) (p : Part6) : P p := by
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h p (mem_part6All p))

/-- Polynomial in $\mathbb{Z}[X]$ encoded by a list `[c₀, c₁, ...]` of coefficients. -/
noncomputable def intPolyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * intPolyOfList cs

/-- Definitional unfolding of `intPolyOfList` on the empty list. -/
theorem intPolyOfList_nil : intPolyOfList [] = 0 := intPolyOfList.eq_1

/-- Definitional unfolding of `intPolyOfList` on `c :: cs`. -/
theorem intPolyOfList_cons (c : ℤ) (cs : List ℤ) :
    intPolyOfList (c :: cs) = Polynomial.C c + Polynomial.X * intPolyOfList cs :=
  intPolyOfList.eq_2 c cs

private def listIntAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: listIntAdd xs ys

private def listIntSMul (a : ℤ) : List ℤ → List ℤ
  | [] => [] | x :: xs => (a * x) :: listIntSMul a xs

private def listIntMul : List ℤ → List ℤ → List ℤ
  | [], _ => [] | x :: xs, ys => listIntAdd (listIntSMul x ys) (0 :: listIntMul xs ys)

private lemma intPolyOfList_add (xs ys : List ℤ) :
    intPolyOfList (listIntAdd xs ys) = intPolyOfList xs + intPolyOfList ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listIntAdd, intPolyOfList_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listIntAdd, intPolyOfList_nil]
    | cons y ys => simp only [listIntAdd, intPolyOfList_cons, ih, map_add]; ring

private lemma intPolyOfList_smul (a : ℤ) (xs : List ℤ) :
    intPolyOfList (listIntSMul a xs) = Polynomial.C a * intPolyOfList xs := by
  induction xs with
  | nil => simp [listIntSMul, intPolyOfList_nil]
  | cons x xs ih => simp only [listIntSMul, intPolyOfList_cons, ih, map_mul]; ring

private lemma intPolyOfList_mul (xs ys : List ℤ) :
    intPolyOfList (listIntMul xs ys) = intPolyOfList xs * intPolyOfList ys := by
  induction xs with
  | nil => simp [listIntMul, intPolyOfList_nil]
  | cons x xs ih =>
    simp only [listIntMul, intPolyOfList_add, intPolyOfList_smul, intPolyOfList_cons, ih,
      map_zero, zero_add]
    ring

private lemma intPolyOfList_coeff (xs : List ℤ) (n : ℕ) :
    (intPolyOfList xs).coeff n = xs.getD n 0 := by
  induction xs generalizing n with
  | nil => simp [intPolyOfList_nil]
  | cons x xs ih =>
    cases n with
    | zero => simp [intPolyOfList_cons]
    | succ n =>
      rw [intPolyOfList_cons, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), zero_add,
        Polynomial.coeff_X_mul, ih]
      rfl

private lemma intPolyOfList_eq_of_fin24 {xs ys : List ℤ}
    (hx : xs.length ≤ 24) (hy : ys.length ≤ 24)
    (h : ∀ k : Fin 24, xs.getD k.1 0 = ys.getD k.1 0) :
    intPolyOfList xs = intPolyOfList ys := by
  ext n
  rw [intPolyOfList_coeff, intPolyOfList_coeff]
  by_cases hn : n < 24
  · exact h ⟨n, hn⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

/-- Coefficient list `[c₀, c₁, ..., c₁₅]` of the weight polynomial for each partition in `Part6`.
-/
def part6Coeffs : Part6 → List ℤ
  | .p6 => [1, -1, -1, 0, 0, 1, 1, 1, -1, -1, -1, 0, 0, 1, 1, -1]
  | .p5_1 => [1, 0, -1, -1, -1, 1, 0, 1, 1, 0, 1, -1, -1, -1, 0, 1]
  | .p4_2 => [1, -1, 0, -1, 1, -1, 0, 1, 1, 0, -1, 1, -1, 0, -1, 1]
  | .p4_1_1 => [1, 1, 0, -1, -1, -1, -2, -1, 1, 2, 1, 1, 1, 0, -1, -1]
  | .p3_3 => [1, -1, -1, 2, -2, -1, 3, -1, -1, 3, -1, -2, 2, -1, -1, 1]
  | .p3_2_1 => [1, 0, 0, 0, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1]
  | .p3_1_1_1 => [1, 2, 2, 2, 1, -1, -3, -4, -4, -3, -1, 1, 2, 2, 2, 1]
  | .p2_2_2 => [1, -1, 2, -3, 3, -5, 4, -5, 5, -4, 5, -3, 3, -2, 1, -1]
  | .p2_2_1_1 => [1, 1, 2, 1, 1, -1, -2, -3, -3, -2, -1, 1, 1, 2, 1, 1]
  | .p2_1_1_1_1 => [1, 3, 6, 9, 11, 11, 8, 3, -3, -8, -11, -11, -9, -6, -3, -1]
  | .p1_1_1_1_1_1 => [1, 5, 14, 29, 49, 71, 90, 101, 101, 90, 71, 49, 29, 14, 5, 1]

/-- Definitional unfolding of `part6Coeffs`. -/
theorem part6Coeffs_def (p : Part6) :
    part6Coeffs p = match p with
      | .p6 => [1, -1, -1, 0, 0, 1, 1, 1, -1, -1, -1, 0, 0, 1, 1, -1]
      | .p5_1 => [1, 0, -1, -1, -1, 1, 0, 1, 1, 0, 1, -1, -1, -1, 0, 1]
      | .p4_2 => [1, -1, 0, -1, 1, -1, 0, 1, 1, 0, -1, 1, -1, 0, -1, 1]
      | .p4_1_1 => [1, 1, 0, -1, -1, -1, -2, -1, 1, 2, 1, 1, 1, 0, -1, -1]
      | .p3_3 => [1, -1, -1, 2, -2, -1, 3, -1, -1, 3, -1, -2, 2, -1, -1, 1]
      | .p3_2_1 => [1, 0, 0, 0, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1]
      | .p3_1_1_1 => [1, 2, 2, 2, 1, -1, -3, -4, -4, -3, -1, 1, 2, 2, 2, 1]
      | .p2_2_2 => [1, -1, 2, -3, 3, -5, 4, -5, 5, -4, 5, -3, 3, -2, 1, -1]
      | .p2_2_1_1 => [1, 1, 2, 1, 1, -1, -2, -3, -3, -2, -1, 1, 1, 2, 1, 1]
      | .p2_1_1_1_1 => [1, 3, 6, 9, 11, 11, 8, 3, -3, -8, -11, -11, -9, -6, -3, -1]
      | .p1_1_1_1_1_1 => [1, 5, 14, 29, 49, 71, 90, 101, 101, 90, 71, 49, 29, 14, 5, 1] := by
  unfold part6Coeffs; rfl

/-- The polynomial $\prod_{k=1}^6 (1 - X^k) / \prod_{m \in p} (1 - X^m) \in \mathbb{Z}[X]$
associated to each partition $p$ of $6$. -/
noncomputable def part6Weight (p : Part6) : Polynomial ℤ := intPolyOfList (part6Coeffs p)

/-- Definitional unfolding of `part6Weight`. -/
theorem part6Weight_def (p : Part6) : part6Weight p = intPolyOfList (part6Coeffs p) := by
  unfold part6Weight; rfl

private def denFactorList : ℕ → List ℤ
  | 1 => [1, -1] | 2 => [1, 0, -1] | 3 => [1, 0, 0, -1]
  | 4 => [1, 0, 0, 0, -1] | 5 => [1, 0, 0, 0, 0, -1] | _ => [1, 0, 0, 0, 0, 0, -1]

private lemma intPolyOfList_denFactorList {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    intPolyOfList (denFactorList k) = 1 - Polynomial.X ^ k := by
  interval_cases k <;> simp [denFactorList, intPolyOfList_cons, intPolyOfList_nil] <;> ring

private def listProdInt (ls : List (List ℤ)) : List ℤ := ls.foldr listIntMul [1]

private lemma intPolyOfList_listProdInt (ls : List (List ℤ)) :
    intPolyOfList (listProdInt ls) = (ls.map intPolyOfList).prod := by
  induction ls with
  | nil => simp [listProdInt, intPolyOfList_cons, intPolyOfList_nil]
  | cons l ls ih =>
    simp only [listProdInt, List.foldr_cons, intPolyOfList_mul, List.map_cons, List.prod_cons]
    exact congrArg (intPolyOfList l * ·) ih

private lemma part6_parts_bounds (p : Part6) : ∀ k ∈ p.parts, 1 ≤ k ∧ k ≤ 6 := by
  cases p <;> decide

private lemma part6_parts_pos (p : Part6) : ∀ k ∈ p.parts, 0 < k := fun k hk ↦
  (part6_parts_bounds p k hk).1

/-- Exact denominator-clearing identity for `part6Weight`. -/
theorem part6Weight_mul_parts_prod (p : Part6) :
    part6Weight p * (p.parts.map fun k ↦ 1 - Polynomial.X ^ k).prod =
      ∏ k ∈ Finset.Icc 1 6, (1 - Polynomial.X ^ k) := by
  let denList := listProdInt (p.parts.map denFactorList)
  let numList := listProdInt ([1, 2, 3, 4, 5, 6].map denFactorList)
  have hden : (p.parts.map fun k ↦ 1 - Polynomial.X ^ k).prod = intPolyOfList denList := by
    rw [intPolyOfList_listProdInt, List.map_map]
    congr 1; refine List.map_congr_left fun k hk ↦ ?_
    have hb := part6_parts_bounds p k hk; exact (intPolyOfList_denFactorList hb.1 hb.2).symm
  have hnum : (∏ k ∈ Finset.Icc 1 6, (1 - Polynomial.X ^ k : Polynomial ℤ)) =
      intPolyOfList numList := by
    have hIcc : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc]
    have hlist :
        ([1, 2, 3, 4, 5, 6].map fun k ↦ (1 - Polynomial.X ^ k : Polynomial ℤ)).prod =
          ∏ k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), (1 - Polynomial.X ^ k) := by
      simp [Finset.prod_insert]
    rw [← hlist, intPolyOfList_listProdInt, List.map_map]
    congr 1; refine List.map_congr_left fun k hk ↦ ?_
    have hk16 : 1 ≤ k ∧ k ≤ 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    exact (intPolyOfList_denFactorList hk16.1 hk16.2).symm
  rw [part6Weight_def, hden, hnum, ← intPolyOfList_mul]
  have hlen1_all : part6All.all (fun p ↦ decide
      ((listIntMul (part6Coeffs p) (listProdInt (p.parts.map denFactorList))).length ≤ 24)) =
      true := by decide
  have hlen2 : (listProdInt ([1, 2, 3, 4, 5, 6].map denFactorList)).length ≤ 24 := by decide
  have hcoeff_all : part6All.all (fun p ↦ decide (∀ k : Fin 24,
      (listIntMul (part6Coeffs p) (listProdInt (p.parts.map denFactorList))).getD k.1 0 =
        (listProdInt ([1, 2, 3, 4, 5, 6].map denFactorList)).getD k.1 0)) = true := by decide
  exact intPolyOfList_eq_of_fin24 (forall_part6_of_all hlen1_all p) hlen2
    (forall_part6_of_all hcoeff_all p)

end PartitionsOfSix

section ComponentPartitionExtraction

private def reach5 (adj : Fin 6 → Fin 6 → Bool) (u : Fin 6) : Vec6 := reachN adj 5 u

private def isCompMin (adj : Fin 6 → Fin 6 → Bool) (v : Fin 6) : Bool :=
  !(List.finRange 6).any fun u ↦ decide (u < v) && (reach5 adj v).get u

private def compSize (adj : Fin 6 → Fin 6 → Bool) (v : Fin 6) : ℕ :=
  (List.finRange 6).countP fun w ↦ (reach5 adj v).get w

private def compSizes (adj : Fin 6 → Fin 6 → Bool) : List ℕ :=
  ((List.finRange 6).filter fun v ↦ isCompMin adj v).map (compSize adj)

private lemma isCompMin_eq_true_iff {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v : Fin 6, G.Adj u v ↔ adj u v = true) (v : Fin 6) :
    isCompMin adj v = true ↔ ∀ u : Fin 6, G.Reachable v u → v ≤ u := by
  simp only [isCompMin, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
  constructor
  · intro h u hu; by_contra! huv; exact h u huv ((reach5_iff_reachable hadj v u).mpr hu)
  · intro h u huv hreach; exact (not_le_of_gt huv) (h u ((reach5_iff_reachable hadj v u).mp hreach))

private lemma prod_compSizes {G : SimpleGraph (Fin 6)} {adj : Fin 6 → Fin 6 → Bool}
    (hadj : ∀ u v : Fin 6, G.Adj u v ↔ adj u v = true)
    {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ((compSizes adj).map f).prod =
      ∏ C : G.ConnectedComponent, f (Nat.card {v : Fin 6 // G.connectedComponentMk v = C}) := by
  classical
  rw [compSizes, List.map_map]
  rw [← List.prod_toFinset _ ((List.nodup_finRange 6).filter _)]
  have hfin : ((List.finRange 6).filter fun v ↦ isCompMin adj v).toFinset =
      Finset.univ.filter fun v : Fin 6 ↦ isCompMin adj v = true := by ext v; simp
  rw [hfin]
  refine Finset.prod_bij (fun v _ ↦ G.connectedComponentMk v) (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isCompMin_eq_true_iff hadj] at hv₁ hv₂
    rw [SimpleGraph.ConnectedComponent.eq] at heq
    exact le_antisymm (hv₁ v₂ heq) (hv₂ v₁ heq.symm)
  · intro C _
    let S : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 ↦ G.connectedComponentMk v = C
    have hne : S.Nonempty := by
      obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let v₀ := S.min' hne
    have hmk : G.connectedComponentMk v₀ = C := (Finset.mem_filter.mp (S.min'_mem hne)).2
    refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmk⟩
    rw [isCompMin_eq_true_iff hadj]; intro u hu
    exact S.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← hmk, SimpleGraph.ConnectedComponent.eq]; exact hu.symm⟩)
  · intro v _; refine congrArg f ?_
    dsimp only [compSize]
    rw [countP_finRange_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun w _ ↦ ?_)
    simp only [reach5, reach5_iff_reachable hadj, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x] | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => [] | x :: xs => insertDesc x (sortDesc xs)

private lemma insertDesc_perm (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertDesc]; split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertDesc_perm x (sortDesc xs)).trans (List.Perm.cons x ih)

private def partOfList : List ℕ → Part6
  | [6] => .p6 | [5, 1] => .p5_1 | [4, 2] => .p4_2 | [4, 1, 1] => .p4_1_1
  | [3, 3] => .p3_3 | [3, 2, 1] => .p3_2_1 | [3, 1, 1, 1] => .p3_1_1_1
  | [2, 2, 2] => .p2_2_2 | [2, 2, 1, 1] => .p2_2_1_1 | [2, 1, 1, 1, 1] => .p2_1_1_1_1
  | _ => .p1_1_1_1_1_1

private def adjMask (edges : Fin 5 → Fin 6 × Fin 6) (mask : Fin 32) (u v : Fin 6) : Bool :=
  u != v && (List.finRange 5).any fun i ↦
    mask.1.testBit i.1 && let e := edges i; (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def part6OfMask (edges : Fin 5 → Fin 6 × Fin 6) (mask : Fin 32) : Part6 :=
  partOfList (sortDesc (compSizes (adjMask edges mask)))

private def part6Count (edges : Fin 5 → Fin 6 × Fin 6) (p : Part6) : ℕ :=
  (List.finRange 32).countP fun mask ↦ part6OfMask edges mask == p

private lemma part6OfMask_parts_eq : ∀ (i : Fin 6) (mask : Fin 32),
    (part6OfMask (tree6Edges i) mask).parts = sortDesc (compSizes (adjMask (tree6Edges i) mask)) :=
  by decide

end ComponentPartitionExtraction

section Figure1Polynomials

/-- Polynomial in Figure 1 (`fig:6-verts`) for $T_1 = P_6$. -/
noncomputable def fig6Poly_1 : Polynomial ℤ :=
  2 * Polynomial.X ^ 12 + 8 * Polynomial.X ^ 11 + 18 * Polynomial.X ^ 10 + 36 * Polynomial.X ^ 9 +
    62 * Polynomial.X ^ 8 + 78 * Polynomial.X ^ 7 + 102 * Polynomial.X ^ 6 +
    102 * Polynomial.X ^ 5 + 106 * Polynomial.X ^ 4 + 80 * Polynomial.X ^ 3 +
    62 * Polynomial.X ^ 2 + 32 * Polynomial.X + 32
/-- Definitional unfolding of `fig6Poly_1`. -/
theorem fig6Poly_1_def : fig6Poly_1 = 2 * Polynomial.X ^ 12 + 8 * Polynomial.X ^ 11 +
    18 * Polynomial.X ^ 10 + 36 * Polynomial.X ^ 9 + 62 * Polynomial.X ^ 8 + 78 * Polynomial.X ^ 7 +
    102 * Polynomial.X ^ 6 + 102 * Polynomial.X ^ 5 + 106 * Polynomial.X ^ 4 +
    80 * Polynomial.X ^ 3 + 62 * Polynomial.X ^ 2 + 32 * Polynomial.X + 32 := by
  unfold fig6Poly_1; rfl

/-- Polynomial in Figure 1 (`fig:6-verts`) for $T_2$. -/
noncomputable def fig6Poly_2 : Polynomial ℤ :=
  Polynomial.X ^ 13 + Polynomial.X ^ 12 + 10 * Polynomial.X ^ 11 + 16 * Polynomial.X ^ 10 +
    41 * Polynomial.X ^ 9 + 57 * Polynomial.X ^ 8 + 81 * Polynomial.X ^ 7 +
    95 * Polynomial.X ^ 6 + 108 * Polynomial.X ^ 5 + 100 * Polynomial.X ^ 4 +
    83 * Polynomial.X ^ 3 + 59 * Polynomial.X ^ 2 + 36 * Polynomial.X + 32
/-- Definitional unfolding of `fig6Poly_2`. -/
theorem fig6Poly_2_def : fig6Poly_2 = Polynomial.X ^ 13 + Polynomial.X ^ 12 +
    10 * Polynomial.X ^ 11 + 16 * Polynomial.X ^ 10 + 41 * Polynomial.X ^ 9 +
    57 * Polynomial.X ^ 8 + 81 * Polynomial.X ^ 7 + 95 * Polynomial.X ^ 6 +
    108 * Polynomial.X ^ 5 + 100 * Polynomial.X ^ 4 + 83 * Polynomial.X ^ 3 +
    59 * Polynomial.X ^ 2 + 36 * Polynomial.X + 32 := by unfold fig6Poly_2; rfl

/-- Polynomial in Figure 1 (`fig:6-verts`) for $T_3$. -/
noncomputable def fig6Poly_3 : Polynomial ℤ :=
  4 * Polynomial.X ^ 12 + 8 * Polynomial.X ^ 11 + 18 * Polynomial.X ^ 10 + 42 * Polynomial.X ^ 9 +
    58 * Polynomial.X ^ 8 + 78 * Polynomial.X ^ 7 + 92 * Polynomial.X ^ 6 +
    110 * Polynomial.X ^ 5 + 98 * Polynomial.X ^ 4 + 82 * Polynomial.X ^ 3 +
    58 * Polynomial.X ^ 2 + 40 * Polynomial.X + 32
/-- Definitional unfolding of `fig6Poly_3`. -/
theorem fig6Poly_3_def : fig6Poly_3 = 4 * Polynomial.X ^ 12 + 8 * Polynomial.X ^ 11 +
    18 * Polynomial.X ^ 10 + 42 * Polynomial.X ^ 9 + 58 * Polynomial.X ^ 8 + 78 * Polynomial.X ^ 7 +
    92 * Polynomial.X ^ 6 + 110 * Polynomial.X ^ 5 + 98 * Polynomial.X ^ 4 +
    82 * Polynomial.X ^ 3 + 58 * Polynomial.X ^ 2 + 40 * Polynomial.X + 32 := by
  unfold fig6Poly_3; rfl

/-- Polynomial in Figure 1 (`fig:6-verts`) for $T_4$. -/
noncomputable def fig6Poly_4 : Polynomial ℤ :=
  2 * Polynomial.X ^ 12 + 9 * Polynomial.X ^ 11 + 20 * Polynomial.X ^ 10 + 34 * Polynomial.X ^ 9 +
    65 * Polynomial.X ^ 8 + 77 * Polynomial.X ^ 7 + 96 * Polynomial.X ^ 6 +
    104 * Polynomial.X ^ 5 + 107 * Polynomial.X ^ 4 + 76 * Polynomial.X ^ 3 +
    62 * Polynomial.X ^ 2 + 36 * Polynomial.X + 32
/-- Definitional unfolding of `fig6Poly_4`. -/
theorem fig6Poly_4_def : fig6Poly_4 = 2 * Polynomial.X ^ 12 + 9 * Polynomial.X ^ 11 +
    20 * Polynomial.X ^ 10 + 34 * Polynomial.X ^ 9 + 65 * Polynomial.X ^ 8 + 77 * Polynomial.X ^ 7 +
    96 * Polynomial.X ^ 6 + 104 * Polynomial.X ^ 5 + 107 * Polynomial.X ^ 4 +
    76 * Polynomial.X ^ 3 + 62 * Polynomial.X ^ 2 + 36 * Polynomial.X + 32 := by
  unfold fig6Poly_4; rfl

/-- Polynomial in Figure 1 (`fig:6-verts`) for $T_5$. -/
noncomputable def fig6Poly_5 : Polynomial ℤ :=
  Polynomial.X ^ 13 + 3 * Polynomial.X ^ 12 + 11 * Polynomial.X ^ 11 + 18 * Polynomial.X ^ 10 +
    39 * Polynomial.X ^ 9 + 60 * Polynomial.X ^ 8 + 78 * Polynomial.X ^ 7 +
    87 * Polynomial.X ^ 6 + 110 * Polynomial.X ^ 5 + 101 * Polynomial.X ^ 4 +
    79 * Polynomial.X ^ 3 + 59 * Polynomial.X ^ 2 + 42 * Polynomial.X + 32
/-- Definitional unfolding of `fig6Poly_5`. -/
theorem fig6Poly_5_def : fig6Poly_5 = Polynomial.X ^ 13 + 3 * Polynomial.X ^ 12 +
    11 * Polynomial.X ^ 11 + 18 * Polynomial.X ^ 10 + 39 * Polynomial.X ^ 9 +
    60 * Polynomial.X ^ 8 + 78 * Polynomial.X ^ 7 + 87 * Polynomial.X ^ 6 +
    110 * Polynomial.X ^ 5 + 101 * Polynomial.X ^ 4 + 79 * Polynomial.X ^ 3 +
    59 * Polynomial.X ^ 2 + 42 * Polynomial.X + 32 := by unfold fig6Poly_5; rfl

/-- Polynomial in Figure 1 (`fig:6-verts`) for $T_6 = S_6$. -/
noncomputable def fig6Poly_6 : Polynomial ℤ :=
  Polynomial.X ^ 14 + 9 * Polynomial.X ^ 12 + 9 * Polynomial.X ^ 11 + 20 * Polynomial.X ^ 10 +
    39 * Polynomial.X ^ 9 + 60 * Polynomial.X ^ 8 + 72 * Polynomial.X ^ 7 +
    81 * Polynomial.X ^ 6 + 112 * Polynomial.X ^ 5 + 99 * Polynomial.X ^ 4 +
    79 * Polynomial.X ^ 3 + 58 * Polynomial.X ^ 2 + 49 * Polynomial.X + 32
/-- Definitional unfolding of `fig6Poly_6`. -/
theorem fig6Poly_6_def : fig6Poly_6 = Polynomial.X ^ 14 + 9 * Polynomial.X ^ 12 +
    9 * Polynomial.X ^ 11 + 20 * Polynomial.X ^ 10 + 39 * Polynomial.X ^ 9 + 60 * Polynomial.X ^ 8 +
    72 * Polynomial.X ^ 7 + 81 * Polynomial.X ^ 6 + 112 * Polynomial.X ^ 5 +
    99 * Polynomial.X ^ 4 + 79 * Polynomial.X ^ 3 + 58 * Polynomial.X ^ 2 +
    49 * Polynomial.X + 32 := by unfold fig6Poly_6; rfl

/-- Indexed family of the six Figure 1 polynomials in $\mathbb{Z}[X]$. -/
noncomputable def fig6Poly : Fin 6 → Polynomial ℤ
  | 0 => fig6Poly_1 | 1 => fig6Poly_2 | 2 => fig6Poly_3
  | 3 => fig6Poly_4 | 4 => fig6Poly_5 | 5 => fig6Poly_6

/-- Definitional unfolding of `fig6Poly`. -/
theorem fig6Poly_def (i : Fin 6) :
    fig6Poly i = match i with
      | 0 => fig6Poly_1 | 1 => fig6Poly_2 | 2 => fig6Poly_3
      | 3 => fig6Poly_4 | 4 => fig6Poly_5 | 5 => fig6Poly_6 := by
  unfold fig6Poly; rfl

private def fig6Coeffs : Fin 6 → List ℤ
  | 0 => [32, 32, 62, 80, 106, 102, 102, 78, 62, 36, 18, 8, 2]
  | 1 => [32, 36, 59, 83, 100, 108, 95, 81, 57, 41, 16, 10, 1, 1]
  | 2 => [32, 40, 58, 82, 98, 110, 92, 78, 58, 42, 18, 8, 4]
  | 3 => [32, 36, 62, 76, 107, 104, 96, 77, 65, 34, 20, 9, 2]
  | 4 => [32, 42, 59, 79, 101, 110, 87, 78, 60, 39, 18, 11, 3, 1]
  | 5 => [32, 49, 58, 79, 99, 112, 81, 72, 60, 39, 20, 9, 9, 0, 1]

private lemma fig6Poly_eq_intPolyOfList (i : Fin 6) :
    fig6Poly i = intPolyOfList (fig6Coeffs i) := by
  fin_cases i <;>
    simp [fig6Poly_def, fig6Poly_1_def, fig6Poly_2_def, fig6Poly_3_def, fig6Poly_4_def,
      fig6Poly_5_def, fig6Poly_6_def, fig6Coeffs, intPolyOfList_cons, intPolyOfList_nil] <;>
    ring

private def tree6TargetCount : Fin 6 → Part6 → ℕ
  | 0, .p6 => 1 | 0, .p5_1 => 2 | 0, .p4_2 => 2 | 0, .p4_1_1 => 3 | 0, .p3_3 => 1
  | 0, .p3_2_1 => 6 | 0, .p3_1_1_1 => 4 | 0, .p2_2_2 => 1 | 0, .p2_2_1_1 => 6
  | 0, .p2_1_1_1_1 => 5 | 0, .p1_1_1_1_1_1 => 1
  | 1, .p6 => 1 | 1, .p5_1 => 3 | 1, .p4_2 => 1 | 1, .p4_1_1 => 4 | 1, .p3_3 => 1
  | 1, .p3_2_1 => 6 | 1, .p3_1_1_1 => 5 | 1, .p2_2_2 => 0 | 1, .p2_2_1_1 => 5
  | 1, .p2_1_1_1_1 => 5 | 1, .p1_1_1_1_1_1 => 1
  | 2, .p6 => 1 | 2, .p5_1 => 4 | 2, .p4_2 => 0 | 2, .p4_1_1 => 6 | 2, .p3_3 => 1
  | 2, .p3_2_1 => 4 | 2, .p3_1_1_1 => 6 | 2, .p2_2_2 => 0 | 2, .p2_2_1_1 => 4
  | 2, .p2_1_1_1_1 => 5 | 2, .p1_1_1_1_1_1 => 1
  | 3, .p6 => 1 | 3, .p5_1 => 3 | 3, .p4_2 => 2 | 3, .p4_1_1 => 5 | 3, .p3_3 => 0
  | 3, .p3_2_1 => 4 | 3, .p3_1_1_1 => 5 | 3, .p2_2_2 => 1 | 3, .p2_2_1_1 => 5
  | 3, .p2_1_1_1_1 => 5 | 3, .p1_1_1_1_1_1 => 1
  | 4, .p6 => 1 | 4, .p5_1 => 4 | 4, .p4_2 => 1 | 4, .p4_1_1 => 7 | 4, .p3_3 => 0
  | 4, .p3_2_1 => 3 | 4, .p3_1_1_1 => 7 | 4, .p2_2_2 => 0 | 4, .p2_2_1_1 => 3
  | 4, .p2_1_1_1_1 => 5 | 4, .p1_1_1_1_1_1 => 1
  | 5, .p6 => 1 | 5, .p5_1 => 5 | 5, .p4_2 => 0 | 5, .p4_1_1 => 10 | 5, .p3_3 => 0
  | 5, .p3_2_1 => 0 | 5, .p3_1_1_1 => 10 | 5, .p2_2_2 => 0 | 5, .p2_2_1_1 => 0
  | 5, .p2_1_1_1_1 => 5 | 5, .p1_1_1_1_1_1 => 1

private lemma part6Count_eq_tree6TargetCount (i : Fin 6) (p : Part6) :
    part6Count (tree6Edges i) p = tree6TargetCount i p := by
  have hall : (List.finRange 6).all (fun j ↦
      part6All.all (fun q ↦ decide (part6Count (tree6Edges j) q = tree6TargetCount j q))) =
      true := by decide
  rw [List.all_eq_true] at hall; have hi := hall i (List.mem_finRange i)
  rw [List.all_eq_true] at hi; exact of_decide_eq_true (hi p (mem_part6All p))

private def listSumInt (ls : List (List ℤ)) : List ℤ := ls.foldr listIntAdd []

private lemma intPolyOfList_listSumInt (ls : List (List ℤ)) :
    intPolyOfList (listSumInt ls) = (ls.map intPolyOfList).sum := by
  induction ls with
  | nil => simp [listSumInt, intPolyOfList_nil]
  | cons l ls ih =>
    simp only [listSumInt, List.foldr_cons, intPolyOfList_add, List.map_cons, List.sum_cons]
    exact congrArg (intPolyOfList l + ·) ih

private lemma sum_tree6TargetCount_mul_part6Weight (i : Fin 6) :
    (part6All.map fun p ↦ (tree6TargetCount i p : ℤ) • part6Weight p).sum = fig6Poly i := by
  let lhsList := listSumInt (part6All.map fun p ↦ listIntSMul (tree6TargetCount i p : ℤ)
    (part6Coeffs p))
  have hlhs : (part6All.map fun p ↦ (tree6TargetCount i p : ℤ) • part6Weight p).sum =
      intPolyOfList lhsList := by
    rw [intPolyOfList_listSumInt, List.map_map]; congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    change (tree6TargetCount i p : ℤ) • part6Weight p =
      intPolyOfList (listIntSMul (tree6TargetCount i p : ℤ) (part6Coeffs p))
    rw [intPolyOfList_smul, part6Weight_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast,
      Int.cast_id]
  rw [hlhs, fig6Poly_eq_intPolyOfList i]
  have hlen1 : ∀ i : Fin 6, (listSumInt (part6All.map fun p ↦
      listIntSMul (tree6TargetCount i p : ℤ) (part6Coeffs p))).length ≤ 24 := by decide
  have hlen2 : ∀ i : Fin 6, (fig6Coeffs i).length ≤ 24 := by decide
  have hcoeff : ∀ (i : Fin 6) (k : Fin 24), (listSumInt (part6All.map fun p ↦
      listIntSMul (tree6TargetCount i p : ℤ) (part6Coeffs p))).getD k.1 0 =
      (fig6Coeffs i).getD k.1 0 := by decide
  exact intPolyOfList_eq_of_fin24 (hlen1 i) (hlen2 i) (hcoeff i)

private def maskToSub (mask : Fin 32) : Finset (Fin 5) :=
  Finset.univ.filter fun k : Fin 5 ↦ mask.1.testBit k.1

private lemma maskToSub_injective : Function.Injective maskToSub := by
  let bitSum (m : Fin 32) : ℕ := (if m.1.testBit 0 then 1 else 0) +
    (if m.1.testBit 1 then 2 else 0) + (if m.1.testBit 2 then 4 else 0) +
    (if m.1.testBit 3 then 8 else 0) + (if m.1.testBit 4 then 16 else 0)
  have hbitSum : ∀ m : Fin 32, bitSum m = m.1 := by decide
  intro m₁ m₂ h
  have hbit : ∀ k : Fin 5, m₁.1.testBit k.1 = m₂.1.testBit k.1 := fun k ↦ by
    simpa [maskToSub] using Finset.ext_iff.mp h k
  have h0 : m₁.1.testBit 0 = m₂.1.testBit 0 := hbit 0
  have h1 : m₁.1.testBit 1 = m₂.1.testBit 1 := hbit 1
  have h2 : m₁.1.testBit 2 = m₂.1.testBit 2 := hbit 2
  have h3 : m₁.1.testBit 3 = m₂.1.testBit 3 := hbit 3
  have h4 : m₁.1.testBit 4 = m₂.1.testBit 4 := hbit 4
  apply Fin.ext; rw [← hbitSum m₁, ← hbitSum m₂]; dsimp only [bitSum]
  rw [h0, h1, h2, h3, h4]

private lemma maskToSub_surjective : Function.Surjective maskToSub :=
  ((Fintype.bijective_iff_injective_and_card maskToSub).mpr ⟨maskToSub_injective, by simp⟩).2

private def edgeEmb (i : Fin 6) : Fin 5 ↪ Sym2 (Fin 6) where
  toFun k := s((tree6Edges i k).1, (tree6Edges i k).2); inj' := tree6Edges_inj i

private lemma edgeFinset_tree6 (i : Fin 6) [DecidableRel (tree6 i).Adj] :
    (tree6 i).edgeFinset = Finset.univ.map (edgeEmb i) := by
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, tree6_adj_iff i u v,
    adjEdgeVec_eq_true_iff (tree6Edges i) (tree6Edges_noloop i) u v, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, edgeEmb, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private def maskToEdgeSub (i : Fin 6) (mask : Fin 32) : Finset (Sym2 (Fin 6)) :=
  (maskToSub mask).map (edgeEmb i)

private lemma sum_powerset_eq_sum_fin32 (i : Fin 6) [DecidableRel (tree6 i).Adj]
    (f : Finset (Sym2 (Fin 6)) → RatFunc ℚ) :
    ∑ S ∈ (tree6 i).edgeFinset.powerset, f S = ∑ mask : Fin 32, f (maskToEdgeSub i mask) := by
  symm; refine Finset.sum_bij (fun mask _ ↦ maskToEdgeSub i mask) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro mask _; rw [Finset.mem_powerset, edgeFinset_tree6 i]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · intro m₁ _ m₂ _ h; exact maskToSub_injective (Finset.map_injective (edgeEmb i) h)
  · intro S hS; rw [Finset.mem_powerset, edgeFinset_tree6 i] at hS
    obtain ⟨mask, hm⟩ := maskToSub_surjective (Finset.univ.filter fun k : Fin 5 ↦ edgeEmb i k ∈ S)
    refine ⟨mask, Finset.mem_univ _, ?_⟩; rw [maskToEdgeSub, hm]; ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro he; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp (hS he); exact ⟨k, he, rfl⟩

private lemma edgeSubgraph_mask_adj (i : Fin 6) (mask : Fin 32) (u v : Fin 6) :
    (edgeSubgraph (tree6 i) (maskToEdgeSub i mask)).Adj u v ↔
      adjMask (tree6Edges i) mask u v = true := by
  rw [edgeSubgraph_adj, tree6_adj_iff i u v]
  simp only [maskToEdgeSub, maskToSub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, edgeEmb, Function.Embedding.coeFn_mk]
  simp only [adjMask, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_finRange,
    true_and, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hadj, k, hkbit, hk⟩
    refine ⟨fun h ↦ by subst h; exact adjEdgeVec_irrefl (tree6Edges i) u hadj, k, hkbit, ?_⟩
    rw [Sym2.eq_iff] at hk; exact hk
  · rintro ⟨_, k, hkbit, hk⟩
    have hsym : s((tree6Edges i k).1, (tree6Edges i k).2) = s(u, v) := Sym2.eq_iff.mpr hk
    refine ⟨(adjEdgeVec_eq_true_iff (tree6Edges i) (tree6Edges_noloop i) u v).mpr
      ⟨k, hsym.symm⟩, k, hkbit, hsym⟩

private lemma sum_fin32_fiberwise (part : Fin 32 → Part6) (F : Part6 → RatFunc ℚ) :
    ∑ mask : Fin 32, F (part mask) =
      (part6All.map fun p ↦ ((List.finRange 32).countP fun m ↦ part m == p) • F p).sum := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := part6All.toFinset)
    (g := part) (fun _ _ ↦ List.mem_toFinset.mpr (mem_part6All _)) (fun m ↦ F (part m))]
  rw [List.sum_toFinset _ nodup_part6All]; congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  rw [Finset.sum_congr rfl (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]), Finset.sum_const]
  congr 1; rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter _)]
  congr 1; ext m; simp

private noncomputable def ratFuncOfIntPoly : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

private lemma ratFuncOfIntPoly_X : ratFuncOfIntPoly Polynomial.X = ratFuncQ := by
  simp [ratFuncOfIntPoly, Polynomial.coe_mapRingHom, ratFuncQ_def]

private lemma ratFuncQFactorial_six_mul :
    (1 - ratFuncQ) ^ 6 * ratFuncQFactorial 6 = ∏ k ∈ Finset.Icc 1 6, (1 - ratFuncQ ^ k) := by
  rw [ratFuncQFactorial_def, QAnalogue.qFactorial_eq_prod_Icc]
  have hcard : (1 - ratFuncQ : RatFunc ℚ) ^ 6 = ∏ _k ∈ Finset.Icc 1 6, (1 - ratFuncQ) := by simp
  rw [hcard, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ QAnalogue.one_sub_mul_qInt ratFuncQ k

private lemma term_tree6_mask (i : Fin 6) (mask : Fin 32) :
    (∏ k ∈ Finset.Icc 1 6, (1 - ratFuncQ ^ k)) *
        (∏ C : (edgeSubgraph (tree6 i) (maskToEdgeSub i mask)).ConnectedComponent,
          (1 - ratFuncQ ^ (componentVertexFinset (tree6 i) (maskToEdgeSub i mask) C).card)⁻¹) =
      ratFuncOfIntPoly (part6Weight (part6OfMask (tree6Edges i) mask)) := by
  let p := part6OfMask (tree6Edges i) mask
  let S := maskToEdgeSub i mask
  have hprod_eq :
      (∏ C : (edgeSubgraph (tree6 i) S).ConnectedComponent,
          (1 - ratFuncQ ^ (componentVertexFinset (tree6 i) S C).card)) =
        (p.parts.map fun k ↦ 1 - ratFuncQ ^ k).prod := by
    have hcomp_card : ∀ C : (edgeSubgraph (tree6 i) S).ConnectedComponent,
        (componentVertexFinset (tree6 i) S C).card =
          Nat.card {v : Fin 6 // (edgeSubgraph (tree6 i) S).connectedComponentMk v = C} := by
      intro C
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext v; simp [mem_componentVertexFinset]
    simp_rw [hcomp_card]
    rw [← prod_compSizes (edgeSubgraph_mask_adj i mask) (fun k ↦ (1 - ratFuncQ ^ k : RatFunc ℚ)),
      ← ((sortDesc_perm (compSizes (adjMask (tree6Edges i) mask))).map
        (fun k ↦ (1 - ratFuncQ ^ k : RatFunc ℚ))).prod_eq,
      ← part6OfMask_parts_eq i mask]
  have hden_ne : (p.parts.map fun k ↦ (1 - ratFuncQ ^ k : RatFunc ℚ)).prod ≠ 0 := by
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨k, hk, hk0⟩ := List.mem_map.mp h0
    exact one_sub_ratFuncQ_pow_ne_zero (part6_parts_pos p k hk) hk0
  have hclear := congrArg ratFuncOfIntPoly (part6Weight_mul_parts_prod p)
  rw [map_mul, map_list_prod, map_prod] at hclear
  simp only [List.map_map, Function.comp_def, map_sub, map_one, map_pow, ratFuncOfIntPoly_X]
    at hclear
  rw [Finset.prod_inv_distrib, hprod_eq, mul_comm]
  exact (inv_mul_eq_iff_eq_mul₀ hden_ne).mpr (by rw [mul_comm]; exact hclear.symm)

/-- Exact Figure 1 (`fig:6-verts`) formula for $[6]_q! \, q^{-6} \, c_{T_i}^{\mathbf{1}}(q)$
in $\mathbb{Q}(q)$ for all $i : \mathrm{Fin}\, 6$. -/
theorem qChromaticLeadCoeff_tree6 (i : Fin 6) :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff (tree6 i) (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) ((fig6Poly i).map (Int.castRingHom ℚ)) := by
  have hlead := @qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree (Fin 6) _ (tree6 i)
    (Classical.decRel (tree6 i).Adj) (isTree_tree6 i)
  rw [hlead, Fintype.card_fin]
  have hq1 : (1 - ratFuncQ : RatFunc ℚ) ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hfac :
      ratFuncQFactorial 6 / ratFuncQ ^ 6 * (ratFuncQ - ratFuncQ ^ 2) ^ 6 =
        ∏ k ∈ Finset.Icc 1 6, (1 - ratFuncQ ^ k) := by
    have hqfac : ratFuncQFactorial 6 =
        (∏ k ∈ Finset.Icc 1 6, (1 - ratFuncQ ^ k)) / (1 - ratFuncQ) ^ 6 :=
      eq_div_of_mul_eq (pow_ne_zero 6 hq1) (by rw [mul_comm, ratFuncQFactorial_six_mul])
    rw [hqfac, show ratFuncQ - ratFuncQ ^ 2 = ratFuncQ * (1 - ratFuncQ) by ring, mul_pow]
    field_simp [ratFuncQ_ne_zero, hq1]
  rw [← mul_assoc, hfac, Finset.mul_sum, @sum_powerset_eq_sum_fin32 i (Classical.decRel _)]
  simp_rw [term_tree6_mask i]
  rw [sum_fin32_fiberwise (part6OfMask (tree6Edges i)) (fun p ↦ ratFuncOfIntPoly (part6Weight p))]
  change (part6All.map fun p ↦ part6Count (tree6Edges i) p •
    ratFuncOfIntPoly (part6Weight p)).sum = ratFuncOfIntPoly (fig6Poly i)
  have hmap : ∀ p : Part6, part6Count (tree6Edges i) p • ratFuncOfIntPoly (part6Weight p) =
      ratFuncOfIntPoly ((tree6TargetCount i p : ℤ) • part6Weight p) := fun p ↦ by
    rw [part6Count_eq_tree6TargetCount i p, nsmul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_natCast]
  simp_rw [hmap]
  have hlist :
      (part6All.map fun p ↦ ratFuncOfIntPoly ((tree6TargetCount i p : ℤ) • part6Weight p)) =
        (part6All.map fun p ↦ (tree6TargetCount i p : ℤ) • part6Weight p).map
          ratFuncOfIntPoly := by
    simp only [List.map_map, Function.comp_def]
  rw [hlist, ← map_list_sum, sum_tree6TargetCount_mul_part6Weight i]

/-- Exact Figure 1 formula for $T_1 = P_6$. -/
theorem qChromaticLeadCoeff_tree6_1 :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff tree6_1 (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (fig6Poly_1.map (Int.castRingHom ℚ)) :=
  qChromaticLeadCoeff_tree6 0
/-- Exact Figure 1 formula for $T_2$. -/
theorem qChromaticLeadCoeff_tree6_2 :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff tree6_2 (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (fig6Poly_2.map (Int.castRingHom ℚ)) :=
  qChromaticLeadCoeff_tree6 1
/-- Exact Figure 1 formula for $T_3$. -/
theorem qChromaticLeadCoeff_tree6_3 :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff tree6_3 (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (fig6Poly_3.map (Int.castRingHom ℚ)) :=
  qChromaticLeadCoeff_tree6 2
/-- Exact Figure 1 formula for $T_4$. -/
theorem qChromaticLeadCoeff_tree6_4 :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff tree6_4 (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (fig6Poly_4.map (Int.castRingHom ℚ)) :=
  qChromaticLeadCoeff_tree6 3
/-- Exact Figure 1 formula for $T_5$. -/
theorem qChromaticLeadCoeff_tree6_5 :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff tree6_5 (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (fig6Poly_5.map (Int.castRingHom ℚ)) :=
  qChromaticLeadCoeff_tree6 4
/-- Exact Figure 1 formula for $T_6 = S_6$. -/
theorem qChromaticLeadCoeff_tree6_6 :
    ratFuncQFactorial 6 / ratFuncQ ^ 6 * qChromaticLeadCoeff tree6_6 (fun _ ↦ 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (fig6Poly_6.map (Int.castRingHom ℚ)) :=
  qChromaticLeadCoeff_tree6 5

private def fig6CoeffPairTarget : Fin 6 → ℤ × ℤ
  | 0 => (32, 2) | 1 => (36, 1) | 2 => (40, 4)
  | 3 => (36, 2) | 4 => (42, 3) | 5 => (49, 9)

private lemma fig6Poly_coeffPair (i : Fin 6) :
    ((fig6Poly i).coeff 1, (fig6Poly i).coeff 12) = fig6CoeffPairTarget i := by
  rw [fig6Poly_eq_intPolyOfList i, intPolyOfList_coeff, intPolyOfList_coeff]
  have hdec : ∀ i : Fin 6,
      ((fig6Coeffs i).getD 1 0, (fig6Coeffs i).getD 12 0) = fig6CoeffPairTarget i := by decide
  exact hdec i

/-- All six leading coefficients $c_{T_i}^{\mathbf{1}}(q)$ ($i : \mathrm{Fin}\, 6$) are pairwise
distinct in $\mathbb{Q}(q)$. -/
theorem qChromaticLeadCoeff_tree6_ne {i j : Fin 6} (hij : i ≠ j) :
    qChromaticLeadCoeff (tree6 i) (fun _ ↦ 1) ≠ qChromaticLeadCoeff (tree6 j) (fun _ ↦ 1) := by
  intro h
  have hmul := congrArg (ratFuncQFactorial 6 / ratFuncQ ^ 6 * ·) h
  rw [qChromaticLeadCoeff_tree6 i, qChromaticLeadCoeff_tree6 j] at hmul
  have hpoly : fig6Poly i = fig6Poly j := Polynomial.map_injective (Int.castRingHom ℚ)
    Int.cast_injective (RatFunc.algebraMap_injective ℚ hmul)
  have hpair : fig6CoeffPairTarget i = fig6CoeffPairTarget j := by
    rw [← fig6Poly_coeffPair i, ← fig6Poly_coeffPair j, hpoly]
  have hne : ∀ a b : Fin 6, a ≠ b → fig6CoeffPairTarget a ≠ fig6CoeffPairTarget b := by decide
  exact hne i j hij hpair

end Figure1Polynomials

end Papers.arxiv_2403_19573
