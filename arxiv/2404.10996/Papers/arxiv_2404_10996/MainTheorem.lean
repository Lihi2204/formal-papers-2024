module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.Trees
public import Papers.arxiv_2404_10996.AuxTrees
public import Papers.arxiv_2404_10996.ChromaticPeeling
public import Papers.arxiv_2404_10996.Necessity

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Main Classification Theorem for $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$

This module proves the main theorem of Yoshimi Egawa and
Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree three
and large girth* (`arXiv:2404.10996`), together with joint intended-domain non-vacuity witnesses, on
`SimpleGraph` carriers under standard Lean axioms:

- **Main Theorem (`thm_diam7_noncat`, `thm_diam7_noncat_ind`)**: for every finite non-caterpillar
  tree `T` with `7 ≤ T.diam`, the family $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ is finite up to
  isomorphism if and only if `T` is a subgraph (equivalently, induced subgraph) of `treeT81`
  ($T_8^{(1)}$), `treeT82` ($T_8^{(2)}$), or `treeT9` ($T_9$).
- **Joint intended-domain non-vacuity and sharpness**: establishes that the hypotheses of
  `thm_diam7_noncat` are jointly satisfied both positively (`treeT81`, `treeT82`, `treeT9` each give
  finite families containing at least `3` non-isomorphic members) and negatively (`treeTn 10`,
  `treeS8_0001`, `treeT8Star0`, `treeS82` satisfy all hypotheses and have infinite families), and
  confirms chromatic peeling and $3$-colorability of $\{C_3, C_4, P_8\}$-free graphs.

## Main declarations

- `thm_diam7_noncat`, `thm_diam7_noncat_ind`.
- `nonvacuous_positive_witnesses`, `nonvacuous_negative_witnesses`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`):
  - Section 1 (`\label{thm-diam7-noncat}`, lines 517–521): main characterization equivalence.
  - Section 1.1: non-vacuity and sharpness examples.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Main Classification Equivalence (`thm_diam7_noncat`) -/

section MainTheorem

/-- Main theorem of Egawa and Furuya (`arXiv:2404.10996`): for any finite non-caterpillar tree
`T` of diameter at least `7`, $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ contains only finitely many
graphs up to isomorphism if and only if `T` is a subgraph of `treeT81`, `treeT82`, or `treeT9`. -/
theorem thm_diam7_noncat {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hdiam : 7 ≤ T.diam) (hncat : ¬ T.IsCaterpillar) :
    IsG3TildeFinite T ↔ T ⊑ treeT81 ∨ T ⊑ treeT82 ∨ T ⊑ treeT9 :=
  ⟨thm_nec_1 hT hdiam hncat, isG3TildeFinite_of_isContained_main_trees hT⟩

/-- Induced-subgraph containment form of `thm_diam7_noncat`. -/
theorem thm_diam7_noncat_ind {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hdiam : 7 ≤ T.diam) (hncat : ¬ T.IsCaterpillar) :
    IsG3TildeFinite T ↔ T ⊴ treeT81 ∨ T ⊴ treeT82 ∨ T ⊴ treeT9 :=
  ⟨thm_nec_1_ind hT hdiam hncat, isG3TildeFinite_of_isIndContained_main_trees⟩

end MainTheorem

/-! ### 2. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- Positive non-vacuity witness for `thm_diam7_noncat`: `treeT81`, `treeT82`, and `treeT9` each
satisfy all standing hypotheses (`IsTree`, `7 ≤ diam`, `¬ IsCaterpillar`), produce finite families
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ with at least three pairwise non-isomorphic members
(Petersen, contracted Heawood, and Heawood), and admit uniform component-order bounds under
chromatic peeling. -/
theorem nonvacuous_positive_witnesses :
    (treeT81.IsTree ∧ 7 ≤ treeT81.diam ∧ ¬ treeT81.IsCaterpillar ∧
        IsG3TildeFinite treeT81 ∧ 3 ≤ (g3TildeClasses treeT81).ncard) ∧
      (treeT82.IsTree ∧ 7 ≤ treeT82.diam ∧ ¬ treeT82.IsCaterpillar ∧
        IsG3TildeFinite treeT82 ∧ 3 ≤ (g3TildeClasses treeT82).ncard) ∧
      (treeT9.IsTree ∧ 7 ≤ treeT9.diam ∧ ¬ treeT9.IsCaterpillar ∧
        IsG3TildeFinite treeT9 ∧ 3 ≤ (g3TildeClasses treeT9).ncard) :=
  ⟨⟨isTree_treeT81, by rw [diam_treeT81], not_isCaterpillar_treeT81,
      (thm_diam7_noncat isTree_treeT81 (by rw [diam_treeT81]) not_isCaterpillar_treeT81).mpr
        (Or.inl IsContained.rfl), three_le_ncard_g3TildeClasses_treeT81⟩,
   ⟨isTree_treeT82, by rw [diam_treeT82], not_isCaterpillar_treeT82,
      (thm_diam7_noncat isTree_treeT82 (by rw [diam_treeT82]) not_isCaterpillar_treeT82).mpr
        (Or.inr (Or.inl IsContained.rfl)), three_le_ncard_g3TildeClasses_treeT82⟩,
   ⟨isTree_treeT9, by rw [diam_treeT9]; decide, not_isCaterpillar_treeT9,
      (thm_diam7_noncat isTree_treeT9 (by rw [diam_treeT9]; decide) not_isCaterpillar_treeT9).mpr
        (Or.inr (Or.inr IsContained.rfl)), three_le_ncard_g3TildeClasses_treeT9⟩⟩

private lemma not_isG3TildeFinite_treeTn_ten : ¬ IsG3TildeFinite (treeTn 10) := by
  intro hfin
  have hP10 : pathGraph 10 ⊴ treeTn 10 :=
    ⟨{ toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }⟩
  exact not_isG3TildeFinite_pathGraph_ten (isG3TildeFinite_of_isIndContained hP10 hfin)

private lemma natAbs_coord_le_walk_length_local {α : Type*} {G : SimpleGraph α} (coord : α → ℕ)
    (hstep : ∀ {u v : α}, G.Adj u v → Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1)
    {x y : α} (p : G.Walk x y) :
    Int.natAbs ((coord x : ℤ) - (coord y : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | cons huv _ ih => rw [Walk.length_cons]; have := hstep huv; omega

private lemma seven_le_diam_of_coord {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (coord : V → ℕ)
    (hstep : ∀ {u v : V}, G.Adj u v → Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1)
    {x y : V} (hx : coord x = 0) (hy : coord y = 7) : 7 ≤ G.diam := by
  have _ : Nonempty V := hconn.nonempty
  have hed : (7 : ℕ∞) ≤ G.ediam := by
    refine le_trans ?_ (edist_le_ediam (u := x) (v := y))
    rw [edist_eq_sInf]
    refine le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr ?_
    have hp' := natAbs_coord_le_walk_length_local coord hstep p
    rw [hx, hy] at hp'
    exact hp'
  have hne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have htoNat := ENat.toNat_le_toNat hed hne
  simpa [diam] using htoNat

private lemma not_isCaterpillar_of_three_nonleaves {V : Type*} {T : SimpleGraph V}
    (u a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hua : T.Adj u a) (hub : T.Adj u b) (huc : T.Adj u c)
    (hna : (T.neighborSet a).Nontrivial) (hnb : (T.neighborSet b).Nontrivial)
    (hnc : (T.neighborSet c).Nontrivial) : ¬ T.IsCaterpillar := by
  intro hcat
  rcases hcat.isCaterpillarForest.2 u a b c hua hub huc hna hnb hnc with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

private lemma diam_treeS8_0001_ge_seven : 7 ≤ treeS8_0001.diam := by
  let coord : TreeSnVert 8 (fun k ↦ decide (k.1 = 6)) → ℕ
    | .inl (.inl i) => i.1
    | .inl (.inr _) => 2
    | .inr w => w.1.1
  refine seven_le_diam_of_coord (isTree_treeSn (by decide) _).connected coord ?_
    (x := .inl (.inl 0)) (y := .inl (.inl 7)) rfl rfl
  rintro ((i | a) | w) ((j | b) | w') huv
  · simp only [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj] at huv; dsimp [coord]; omega
  · simp only [treeSn_adj_inl_inl, treeTn_adj_inl_inr] at huv; dsimp [coord]; omega
  · simp only [treeSn_adj_inl_inr, Sum.inl.injEq] at huv; rw [huv]; dsimp [coord]; omega
  · simp only [treeSn_adj_inl_inl, treeTn_adj_inr_inl] at huv; dsimp [coord]; omega
  · dsimp [coord]; omega
  · simp only [treeSn_adj_inl_inr] at huv; cases huv
  · simp only [treeSn_adj_inr_inl, Sum.inl.injEq] at huv; rw [huv]; dsimp [coord]; omega
  · simp only [treeSn_adj_inr_inl] at huv; cases huv
  · cases huv

private lemma not_isCaterpillar_treeS8_0001 : ¬ treeS8_0001.IsCaterpillar := by
  refine not_isCaterpillar_of_three_nonleaves
    (.inl (.inl 2)) (.inl (.inl 1)) (.inl (.inl 3)) (.inl (.inr 0))
    (by decide) (by decide) (by decide)
    (by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj])
    (by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj])
    (by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inr]) ?_ ?_ ?_
  · exact ⟨.inl (.inl 0), by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj],
      .inl (.inl 2), by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj], by decide⟩
  · exact ⟨.inl (.inl 2), by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj],
      .inl (.inl 4), by simp [treeSn_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj], by decide⟩
  · exact ⟨.inl (.inl 2), by simp [treeSn_adj_inl_inl, treeTn_adj_inr_inl],
      .inl (.inr 1), by simp [treeSn_adj_inl_inl, treeTn_adj_inr_inr], by decide⟩

private lemma diam_treeT8Star0_ge_seven : 7 ≤ treeT8Star0.diam := by
  let coord : (Fin 8 ⊕ Fin 2) ⊕ Fin 2 → ℕ
    | .inl (.inl i) => i.1
    | .inl (.inr _) => 2
    | .inr _ => 5
  refine seven_le_diam_of_coord isTree_treeT8Star0.connected coord ?_
    (x := .inl (.inl 0)) (y := .inl (.inl 7)) rfl rfl
  rintro ((i | a) | c) ((j | b) | d) huv
  · simp only [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj] at huv
    dsimp [coord]; omega
  · simp only [treeTnStar_adj_inl_inl, treeTn_adj_inl_inr] at huv; dsimp [coord]; omega
  · simp only [treeTnStar_adj_inl_inl_inr] at huv; dsimp [coord]; omega
  · simp only [treeTnStar_adj_inl_inl, treeTn_adj_inr_inl] at huv; dsimp [coord]; omega
  · dsimp [coord]; omega
  · cases huv
  · simp only [treeTnStar_adj_inr_inl_inl] at huv; dsimp [coord]; omega
  · cases huv
  · dsimp [coord]; omega

private lemma not_isCaterpillar_treeT8Star0 : ¬ treeT8Star0.IsCaterpillar := by
  refine not_isCaterpillar_of_three_nonleaves
    (.inl (.inl 2)) (.inl (.inl 1)) (.inl (.inl 3)) (.inl (.inr 0))
    (by decide) (by decide) (by decide)
    (by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj])
    (by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj])
    (by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inr]) ?_ ?_ ?_
  · exact ⟨.inl (.inl 0), by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj],
      .inl (.inl 2), by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj], by decide⟩
  · exact ⟨.inl (.inl 2), by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj],
      .inl (.inl 4), by simp [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj], by decide⟩
  · exact ⟨.inl (.inl 2), by simp [treeTnStar_adj_inl_inl, treeTn_adj_inr_inl],
      .inl (.inr 1), by simp [treeTnStar_adj_inl_inl, treeTn_adj_inr_inr], by decide⟩

private lemma diam_treeS82_ge_seven : 7 ≤ treeS82.diam := by
  let coord : Fin 8 ⊕ Fin 2 → ℕ
    | .inl i => i.1
    | .inr 0 => 3
    | .inr 1 => 4
  refine seven_le_diam_of_coord isTree_treeS82.connected coord ?_
    (x := .inl 0) (y := .inl 7) rfl rfl
  rintro (i | a) (j | b) huv
  · simp only [treeS82_adj_inl_inl, pathGraph_adj] at huv; dsimp [coord]; omega
  · rcases treeS82_adj_inl_inr.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases treeS82_adj_inr_inl.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · cases huv

private lemma isCaterpillar_treeS82 : treeS82.IsCaterpillar := by
  refine (isCaterpillar_iff_exists_isPath_induce_compl_eq_bot isTree_treeS82).mpr ?_
  let p₆ : (pathGraph 8).Walk 6 7 := Walk.cons (by decide : (pathGraph 8).Adj 6 7) .nil
  let p₅ : (pathGraph 8).Walk 5 7 := Walk.cons (by decide : (pathGraph 8).Adj 5 6) p₆
  let p₄ : (pathGraph 8).Walk 4 7 := Walk.cons (by decide : (pathGraph 8).Adj 4 5) p₅
  let p₃ : (pathGraph 8).Walk 3 7 := Walk.cons (by decide : (pathGraph 8).Adj 3 4) p₄
  let p₂ : (pathGraph 8).Walk 2 7 := Walk.cons (by decide : (pathGraph 8).Adj 2 3) p₃
  let p₁ : (pathGraph 8).Walk 1 7 := Walk.cons (by decide : (pathGraph 8).Adj 1 2) p₂
  let p : (pathGraph 8).Walk 0 7 := Walk.cons (by decide : (pathGraph 8).Adj 0 1) p₁
  have hnodup : p.support.Nodup := by
    change ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup; decide
  have hp : p.IsPath := Walk.IsPath.mk' hnodup
  refine ⟨.inl 0, .inl 7, p.map ⟨Sum.inl, fun h ↦ h⟩, hp.map Sum.inl_injective, ?_⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩
  rcases x with i | a <;> rcases y with j | b
  · exfalso; apply hx; change Sum.inl i ∈ List.map Sum.inl [0, 1, 2, 3, 4, 5, 6, 7]
    fin_cases i <;> decide
  · exfalso; apply hx; change Sum.inl i ∈ List.map Sum.inl [0, 1, 2, 3, 4, 5, 6, 7]
    fin_cases i <;> decide
  · exfalso; apply hy; change Sum.inl j ∈ List.map Sum.inl [0, 1, 2, 3, 4, 5, 6, 7]
    fin_cases j <;> decide
  · simp

/-- Negative non-vacuity and sharpness witnesses for `thm_diam7_noncat`:
- `treeTn 10`, `treeS8_0001`, and `treeT8Star0` satisfy all standing hypotheses of
  `thm_diam7_noncat` (`IsTree`, `7 ≤ diam`, `¬ IsCaterpillar`) and yield infinite families
  $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ (equivalently failing `T ⊑ treeT81 ∨ T ⊑ treeT82 ∨
  T ⊑ treeT9`);
- `treeS82` has `IsTree` and `7 ≤ treeS82.diam` and satisfies `¬ IsG3TildeFinite treeS82`, showing
  strictness of the `¬ IsCaterpillar` and finite-exclusion boundary. -/
theorem nonvacuous_negative_witnesses :
    ((treeTn 10).IsTree ∧ 7 ≤ (treeTn 10).diam ∧ ¬ (treeTn 10).IsCaterpillar ∧
        ¬ IsG3TildeFinite (treeTn 10)) ∧
      (treeS8_0001.IsTree ∧ 7 ≤ treeS8_0001.diam ∧ ¬ treeS8_0001.IsCaterpillar ∧
        ¬ IsG3TildeFinite treeS8_0001) ∧
      (treeT8Star0.IsTree ∧ 7 ≤ treeT8Star0.diam ∧ ¬ treeT8Star0.IsCaterpillar ∧
        ¬ IsG3TildeFinite treeT8Star0) ∧
      (treeS82.IsTree ∧ 7 ≤ treeS82.diam ∧ treeS82.IsCaterpillar ∧ ¬ IsG3TildeFinite treeS82) :=
  ⟨⟨isTree_treeTn (by decide), by rw [diam_treeTn (by decide)]; decide,
      not_isCaterpillar_treeTn (by decide), not_isG3TildeFinite_treeTn_ten⟩,
   ⟨isTree_treeSn (by decide) _, diam_treeS8_0001_ge_seven, not_isCaterpillar_treeS8_0001,
      not_isG3TildeFinite_treeS8_0001⟩,
   ⟨isTree_treeT8Star0, diam_treeT8Star0_ge_seven, not_isCaterpillar_treeT8Star0,
      not_isG3TildeFinite_treeT8Star0⟩,
   ⟨isTree_treeS82, diam_treeS82_ge_seven, isCaterpillar_treeS82, not_isG3TildeFinite_treeS82⟩⟩

end NonVacuityAndSharpness

end Papers.arxiv_2404_10996
