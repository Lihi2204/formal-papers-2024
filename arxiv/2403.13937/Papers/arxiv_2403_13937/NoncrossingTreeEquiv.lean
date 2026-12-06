module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "k-non-crossing trees and edge statistics modulo k", arXiv:2403.13937v1
(2024-03-20), https://arxiv.org/abs/2403.13937v1. Original paper copyright (c) 2024 Helmut
Prodinger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2403_13937.NoncrossingSubtree
public import Papers.arxiv_2403_13937.DyckTreeBijection

import Mathlib.Algebra.BigOperators.Fin

/-!
# Bijection Between Non-Crossing Trees, 2-Non-Crossing Trees, and 2-Dyck Paths

Constructs the in-order butterfly layout inverse `ofKNoncrossingTree`, proves mutual invertibility
with `toKNoncrossingTree` (`noncrossingTreeEquivKNoncrossingTree`), establishes left/right
edge-count preservation, `noncrossingTreeEquivDyck` onto non-negative `2`-Dyck paths, and the
10-vertex witness under standard Lean axioms.

## Main declarations

- **Tree equivalence**: `ofKNoncrossingTree`, `toKNoncrossingTree_ofKNoncrossingTree`,
  `ofKNoncrossingTree_toKNoncrossingTree`, `noncrossingTreeEquivKNoncrossingTree`.
- **Edge counts, `2`-Dyck bijection, and witness**:
  `noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_zero`,
  `noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_one`,
  `card_noncrossingTree_eq_card_kNoncrossingTree`, `card_noncrossingTree_edgeProfile`,
  `noncrossingTreeEquivDyck`, `downCountMod_zero_noncrossingTreeEquivDyck`,
  `downCountMod_one_noncrossingTreeEquivDyck`, `fig1Tree`, `fig1ButterflyTree`, `fig1Tree_equiv`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Sections 1–2, Figures 1–4.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2403_13937

/-! ### 1. In-Order Butterfly Layout and Inverse Map -/

private abbrev nodeLeftSize (c : Fin 2 → List (KButterfly 2)) : ℕ :=
  ((c 0).map KButterfly.numNodes).sum
private abbrev nodeRightSize (c : Fin 2 → List (KButterfly 2)) : ℕ :=
  ((c 1).map KButterfly.numNodes).sum

private lemma numNodes_node_two (c : Fin 2 → List (KButterfly 2)) :
    (KButterfly.node c).numNodes =
      1 + ((c 0).map KButterfly.numNodes).sum + ((c 1).map KButterfly.numNodes).sum := by
  rw [KButterfly.numNodes_node, Fin.sum_univ_two]; omega

private def leftOffset : KButterfly 2 → ℕ | .node c => nodeLeftSize c
private lemma leftOffset_lt_numNodes (b : KButterfly 2) : leftOffset b < b.numNodes := by
  cases b with | node c => rw [leftOffset, nodeLeftSize, numNodes_node_two]; omega

private lemma butterfly_and_list_rec
    {P : KButterfly 2 → ℕ → ℕ → Prop} {Q : List (KButterfly 2) → ℕ → ℕ → Prop}
    (hnode : ∀ c, (∀ a lo par, Q (c a) lo par) → ∀ lo par, P (.node c) lo par)
    (hnil : ∀ lo par, Q [] lo par)
    (hcons : ∀ b bs, (∀ lo par, P b lo par) → (∀ lo par, Q bs lo par) →
      ∀ lo par, Q (b :: bs) lo par) :
    (∀ b lo par, P b lo par) ∧ (∀ bs lo par, Q bs lo par) := by
  have hb : ∀ b lo par, P b lo par := fun b ↦ by
    induction b using KButterfly.rec (motive_2 := fun bs ↦ ∀ lo par, Q bs lo par) with
    | node c ih => exact hnode c ih
    | nil => exact hnil _ _
    | cons b bs ihb ihbs => exact hcons b bs ihb ihbs _ _
  exact ⟨hb, fun bs ↦ by induction bs with
    | nil => exact hnil
    | cons b bs ih => exact hcons b bs (hb b) ih⟩

mutual
  private def butterflyParents (lo par : ℕ) : KButterfly 2 → List ℕ
    | .node c =>
      let v := lo + nodeLeftSize c
      butterflyListParents lo v (c 0) ++ [par] ++ butterflyListParents (v + 1) v (c 1)
  private def butterflyListParents (lo par : ℕ) : List (KButterfly 2) → List ℕ
    | [] => []
    | b :: bs => butterflyParents lo par b ++ butterflyListParents (lo + b.numNodes) par bs
end

private lemma butterflyParents_node (lo par : ℕ) (c : Fin 2 → List (KButterfly 2)) :
    butterflyParents lo par (.node c) =
      butterflyListParents lo (lo + nodeLeftSize c) (c 0) ++ [par] ++
        butterflyListParents (lo + nodeLeftSize c + 1) (lo + nodeLeftSize c) (c 1) := by
  rw [butterflyParents]
private lemma butterflyListParents_cons (lo par : ℕ) (b : KButterfly 2)
    (bs : List (KButterfly 2)) :
    butterflyListParents lo par (b :: bs) =
      butterflyParents lo par b ++ butterflyListParents (lo + b.numNodes) par bs := by
  rw [butterflyListParents]

private lemma length_butterflyParents_and_list :
    (∀ b lo par, (butterflyParents lo par b).length = b.numNodes) ∧
      (∀ bs lo par, (butterflyListParents lo par bs).length = (bs.map KButterfly.numNodes).sum) :=
  butterfly_and_list_rec
    (fun c ih lo par ↦ by
      rw [butterflyParents_node, numNodes_node_two]
      simp only [List.length_append, List.length_singleton, ih 0, ih 1]; omega)
    (fun _ _ ↦ rfl)
    (fun b bs ihb ihbs lo par ↦ by
      rw [butterflyListParents_cons, List.length_append, ihb, ihbs, List.map_cons, List.sum_cons])

@[simp] private lemma length_butterflyParents (lo par : ℕ) (b : KButterfly 2) :
    (butterflyParents lo par b).length = b.numNodes := length_butterflyParents_and_list.1 b lo par
@[simp] private lemma length_butterflyListParents (lo par : ℕ) (bs : List (KButterfly 2)) :
    (butterflyListParents lo par bs).length = (bs.map KButterfly.numNodes).sum :=
  length_butterflyParents_and_list.2 bs lo par

private def treeParents (t : KNoncrossingTree 2) : List ℕ :=
  0 :: butterflyListParents 1 0 t.rootChildren
private def parentIdx (t : KNoncrossingTree 2) (x : ℕ) : ℕ := (treeParents t).getD x 0
private lemma parentIdx_zero (t : KNoncrossingTree 2) : parentIdx t 0 = 0 := rfl
private lemma parentIdx_succ (t : KNoncrossingTree 2) (j : ℕ)
    (hj : j < (t.rootChildren.map KButterfly.numNodes).sum) :
    parentIdx t (1 + j) = (butterflyListParents 1 0 t.rootChildren)[j]'(by simp [hj]) := by
  simp [parentIdx, List.getD, treeParents, Nat.add_comm 1 j, hj]

private lemma getElem_butterflyParents_left (lo par : ℕ) (c : Fin 2 → List (KButterfly 2))
    (j : ℕ) (hj : j < nodeLeftSize c) :
    (butterflyParents lo par (.node c))[j]'(by
      rw [length_butterflyParents, numNodes_node_two]; dsimp [nodeLeftSize] at hj; omega) =
      (butterflyListParents lo (lo + nodeLeftSize c) (c 0))[j]'(by simp [hj]) := by
  simp only [butterflyParents_node, List.append_assoc]
  exact List.getElem_append_left (by simp [hj])
private lemma getElem_butterflyParents_mid (lo par : ℕ) (c : Fin 2 → List (KButterfly 2)) :
    (butterflyParents lo par (.node c))[nodeLeftSize c]'(by
      rw [length_butterflyParents, numNodes_node_two]; dsimp [nodeLeftSize]; omega) = par := by
  simp only [butterflyParents_node, List.append_assoc]
  rw [List.getElem_append_right (by simp [nodeLeftSize])]; simp [nodeLeftSize]
private lemma getElem_butterflyParents_right (lo par : ℕ) (c : Fin 2 → List (KButterfly 2))
    (j : ℕ) (hj : j < nodeRightSize c) :
    (butterflyParents lo par (.node c))[nodeLeftSize c + 1 + j]'(by
      rw [length_butterflyParents, numNodes_node_two]; dsimp [nodeLeftSize, nodeRightSize] at hj ⊢
      omega) = (butterflyListParents (lo + nodeLeftSize c + 1) (lo + nodeLeftSize c) (c 1))[j]'(by
        simp [hj]) := by
  have hlen := length_butterflyListParents lo (lo + nodeLeftSize c) (c 0)
  dsimp [nodeLeftSize] at hlen ⊢; simp only [butterflyParents_node, List.append_assoc, nodeLeftSize]
  rw [List.getElem_append_right (by omega)]
  simp only [show ((c 0).map KButterfly.numNodes).sum + 1 + j -
    (butterflyListParents lo (lo + ((c 0).map KButterfly.numNodes).sum) (c 0)).length = j + 1
    by omega, List.cons_append, List.nil_append, List.getElem_cons_succ]
private lemma getElem_butterflyListParents_left (lo par : ℕ) (b : KButterfly 2)
    (bs : List (KButterfly 2)) (j : ℕ) (hj : j < b.numNodes) :
    (butterflyListParents lo par (b :: bs))[j]'(by simp; omega) =
      (butterflyParents lo par b)[j]'(by simp [hj]) := by
  simp only [butterflyListParents_cons]; exact List.getElem_append_left (by simp [hj])
private lemma getElem_butterflyListParents_right (lo par : ℕ) (b : KButterfly 2)
    (bs : List (KButterfly 2)) (j : ℕ) (hj : j < (bs.map KButterfly.numNodes).sum) :
    (butterflyListParents lo par (b :: bs))[b.numNodes + j]'(by simp [hj]) =
      (butterflyListParents (lo + b.numNodes) par bs)[j]'(by simp [hj]) := by
  simp only [butterflyListParents_cons]; rw [List.getElem_append_right (by simp)]; congr 1; simp

private def MatchesSubtreeF (f : ℕ → ℕ) (lo par : ℕ) (b : KButterfly 2) : Prop :=
  ∀ j (hj : j < b.numNodes),
    f (lo + j) = (butterflyParents lo par b)[j]'(by rw [length_butterflyParents]; exact hj)
private def MatchesForestF (f : ℕ → ℕ) (lo par : ℕ) (bs : List (KButterfly 2)) : Prop :=
  ∀ j (hj : j < (bs.map KButterfly.numNodes).sum),
    f (lo + j) = (butterflyListParents lo par bs)[j]'(by simp [hj])

private lemma matchesForestF_cons {f : ℕ → ℕ} {lo par : ℕ} {b : KButterfly 2}
    {bs : List (KButterfly 2)} (h : MatchesForestF f lo par (b :: bs)) :
    MatchesSubtreeF f lo par b ∧ MatchesForestF f (lo + b.numNodes) par bs :=
  ⟨fun j hj ↦ by rw [h j (by simp; omega), getElem_butterflyListParents_left lo par b bs j hj],
   fun j hj ↦ by
     rw [show (lo + b.numNodes) + j = lo + (b.numNodes + j) by omega,
       h (b.numNodes + j) (by simp [hj]), getElem_butterflyListParents_right lo par b bs j hj]⟩
private lemma matchesSubtreeF_node {f : ℕ → ℕ} {lo par : ℕ} {c : Fin 2 → List (KButterfly 2)}
    (h : MatchesSubtreeF f lo par (.node c)) :
    MatchesForestF f lo (lo + nodeLeftSize c) (c 0) ∧
      MatchesForestF f (lo + nodeLeftSize c + 1) (lo + nodeLeftSize c) (c 1) := by
  have := numNodes_node_two c
  exact ⟨fun j hj ↦ by rw [h j (by omega), getElem_butterflyParents_left lo par c j hj],
    fun j hj ↦ by
      rw [show (lo + nodeLeftSize c + 1) + j = lo + (nodeLeftSize c + 1 + j) by omega,
        h (nodeLeftSize c + 1 + j) (by dsimp [nodeLeftSize]; omega),
        getElem_butterflyParents_right lo par c j hj]⟩

private def ButterflyBoundReach (b : KButterfly 2) (lo par : ℕ) : Prop :=
  (∀ j (hj : j < b.numNodes),
    let p := (butterflyParents lo par b)[j]'(by rw [length_butterflyParents]; exact hj)
    (j = leftOffset b ∧ p = par) ∨ (lo ≤ p ∧ p < lo + b.numNodes ∧ p ≠ lo + j)) ∧
  (∀ f, MatchesSubtreeF f lo par b → ∀ j < b.numNodes, ∃ k, f^[k] (lo + j) = lo + leftOffset b)
private def ListBoundReach (bs : List (KButterfly 2)) (lo par : ℕ) : Prop :=
  (∀ j (hj : j < (bs.map KButterfly.numNodes).sum),
    let p := (butterflyListParents lo par bs)[j]'(by simp [hj])
    p = par ∨ (lo ≤ p ∧ p < lo + (bs.map KButterfly.numNodes).sum ∧ p ≠ lo + j)) ∧
  (∀ f, MatchesForestF f lo par bs →
    ∀ j < (bs.map KButterfly.numNodes).sum, ∃ k, f^[k] (lo + j) = par)

private lemma butterflyParents_bound_and_reach :
    (∀ b lo par, ButterflyBoundReach b lo par) ∧ (∀ bs lo par, ListBoundReach bs lo par) :=
  butterfly_and_list_rec
    (fun c ih lo par ↦ by
      have hnum := numNodes_node_two c
      have hL0 : nodeLeftSize c = ((c 0).map KButterfly.numNodes).sum := rfl
      have hR1 : nodeRightSize c = ((c 1).map KButterfly.numNodes).sum := rfl
      refine ⟨fun j hj ↦ ?_, fun f hf j hj ↦ ?_⟩
      · dsimp only
        by_cases hjL : j < nodeLeftSize c
        · rw [getElem_butterflyParents_left lo par c j hjL]
          rcases (ih 0 lo (lo + nodeLeftSize c)).1 j hjL with h | ⟨_, _, h3⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, h3⟩
        · by_cases hjv : j = nodeLeftSize c
          · subst hjv; rw [getElem_butterflyParents_mid]; exact Or.inl ⟨rfl, rfl⟩
          · revert hj; rw [show j = nodeLeftSize c + 1 + (j - nodeLeftSize c - 1) by omega]
            intro _; rw [getElem_butterflyParents_right lo par c _ (by omega)]
            rcases (ih 1 (lo + nodeLeftSize c + 1) (lo + nodeLeftSize c)).1
              (j - nodeLeftSize c - 1) (by omega) with h | ⟨_, _, _⟩ <;>
              exact Or.inr ⟨by omega, by omega, by omega⟩
      · obtain ⟨hfL, hfR⟩ := matchesSubtreeF_node hf
        by_cases hjL : j < nodeLeftSize c
        · exact (ih 0 lo (lo + nodeLeftSize c)).2 f hfL j hjL
        · by_cases hjv : j = nodeLeftSize c
          · subst hjv; exact ⟨0, rfl⟩
          · obtain ⟨k, hk⟩ := (ih 1 (lo + nodeLeftSize c + 1) (lo + nodeLeftSize c)).2 f hfR
              (j - nodeLeftSize c - 1) (by omega)
            exact ⟨k, by rwa [show (lo + nodeLeftSize c + 1) + (j - nodeLeftSize c - 1) = lo + j
              by omega] at hk⟩)
    (fun _ _ ↦ ⟨fun _ hj ↦ by simp at hj, fun _ _ _ hj ↦ by simp at hj⟩)
    (fun b bs ihb ihbs lo par ↦ by
      refine ⟨fun j hj ↦ ?_, fun f hf j hj ↦ ?_⟩
      · dsimp only
        by_cases hjb : j < b.numNodes
        · rw [getElem_butterflyListParents_left lo par b bs j hjb]
          rcases (ihb lo par).1 j hjb with ⟨_, hp⟩ | ⟨h1, _, h3⟩
          · exact Or.inl hp
          · refine Or.inr ⟨h1, ?_, h3⟩; simp only [List.map_cons, List.sum_cons]; omega
        · revert hj; rw [show j = b.numNodes + (j - b.numNodes) by omega]
          intro hj; simp only [List.map_cons, List.sum_cons] at hj ⊢
          rw [getElem_butterflyListParents_right lo par b bs _ (by omega)]
          rcases (ihbs (lo + b.numNodes) par).1 (j - b.numNodes) (by omega) with hp | ⟨_, _, _⟩
          · exact Or.inl hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
      · obtain ⟨hfb, hfbs⟩ := matchesForestF_cons hf
        by_cases hjb : j < b.numNodes
        · obtain ⟨k, hk⟩ := (ihb lo par).2 f hfb j hjb
          have hstep : f (lo + leftOffset b) = par := by
            rw [hfb _ (leftOffset_lt_numNodes b)]
            cases b with | node c => exact getElem_butterflyParents_mid lo par c
          exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hstep]⟩
        · simp only [List.map_cons, List.sum_cons] at hj
          obtain ⟨k, hk⟩ := (ihbs (lo + b.numNodes) par).2 f hfbs (j - b.numNodes) (by omega)
          exact ⟨k, by rwa [show (lo + b.numNodes) + (j - b.numNodes) = lo + j by omega] at hk⟩)

private lemma parentIdx_lt (t : KNoncrossingTree 2) {x : ℕ} (hx : x < t.numNodes) :
    parentIdx t x < t.numNodes := by
  rcases Nat.eq_zero_or_pos x with rfl | _
  · exact t.numNodes_pos
  · have hnum : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
    rw [show x = 1 + (x - 1) by omega, parentIdx_succ t (x - 1) (by omega)]
    rcases (butterflyParents_bound_and_reach.2 t.rootChildren 1 0).1 (x - 1) (by omega) with
      hp | ⟨_, _, _⟩ <;> omega

private def parentMapOf (t : KNoncrossingTree 2) (i : Fin t.numNodes) : Fin t.numNodes :=
  ⟨parentIdx t i.1, parentIdx_lt t i.isLt⟩
private lemma parentMapOf_zero (t : KNoncrossingTree 2) :
    parentMapOf t ⟨0, t.numNodes_pos⟩ = ⟨0, t.numNodes_pos⟩ := rfl

private lemma parentMapOf_reaches_zero (t : KNoncrossingTree 2) (i : Fin t.numNodes) :
    ∃ k, (parentMapOf t)^[k] i = ⟨0, t.numNodes_pos⟩ := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | _
  · exact ⟨0, Fin.ext hi0⟩
  · have hnum : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
    obtain ⟨k, hk⟩ := (butterflyParents_bound_and_reach.2 t.rootChildren 1 0).2
      (parentIdx t) (parentIdx_succ t) (i.1 - 1) (by omega)
    have hiter : ∀ m (x : Fin t.numNodes), ((parentMapOf t)^[m] x).1 = (parentIdx t)^[m] x.1 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro _; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        dsimp only [parentMapOf]; rw [ihm]
    exact ⟨k, Fin.ext (by rw [hiter]; dsimp only; rwa [show 1 + (i.1 - 1) = i.1 by omega] at hk)⟩

/-! ### 2. Closed Intervals and Non-Crossing Verification -/

private def IsClosedSubtree (t : KNoncrossingTree 2) (lo hi par : ℕ) : Prop :=
  (∀ y < t.numNodes, ¬ (lo ≤ y ∧ y < hi) → ¬ (lo ≤ parentIdx t y ∧ parentIdx t y < hi)) ∧
  ∃ v : ℕ, lo ≤ v ∧ v < hi ∧ ∀ x, lo ≤ x → x < hi →
    ¬ (lo ≤ parentIdx t x ∧ parentIdx t x < hi) → x = v ∧ parentIdx t x = par
private def IsClosedForest (t : KNoncrossingTree 2) (lo hi par : ℕ) : Prop :=
  (∀ y < t.numNodes, ¬ (lo ≤ y ∧ y < hi) → ¬ (lo ≤ parentIdx t y ∧ parentIdx t y < hi)) ∧
  ∀ x, lo ≤ x → x < hi → ¬ (lo ≤ parentIdx t x ∧ parentIdx t x < hi) → parentIdx t x = par

private structure ValidSubtree (t : KNoncrossingTree 2) (lo par : ℕ) (b : KButterfly 2) : Prop where
  lo_pos : 1 ≤ lo
  hi_le : lo + b.numNodes ≤ t.numNodes
  par_out : par < lo ∨ lo + b.numNodes ≤ par
  closed : IsClosedSubtree t lo (lo + b.numNodes) par
  matches_eq : MatchesSubtreeF (parentIdx t) lo par b
private structure ValidForest (t : KNoncrossingTree 2) (lo par : ℕ)
    (bs : List (KButterfly 2)) : Prop where
  lo_pos : 1 ≤ lo
  hi_le : lo + (bs.map KButterfly.numNodes).sum ≤ t.numNodes
  par_out : par < lo ∨ lo + (bs.map KButterfly.numNodes).sum ≤ par
  closed : IsClosedForest t lo (lo + (bs.map KButterfly.numNodes).sum) par
  matches_eq : MatchesForestF (parentIdx t) lo par bs

private lemma validForest_root (t : KNoncrossingTree 2) : ValidForest t 1 0 t.rootChildren := by
  have hnum : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
  refine ⟨le_rfl, by omega, Or.inl zero_lt_one, ⟨fun y hy hnot ↦ ?_, fun x _ hx2 _ ↦ ?_⟩,
    parentIdx_succ t⟩
  · rw [show y = 0 by omega, parentIdx_zero]; omega
  · have := parentIdx_lt t (by omega : x < t.numNodes); omega

private lemma ValidForest.cons {t : KNoncrossingTree 2} {lo par : ℕ}
    {b : KButterfly 2} {bs : List (KButterfly 2)} (hf : ValidForest t lo par (b :: bs)) :
    ValidSubtree t lo par b ∧ ValidForest t (lo + b.numNodes) par bs := by
  obtain ⟨hlo, hhi, hpar, hcf, hmap⟩ := hf; obtain ⟨hmapb, hmapbs⟩ := matchesForestF_cons hmap
  simp only [List.map_cons, List.sum_cons] at hhi hpar hcf hmap
  let hi := lo + (b.numNodes + (bs.map KButterfly.numNodes).sum)
  have hb_in : ∀ x, lo ≤ x → x < lo + b.numNodes → (x = lo + leftOffset b ∧ parentIdx t x = par) ∨
      (lo ≤ parentIdx t x ∧ parentIdx t x < lo + b.numNodes) := fun x hx1 hx2 ↦ by
    rw [show x = lo + (x - lo) by omega, hmapb (x - lo) (by omega)]
    rcases (butterflyParents_bound_and_reach.1 b lo par).1 (x - lo) (by omega) with
      ⟨_, hp⟩ | ⟨hp1, hp2, _⟩
    · exact Or.inl ⟨by omega, hp⟩
    · exact Or.inr ⟨hp1, hp2⟩
  have hbs_in : ∀ x, lo + b.numNodes ≤ x → x < hi → parentIdx t x = par ∨
      (lo + b.numNodes ≤ parentIdx t x ∧ parentIdx t x < hi) := fun x hx1 hx2 ↦ by
    rw [show x = (lo + b.numNodes) + (x - (lo + b.numNodes)) by omega,
      hmapbs (x - (lo + b.numNodes)) (by omega)]
    rcases (butterflyParents_bound_and_reach.2 bs (lo + b.numNodes) par).1
      (x - (lo + b.numNodes)) (by omega) with hp | ⟨hp1, _, _⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp1, by omega⟩
  refine ⟨⟨hlo, by omega, by omega, ⟨fun y hy hnot ↦ ?_, ⟨lo + leftOffset b, by omega,
      by have := leftOffset_lt_numNodes b; omega, fun x hx1 hx2 hnot ↦
        (hb_in x hx1 hx2).resolve_right hnot⟩⟩, hmapb⟩,
    ⟨by omega, by omega, by omega, ?_, hmapbs⟩⟩
  · by_cases hyall : lo ≤ y ∧ y < hi
    · rcases hbs_in y (by omega) hyall.2 with hp | ⟨_, _⟩ <;> omega
    · have := hcf.1 y hy hyall; omega
  · rw [show (lo + b.numNodes) + (bs.map KButterfly.numNodes).sum = hi by omega]
    refine ⟨fun y hy hnot ↦ ?_, fun x hx1 hx2 hnot ↦ (hbs_in x hx1 hx2).resolve_right hnot⟩
    by_cases hyall : lo ≤ y ∧ y < hi
    · rcases hb_in y hyall.1 (by omega) with ⟨_, hp⟩ | ⟨_, _⟩ <;> omega
    · have := hcf.1 y hy hyall; omega

private lemma ValidSubtree.node {t : KNoncrossingTree 2} {lo par : ℕ}
    {c : Fin 2 → List (KButterfly 2)} (hs : ValidSubtree t lo par (.node c)) :
    ValidForest t lo (lo + nodeLeftSize c) (c 0) ∧
      ValidForest t (lo + nodeLeftSize c + 1) (lo + nodeLeftSize c) (c 1) := by
  obtain ⟨hlo, hhi, hpar, hcs, hmap⟩ := hs; obtain ⟨hmapL, hmapR⟩ := matchesSubtreeF_node hmap
  have hnum := numNodes_node_two c
  have hL0 : nodeLeftSize c = ((c 0).map KButterfly.numNodes).sum := rfl
  have hR1 : nodeRightSize c = ((c 1).map KButterfly.numNodes).sum := rfl
  let v := lo + nodeLeftSize c; let hi := lo + (KButterfly.node c).numNodes
  have hv_par : parentIdx t v = par := by
    rw [hmap (nodeLeftSize c) (by omega), getElem_butterflyParents_mid]
  have hL_in : ∀ x, lo ≤ x → x < v → parentIdx t x = v ∨
      (lo ≤ parentIdx t x ∧ parentIdx t x < v) := fun x hx1 hx2 ↦ by
    rw [show x = lo + (x - lo) by omega, hmapL (x - lo) (by omega)]
    rcases (butterflyParents_bound_and_reach.2 (c 0) lo (lo + nodeLeftSize c)).1
      (x - lo) (by omega) with hp | ⟨hp1, _, _⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp1, by omega⟩
  have hR_in : ∀ x, v + 1 ≤ x → x < hi → parentIdx t x = v ∨
      (v + 1 ≤ parentIdx t x ∧ parentIdx t x < hi) := fun x hx1 hx2 ↦ by
    rw [show x = (lo + nodeLeftSize c + 1) + (x - v - 1) by omega, hmapR (x - v - 1) (by omega)]
    rcases (butterflyParents_bound_and_reach.2 (c 1) (lo + nodeLeftSize c + 1)
      (lo + nodeLeftSize c)).1 (x - v - 1) (by omega) with hp | ⟨hp1, _, _⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp1, by omega⟩
  refine ⟨⟨hlo, by omega, Or.inr (by omega), ⟨fun y hy hnot ↦ ?_,
      fun x hx1 hx2 hnot ↦ (hL_in x hx1 (by omega)).resolve_right (by omega)⟩, hmapL⟩,
    ⟨by omega, by omega, Or.inl (by omega), ?_, hmapR⟩⟩
  · by_cases hyall : lo ≤ y ∧ y < hi
    · by_cases hyv : y = v
      · rw [hyv, hv_par]; omega
      · rcases hR_in y (by omega) hyall.2 with hp | ⟨_, _⟩ <;> omega
    · have := hcs.1 y hy hyall; omega
  · rw [show (v + 1) + ((c 1).map KButterfly.numNodes).sum = hi by omega]
    refine ⟨fun y hy hnot ↦ ?_, fun x hx1 hx2 hnot ↦ (hR_in x hx1 hx2).resolve_right hnot⟩
    by_cases hyall : lo ≤ y ∧ y < hi
    · by_cases hyv : y = v
      · rw [hyv, hv_par]; omega
      · rcases hL_in y hyall.1 (by omega) with hp | ⟨_, _⟩ <;> omega
    · have := hcs.1 y hy hyall; omega

private lemma closedSubtree_edge_boundary {t : KNoncrossingTree 2} {lo hi par : ℕ}
    (hs : IsClosedSubtree t lo hi par) {u w : Fin t.numNodes}
    (hadj : (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj u w)
    (hu : lo ≤ u.1 ∧ u.1 < hi) (hw : ¬ (lo ≤ w.1 ∧ w.1 < hi)) :
    ¬ (lo ≤ parentIdx t u.1 ∧ parentIdx t u.1 < hi) ∧ w.1 = par := by
  rw [SimpleGraph.graphOfParentMap_adj] at hadj; rcases hadj with ⟨_, hpu | hpw⟩
  · obtain ⟨_, _, _, hexit⟩ := hs.2; have hpu' : parentIdx t u.1 = w.1 := congrArg Fin.val hpu
    exact ⟨hpu' ▸ hw, hpu'.symm.trans (hexit u.1 hu.1 hu.2 (hpu' ▸ hw)).2⟩
  · have hpw' : parentIdx t w.1 = u.1 := congrArg Fin.val hpw
    exact absurd (hpw'.symm ▸ hu) (hs.1 w.1 w.isLt hw)

private lemma closedForest_edge_boundary {t : KNoncrossingTree 2} {lo hi par : ℕ}
    (hf : IsClosedForest t lo hi par) {u w : Fin t.numNodes}
    (hadj : (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj u w)
    (hu : lo ≤ u.1 ∧ u.1 < hi) (hw : ¬ (lo ≤ w.1 ∧ w.1 < hi)) : w.1 = par := by
  rw [SimpleGraph.graphOfParentMap_adj] at hadj; rcases hadj with ⟨_, hpu | hpw⟩
  · have hpu' : parentIdx t u.1 = w.1 := congrArg Fin.val hpu
    exact hpu'.symm.trans (hf.2 u.1 hu.1 hu.2 (hpu' ▸ hw))
  · have hpw' : parentIdx t w.1 = u.1 := congrArg Fin.val hpw
    exact absurd (hpw'.symm ▸ hu) (hf.1 w.1 w.isLt hw)

private lemma closedSubtree_unique_exit {t : KNoncrossingTree 2} {lo hi par u w : ℕ}
    (hs : IsClosedSubtree t lo hi par)
    (hu1 : lo ≤ u) (hu2 : u < hi) (hu_out : ¬ (lo ≤ parentIdx t u ∧ parentIdx t u < hi))
    (hw1 : lo ≤ w) (hw2 : w < hi) (hw_out : ¬ (lo ≤ parentIdx t w ∧ parentIdx t w < hi)) :
    u = w := by
  obtain ⟨_, _, _, hexit⟩ := hs.2
  exact (hexit u hu1 hu2 hu_out).1.trans (hexit w hw1 hw2 hw_out).1.symm

private lemma no_arch_from_subtree {t : KNoncrossingTree 2} {lo par : ℕ} {b : KButterfly 2}
    (hs : ValidSubtree t lo par b) {a c d e : Fin t.numNodes}
    (hac : a < c) (hcd : c < d) (ha : lo ≤ a.1) (hc : c.1 < lo + b.numNodes)
    (he : ¬ (lo ≤ e.1 ∧ e.1 < lo + b.numNodes))
    (had : (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj a d)
    (hce : (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj c e) : False := by
  have hac' := Fin.lt_def.mp hac; have hcd' := Fin.lt_def.mp hcd
  cases b with | node children =>
  have hnum := numNodes_node_two children
  have hL0 : nodeLeftSize children = ((children 0).map KButterfly.numNodes).sum := rfl
  have hR1 : nodeRightSize children = ((children 1).map KButterfly.numNodes).sum := rfl
  let v := lo + nodeLeftSize children; have hpar := hs.par_out
  have hvp : parentIdx t v = par := by
    rw [hs.matches_eq (nodeLeftSize children) (by omega), getElem_butterflyParents_mid]
  have hc_out := (closedSubtree_edge_boundary hs.closed hce ⟨by omega, hc⟩ he).1
  have hcv : c.1 = v :=
    closedSubtree_unique_exit hs.closed (by omega) hc hc_out (by omega) (by omega) (by omega)
  by_cases hd : lo + (KButterfly.node children).numNodes ≤ d.1
  · have ha_out := (closedSubtree_edge_boundary hs.closed had ⟨ha, by omega⟩ (by omega)).1
    have hav : a.1 = v :=
      closedSubtree_unique_exit hs.closed ha (by omega) ha_out (by omega) (by omega) (by omega)
    omega
  · obtain ⟨_, hfR⟩ := hs.node
    have := closedForest_edge_boundary hfR.closed had.symm ⟨by omega, by omega⟩ (by omega); omega

private lemma noArchForest {t : KNoncrossingTree 2} :
    ∀ (bs : List (KButterfly 2)) (lo par : ℕ), ValidForest t lo par bs →
      ∀ a c d e : Fin t.numNodes, a < c → c < d → d < e →
        lo ≤ a.1 → d.1 < lo + (bs.map KButterfly.numNodes).sum → e.1 = par →
        ¬ ((SimpleGraph.graphOfParentMap (parentMapOf t)).Adj a d ∧
           (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj c e)
  | [], _, _, _, _, _, _, _, _, _, _, _, hd, _, _ => by
      simp only [List.map_nil, List.sum_nil, add_zero] at hd; omega
  | b :: bs, lo, par, hf, a, c, d, e, hac, hcd, hde, ha, hd, hepar, ⟨had, hce⟩ => by
      obtain ⟨hsb, hfbs⟩ := hf.cons; simp only [List.map_cons, List.sum_cons] at hd
      have hac' := Fin.lt_def.mp hac; have hcd' := Fin.lt_def.mp hcd; have hde' := Fin.lt_def.mp hde
      by_cases hcmid : lo + b.numNodes ≤ c.1
      · by_cases hamid : a.1 < lo + b.numNodes
        · have := closedForest_edge_boundary hfbs.closed had.symm ⟨by omega, by omega⟩ (by omega)
          omega
        · exact noArchForest bs (lo + b.numNodes) par hfbs a c d e hac hcd hde
            (by omega) (by omega) hepar ⟨had, hce⟩
      · have hpar := hsb.par_out
        exact no_arch_from_subtree hsb hac hcd ha (by omega) (by omega) had hce

private def NoCrossSubtree (t : KNoncrossingTree 2) (b : KButterfly 2) (lo par : ℕ) : Prop :=
  ValidSubtree t lo par b →
  ∀ a c d e : Fin t.numNodes, a < c → c < d → d < e → lo ≤ c.1 → e.1 < lo + b.numNodes →
    ¬ ((SimpleGraph.graphOfParentMap (parentMapOf t)).Adj a d ∧
       (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj c e)
private def NoCrossForest (t : KNoncrossingTree 2) (bs : List (KButterfly 2))
    (lo par : ℕ) : Prop :=
  ValidForest t lo par bs →
  ∀ a c d e : Fin t.numNodes, a < c → c < d → d < e →
    lo ≤ c.1 → e.1 < lo + (bs.map KButterfly.numNodes).sum →
    ¬ ((SimpleGraph.graphOfParentMap (parentMapOf t)).Adj a d ∧
       (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj c e)

private lemma graphOfParentMap_no_cross_ind (t : KNoncrossingTree 2) :
    (∀ b lo par, NoCrossSubtree t b lo par) ∧ (∀ bs lo par, NoCrossForest t bs lo par) :=
  butterfly_and_list_rec
    (fun children ih lo par hs a c d e hac hcd hde hclo hehi ⟨had, hce⟩ ↦ by
      have hac' := Fin.lt_def.mp hac; have hcd' := Fin.lt_def.mp hcd; have hde' := Fin.lt_def.mp hde
      have hnum := numNodes_node_two children
      have hL0 : nodeLeftSize children = ((children 0).map KButterfly.numNodes).sum := rfl
      have hR1 : nodeRightSize children = ((children 1).map KButterfly.numNodes).sum := rfl
      let v := lo + nodeLeftSize children
      obtain ⟨hfL, hfR⟩ := hs.node
      by_cases hvc : v < c.1
      · exact ih 1 (v + 1) v hfR a c d e hac hcd hde (by omega) (by omega) ⟨had, hce⟩
      · by_cases hcv : c.1 = v
        · have := closedForest_edge_boundary hfR.closed had.symm ⟨by omega, by omega⟩ (by omega)
          omega
        · by_cases hev : v < e.1
          · have := closedForest_edge_boundary hfL.closed hce ⟨by omega, by omega⟩ (by omega); omega
          · by_cases halo : a.1 < lo
            · have := closedForest_edge_boundary hfL.closed had.symm ⟨by omega, by omega⟩ (by omega)
              omega
            · by_cases hev' : e.1 = v
              · exact noArchForest (children 0) lo v hfL a c d e hac hcd hde
                  (by omega) (by omega) hev' ⟨had, hce⟩
              · exact ih 0 lo v hfL a c d e hac hcd hde hclo (by omega) ⟨had, hce⟩)
    (fun _ _ _ _ _ _ e _ _ _ _ hehi _ ↦ by
      simp only [List.map_nil, List.sum_nil, add_zero] at hehi; omega)
    (fun b bs ihb ihbs lo par hf a c d e hac hcd hde hclo hehi ⟨had, hce⟩ ↦ by
      have hac' := Fin.lt_def.mp hac; have hcd' := Fin.lt_def.mp hcd; have hde' := Fin.lt_def.mp hde
      obtain ⟨hsb, hfbs⟩ := hf.cons; simp only [List.map_cons, List.sum_cons] at hehi
      let mid := lo + b.numNodes
      by_cases hcmid : mid ≤ c.1
      · exact ihbs mid par hfbs a c d e hac hcd hde hcmid (by omega) ⟨had, hce⟩
      · by_cases hemid : e.1 < mid
        · exact ihb lo par hsb a c d e hac hcd hde hclo hemid ⟨had, hce⟩
        · by_cases hdmid : mid ≤ d.1
          · have := (closedSubtree_edge_boundary hsb.closed hce ⟨hclo, by omega⟩ (by omega)).2
            have := closedForest_edge_boundary hfbs.closed had.symm ⟨by omega, by omega⟩ (by omega)
            omega
          · by_cases halo : a.1 < lo
            · have := (closedSubtree_edge_boundary hsb.closed hce ⟨hclo, by omega⟩ (by omega)).2
              have := (closedSubtree_edge_boundary hsb.closed had.symm ⟨by omega, by omega⟩
                (by omega)).2; omega
            · exact no_arch_from_subtree hsb hac hcd (by omega) (by omega) (by omega) had hce)

private lemma graphOfParentMap_noncrossing (t : KNoncrossingTree 2) :
    ∀ ⦃a c d e : Fin t.numNodes⦄, a < c → c < d → d < e →
      ¬ ((SimpleGraph.graphOfParentMap (parentMapOf t)).Adj a d ∧
         (SimpleGraph.graphOfParentMap (parentMapOf t)).Adj c e) := fun a c d e hac hcd hde h ↦ by
  have hnum : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
  exact (graphOfParentMap_no_cross_ind t).2 t.rootChildren 1 0 (validForest_root t)
    a c d e hac hcd hde (by omega) (by have := e.isLt; omega) h

/-- Constructs a rooted non-crossing tree on `Fin t.numNodes` from a `2`-non-crossing tree `t`
via in-order butterfly vertex layout. -/
def ofKNoncrossingTree (t : KNoncrossingTree 2) : NoncrossingTree t.numNodes where
  graph := SimpleGraph.graphOfParentMap (parentMapOf t)
  isTree := SimpleGraph.isTree_graphOfParentMap (parentMapOf_zero t) (parentMapOf_reaches_zero t)
  noncrossing := graphOfParentMap_noncrossing t

private lemma rootParent_graphOfParentMap {n : ℕ} [NeZero n] (p : Fin n → Fin n)
    (hp0 : p 0 = 0) (hpr : ∀ v, ∃ k, p^[k] v = 0) (hT : (SimpleGraph.graphOfParentMap p).IsTree) :
    hT.rootParent 0 = p := by
  let pm : { f : Fin n → Fin n // f 0 = 0 ∧ ∀ v, ∃ k, f^[k] v = 0 } := ⟨p, hp0, hpr⟩
  have hsymm : (SimpleGraph.rootedTreeEquivParentMap (0 : Fin n)).symm pm =
      ⟨SimpleGraph.graphOfParentMap p, hT⟩ :=
    Subtype.ext (SimpleGraph.rootedTreeEquivParentMap_symm_apply 0 pm)
  have h := congrArg Subtype.val
    ((SimpleGraph.rootedTreeEquivParentMap (0 : Fin n)).apply_symm_apply pm)
  rwa [hsymm, SimpleGraph.rootedTreeEquivParentMap_apply] at h

private lemma ofKNoncrossingTree_parent (t : KNoncrossingTree 2) :
    @NoncrossingTree.parent t.numNodes ⟨Nat.ne_of_gt t.numNodes_pos⟩ (ofKNoncrossingTree t) =
      parentMapOf t := by
  let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
  have h0eq : (⟨0, t.numNodes_pos⟩ : Fin t.numNodes) = 0 := Fin.ext (Fin.val_zero _).symm
  funext i; rw [NoncrossingTree.parent_def]
  exact congrFun (rootParent_graphOfParentMap (parentMapOf t)
    (by rw [← h0eq]; exact parentMapOf_zero t)
    (fun v ↦ by rw [← h0eq]; exact parentMapOf_reaches_zero t v) (ofKNoncrossingTree t).isTree) i

/-! ### 3. Mutual Inverses and Tree Equivalence -/

private def RecoverSubtree (t : KNoncrossingTree 2) (b : KButterfly 2) (lo par : ℕ) : Prop :=
  let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
  ∀ (hs : ValidSubtree t lo par b), toButterfly (ofKNoncrossingTree t)
    ⟨lo + leftOffset b, by have := leftOffset_lt_numNodes b; have := hs.hi_le; omega⟩ = b
private def RecoverForest (t : KNoncrossingTree 2) (bs : List (KButterfly 2))
    (lo par : ℕ) : Prop :=
  let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
  ValidForest t lo par bs → ∀ (v : Fin t.numNodes), v.1 = par →
    ∃ cs : List (Fin t.numNodes), cs.Pairwise (· < ·) ∧
      (∀ u, u ∈ cs ↔ u ≠ 0 ∧ (ofKNoncrossingTree t).parent u = v ∧
        lo ≤ u.1 ∧ u.1 < lo + (bs.map KButterfly.numNodes).sum) ∧
      cs.map (toButterfly (ofKNoncrossingTree t)) = bs

private lemma toButterfly_ofKNoncrossingTree_ind (t : KNoncrossingTree 2) :
    (∀ b lo par, RecoverSubtree t b lo par) ∧ (∀ bs lo par, RecoverForest t bs lo par) :=
  butterfly_and_list_rec
    (fun children ih lo par hs ↦ by
      let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
      have hnum := numNodes_node_two children
      have hL0 : nodeLeftSize children = ((children 0).map KButterfly.numNodes).sum := rfl
      have hR1 : nodeRightSize children = ((children 1).map KButterfly.numNodes).sum := rfl
      have hhi := hs.hi_le; let v := lo + nodeLeftSize children
      have hvN : v < t.numNodes := by omega
      obtain ⟨hfL, hfR⟩ := hs.node
      obtain ⟨csL, hpwL, hmemL, hcsL_map⟩ := ih 0 lo v hfL ⟨v, hvN⟩ rfl
      obtain ⟨csR, hpwR, hmemR, hcsR_map⟩ := ih 1 (v + 1) v hfR ⟨v, hvN⟩ rfl
      have h_in : ∀ u : Fin t.numNodes, (ofKNoncrossingTree t).parent u = ⟨v, hvN⟩ →
          lo ≤ u.1 ∧ u.1 < lo + (KButterfly.node children).numNodes := fun u hpu ↦ by
        by_contra hnot
        have hp_eq : parentIdx t u.1 = v := by
          have := congrArg Fin.val hpu; rwa [ofKNoncrossingTree_parent] at this
        exact hs.closed.1 u.1 u.isLt hnot ⟨by omega, by omega⟩
      have hL_eq : leftChildrenList (ofKNoncrossingTree t) ⟨v, hvN⟩ = csL :=
        leftChildrenList_eq_of_pairwise _ _ hpwL fun u ↦ by
          rw [hmemL, Fin.lt_def]; dsimp only
          exact ⟨fun ⟨hu0, hpu, _, _⟩ ↦ ⟨hu0, hpu, by omega⟩,
            fun ⟨hu0, hpu, _⟩ ↦ ⟨hu0, hpu, (h_in u hpu).1, by omega⟩⟩
      have hR_eq : rightChildrenList (ofKNoncrossingTree t) ⟨v, hvN⟩ = csR :=
        rightChildrenList_eq_of_pairwise _ _ hpwR fun u ↦ by
          rw [hmemR, Fin.lt_def]; dsimp only
          exact ⟨fun ⟨hu0, hpu, _, _⟩ ↦ ⟨hu0, hpu, by omega⟩,
            fun ⟨hu0, hpu, _⟩ ↦ ⟨hu0, hpu, by omega, by have := (h_in u hpu).2; omega⟩⟩
      dsimp only [leftOffset]; rw [toButterfly_apply]; congr 1; funext i; fin_cases i
      · exact (congrArg _ hL_eq).trans hcsL_map
      · exact (congrArg _ hR_eq).trans hcsR_map)
    (fun _ _ _ _ _ ↦ by
      let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
      refine ⟨[], .nil, fun _ ↦ ?_, rfl⟩
      simp only [List.not_mem_nil, List.map_nil, List.sum_nil, add_zero, false_iff]; omega)
    (fun b bs ihb ihbs lo par hf v hv ↦ by
      let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
      obtain ⟨hsb, hfbs⟩ := hf.cons
      have hvb_lt : lo + leftOffset b < t.numNodes := by
        have := leftOffset_lt_numNodes b; have := hsb.hi_le; omega
      have hvb_par : parentIdx t (lo + leftOffset b) = par := by
        rw [hsb.matches_eq (leftOffset b) (leftOffset_lt_numNodes b)]
        cases b with | node c => exact getElem_butterflyParents_mid lo par c
      let vb : Fin t.numNodes := ⟨lo + leftOffset b, hvb_lt⟩
      obtain ⟨cs', hpw', hmem', hcs'_map⟩ := ihbs (lo + b.numNodes) par hfbs v hv
      refine ⟨vb :: cs', List.pairwise_cons.mpr ⟨fun u hu ↦ ?_, hpw'⟩, fun u ↦ ?_,
        by rw [List.map_cons, ihb lo par hsb, hcs'_map]⟩
      · have := (hmem' u).mp hu; have := leftOffset_lt_numNodes b
        rw [Fin.lt_def]; dsimp [vb]; omega
      · simp only [List.mem_cons, List.map_cons, List.sum_cons, hmem']
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨hu0, hpu, _, _⟩)
          · refine ⟨Fin.ne_of_val_ne (by rw [Fin.val_zero]; dsimp [vb]; have := hsb.lo_pos; omega),
              Fin.ext (by rw [ofKNoncrossingTree_parent]; exact hvb_par.trans hv.symm),
              by dsimp [vb]; omega, by dsimp [vb]; have := leftOffset_lt_numNodes b; omega⟩
          · exact ⟨hu0, hpu, by omega, by omega⟩
        · rintro ⟨hu0, hpu, h1, h2⟩
          by_cases hum : u.1 < lo + b.numNodes
          · have hp_eq : parentIdx t u.1 = par := by
              have h1' := congrArg Fin.val hpu; rw [ofKNoncrossingTree_parent] at h1'
              exact h1'.trans hv
            have hpar := hsb.par_out
            exact Or.inl (Fin.ext (closedSubtree_unique_exit (w := lo + leftOffset b) hsb.closed
              h1 hum (by omega) (by omega) (by have := leftOffset_lt_numNodes b; omega) (by omega)))
          · exact Or.inr ⟨hu0, hpu, by omega, by omega⟩)

/-- Applying `toKNoncrossingTree` after `ofKNoncrossingTree` recovers the original
`2`-non-crossing tree `t`. -/
theorem toKNoncrossingTree_ofKNoncrossingTree (t : KNoncrossingTree 2) :
    let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
    toKNoncrossingTree (ofKNoncrossingTree t) = t := by
  let _ : NeZero t.numNodes := ⟨Nat.ne_of_gt t.numNodes_pos⟩
  have hnum : t.numNodes = 1 + (t.rootChildren.map KButterfly.numNodes).sum := rfl
  obtain ⟨cs, hpw, hmem, hcs_map⟩ := (toButterfly_ofKNoncrossingTree_ind t).2
    t.rootChildren 1 0 (validForest_root t) 0 (Fin.val_zero _)
  have hroot_eq : rootChildrenList (ofKNoncrossingTree t) = cs :=
    rootChildrenList_eq_of_pairwise _ hpw fun u ↦ by
      rw [hmem]; refine ⟨fun ⟨hu0, hpu, _, _⟩ ↦ ⟨hu0, hpu⟩, fun ⟨hu0, hpu⟩ ↦ ⟨hu0, hpu, ?_, ?_⟩⟩
      · have : u.1 ≠ 0 := fun h0 ↦ hu0 (Fin.ext (h0.trans (Fin.val_zero _).symm)); omega
      · have := u.isLt; omega
  ext1; rw [toKNoncrossingTree_def, hroot_eq, hcs_map]

private noncomputable def startOf {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) : ℕ :=
  ((sortSubtree T v)[0]'(List.length_pos_iff.mpr (sortSubtree_ne_nil T v))).1

private lemma list_parents_of_node {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    (cs : List (Fin n)) (lo par : ℕ) (hcs : ∀ c ∈ cs, c ≠ 0 ∧ (T.parent c).1 = par)
    (hidx : ∀ j (hj : j < (cs.flatMap (sortSubtree T)).length),
      ((cs.flatMap (sortSubtree T))[j]).1 = lo + j)
    (hnode : ∀ c ∈ cs, butterflyParents (startOf T c) (T.parent c).1 (toButterfly T c) =
      (sortSubtree T c).map fun u ↦ (T.parent u).1) :
    butterflyListParents lo par (cs.map (toButterfly T)) =
      (cs.flatMap (sortSubtree T)).map fun u ↦ (T.parent u).1 := by
  induction cs generalizing lo with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc0, hpc⟩ := hcs c List.mem_cons_self
    have hne_c := List.length_pos_iff.mpr (sortSubtree_ne_nil T c)
    have hstart_c : startOf T c = lo := by
      have h0 := hidx 0 (by simp [hne_c])
      simp only [List.flatMap_cons, List.getElem_append_left hne_c, add_zero] at h0; exact h0
    simp only [List.map_cons, butterflyListParents_cons, List.flatMap_cons, List.map_append]
    congr 1
    · rw [← hstart_c, ← hpc]; exact hnode c List.mem_cons_self
    · rw [toButterfly_numNodes_eq T hc0]
      refine ih (lo + (sortSubtree T c).length)
        (fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')) (fun j hj ↦ ?_)
        (fun c' hc' ↦ hnode c' (List.mem_cons_of_mem _ hc'))
      have h1 := hidx ((sortSubtree T c).length + j)
        (by simp only [List.flatMap_cons, List.length_append]; omega)
      simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h1; omega

private lemma butterflyParents_toButterfly {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    ∀ d : ℕ, ∀ v : Fin n, v ≠ 0 → n - T.graph.dist v 0 = d →
      butterflyParents (startOf T v) (T.parent v).1 (toButterfly T v) =
        (sortSubtree T v).map fun u ↦ (T.parent u).1 := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro v hv hd
  let L := (leftChildrenList T v).flatMap (sortSubtree T)
  let R := (rightChildrenList T v).flatMap (sortSubtree T)
  have hsort : sortSubtree T v = L ++ [v] ++ R := sortSubtree_nonroot T hv
  have hidx_v : ∀ j (hj : j < (L ++ [v] ++ R).length),
      ((L ++ [v] ++ R)[j]).1 = startOf T v + j := fun j hj ↦ by
    have h1 := sortSubtree_getElem_val T hv j (hsort ▸ hj)
    rw [← startOf] at h1; simpa only [← hsort] using h1
  have hidx_L : ∀ j (hj : j < L.length), (L[j]).1 = startOf T v + j := fun j hj ↦ by
    simpa only [List.append_assoc, List.getElem_append_left hj] using hidx_v j (by simp; omega)
  have hv_val : v.1 = startOf T v + L.length := by
    simpa only [List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
      List.cons_append, List.getElem_cons_zero] using hidx_v L.length (by simp)
  have hidx_R : ∀ j (hj : j < R.length), (R[j]).1 = (v.1 + 1) + j := fun j hj ↦ by
    have h1 := hidx_v (L.length + 1 + j) (by simp; omega)
    simp only [List.append_assoc,
      List.getElem_append_right (by omega : L.length ≤ L.length + 1 + j),
      show L.length + 1 + j - L.length = j + 1 by omega, List.cons_append, List.getElem_cons_succ,
      List.nil_append] at h1; omega
  have hL_len : nodeLeftSize (fun i : Fin 2 ↦ if i = 0 then
      (leftChildrenList T v).map (toButterfly T)
      else (rightChildrenList T v).map (toButterfly T)) = L.length := by
    simp only [nodeLeftSize, ↓reduceIte, List.map_map, Function.comp_def, L, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun c hc ↦
      toButterfly_numNodes_eq T ((mem_leftChildrenList T v c).mp hc).1)
  rw [toButterfly_apply, butterflyParents_node]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hL_len, ← hv_val, hsort,
    List.map_append, List.map_singleton]
  congr 2
  · exact list_parents_of_node T (leftChildrenList T v) (startOf T v) v.1
      (fun c hc ↦ ⟨((mem_leftChildrenList T v c).mp hc).1,
        congrArg Fin.val ((mem_leftChildrenList T v c).mp hc).2.1⟩) hidx_L
      (fun c hc ↦ ih _ (hd ▸ T.sub_dist_lt_of_parent ((mem_leftChildrenList T v c).mp hc).1
        ((mem_leftChildrenList T v c).mp hc).2.1) c ((mem_leftChildrenList T v c).mp hc).1 rfl)
  · exact list_parents_of_node T (rightChildrenList T v) (v.1 + 1) v.1
      (fun c hc ↦ ⟨((mem_rightChildrenList T v c).mp hc).1,
        congrArg Fin.val ((mem_rightChildrenList T v c).mp hc).2.1⟩) hidx_R
      (fun c hc ↦ ih _ (hd ▸ T.sub_dist_lt_of_parent ((mem_rightChildrenList T v c).mp hc).1
        ((mem_rightChildrenList T v c).mp hc).2.1) c ((mem_rightChildrenList T v c).mp hc).1 rfl)
private lemma treeParents_toKNoncrossingTree {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    treeParents (toKNoncrossingTree T) = (List.finRange n).map fun u ↦ (T.parent u).1 := by
  have hfin := finRange_eq_cons_flatMap T
  have hidx : ∀ j (hj : j < ((rootChildrenList T).flatMap (sortSubtree T)).length),
      (((rootChildrenList T).flatMap (sortSubtree T))[j]).1 = 1 + j := fun j hj ↦ by
    have h1 : (List.finRange n)[j + 1]'(by rw [hfin, List.length_cons]; omega) =
        ((rootChildrenList T).flatMap (sortSubtree T))[j] := by simp [hfin]
    have h2 := congrArg Fin.val h1; rw [List.getElem_finRange] at h2
    simp only [Fin.val_cast] at h2; omega
  rw [treeParents, toKNoncrossingTree_def, list_parents_of_node T (rootChildrenList T) 1 0
      (fun c hc ↦ ⟨((mem_rootChildrenList T c).mp hc).1,
        congrArg Fin.val ((mem_rootChildrenList T c).mp hc).2⟩) hidx
      (fun c hc ↦ butterflyParents_toButterfly T _ c ((mem_rootChildrenList T c).mp hc).1 rfl),
    hfin, List.map_cons, NoncrossingTree.parent_zero, Fin.val_zero]
private lemma adj_cast_tree {m n : ℕ} (T : NoncrossingTree m) (h : m = n) (u v : Fin n) :
    (h ▸ T).graph.Adj u v ↔ T.graph.Adj ⟨u.1, h ▸ u.isLt⟩ ⟨v.1, h ▸ v.isLt⟩ := by subst h; rfl

/-- Applying `ofKNoncrossingTree` after `toKNoncrossingTree` recovers the original
non-crossing tree `T` along `toKNoncrossingTree_numNodes T`. -/
theorem ofKNoncrossingTree_toKNoncrossingTree {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    (toKNoncrossingTree_numNodes T) ▸ ofKNoncrossingTree (toKNoncrossingTree T) = T := by
  have hnum := toKNoncrossingTree_numNodes T
  have hp_eq : ∀ i : Fin n, parentIdx (toKNoncrossingTree T) i.1 = (T.parent i).1 := fun i ↦ by
    simp [parentIdx, List.getD, treeParents_toKNoncrossingTree]
  have htree : SimpleGraph.graphOfParentMap T.parent = T.graph := by
    have h1 := congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap (0 : Fin n)).symm_apply_apply ⟨T.graph, T.isTree⟩)
    rw [SimpleGraph.rootedTreeEquivParentMap_symm_apply] at h1
    have hp : ((SimpleGraph.rootedTreeEquivParentMap (0 : Fin n)) ⟨T.graph, T.isTree⟩).1 =
        T.parent := by
      rw [SimpleGraph.rootedTreeEquivParentMap_apply]; funext x
      exact (NoncrossingTree.parent_def T x).symm
    rwa [hp] at h1
  refine NoncrossingTree.ext (Eq.trans ?_ htree)
  ext u v; rw [adj_cast_tree]
  simp only [ofKNoncrossingTree, SimpleGraph.graphOfParentMap_adj, ne_eq, Fin.ext_iff]
  exact and_congr_right fun _ ↦
    ⟨by rintro (h | h) <;> [exact Or.inl ((hp_eq u).symm.trans h);
        exact Or.inr ((hp_eq v).symm.trans h)],
     by rintro (h | h) <;> [exact Or.inl ((hp_eq u).trans h);
        exact Or.inr ((hp_eq v).trans h)]⟩

/-- Canonical bijection between rooted non-crossing trees on `n` vertices and
`2`-non-crossing trees with `n` nodes. -/
noncomputable def noncrossingTreeEquivKNoncrossingTree (n : ℕ) [NeZero n] :
    NoncrossingTree n ≃ { t : KNoncrossingTree 2 // t.numNodes = n } where
  toFun T := ⟨toKNoncrossingTree T, toKNoncrossingTree_numNodes T⟩
  invFun t := t.2 ▸ ofKNoncrossingTree t.1
  left_inv T := ofKNoncrossingTree_toKNoncrossingTree T
  right_inv t := by
    rcases t with ⟨t, rfl⟩; exact Subtype.ext (toKNoncrossingTree_ofKNoncrossingTree t)

/-- Forward evaluation of `noncrossingTreeEquivKNoncrossingTree`. -/
theorem noncrossingTreeEquivKNoncrossingTree_apply {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    (noncrossingTreeEquivKNoncrossingTree n T).1 = toKNoncrossingTree T := by rfl

/-- Backward evaluation of `noncrossingTreeEquivKNoncrossingTree`. -/
theorem noncrossingTreeEquivKNoncrossingTree_symm_apply {n : ℕ} [NeZero n]
    (t : { t : KNoncrossingTree 2 // t.numNodes = n }) :
    (noncrossingTreeEquivKNoncrossingTree n).symm t = t.2 ▸ ofKNoncrossingTree t.1 := by rfl

/-! ### 4. Edge-Count Preservation, Cardinalities, and Composite 2-Dyck Bijection -/

/-- The number of type-`0` edges in `noncrossingTreeEquivKNoncrossingTree n T` equals
`T.leftEdgeCount`. -/
theorem noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_zero {n : ℕ} [NeZero n]
    (T : NoncrossingTree n) :
    (noncrossingTreeEquivKNoncrossingTree n T).1.edgeCountOfType 0 = T.leftEdgeCount := by
  rw [noncrossingTreeEquivKNoncrossingTree_apply, toKNoncrossingTree_edgeCountOfType_zero]

/-- The number of type-`1` edges in `noncrossingTreeEquivKNoncrossingTree n T` equals
`T.rightEdgeCount`. -/
theorem noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_one {n : ℕ} [NeZero n]
    (T : NoncrossingTree n) :
    (noncrossingTreeEquivKNoncrossingTree n T).1.edgeCountOfType 1 = T.rightEdgeCount := by
  rw [noncrossingTreeEquivKNoncrossingTree_apply, toKNoncrossingTree_edgeCountOfType_one]

/-- Classical `Finite` instance on `k`-non-crossing trees with `n` nodes satisfying a
predicate. -/
instance instFiniteTreeNumNodesAndProp (k n : ℕ) (P : KNoncrossingTree k → Prop) :
    Finite { t : KNoncrossingTree k // t.numNodes = n ∧ P t } :=
  Finite.of_injective (fun t ↦ (⟨t.1, t.2.1⟩ : { t : KNoncrossingTree k // t.numNodes = n }))
    fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : { t : KNoncrossingTree k // t.numNodes = n } → _) h)

/-- Classical `Fintype` instance on `k`-non-crossing trees with `n` nodes satisfying a
predicate. -/
noncomputable instance (priority := low) instFintypeTreeNumNodesAndProp (k n : ℕ)
    (P : KNoncrossingTree k → Prop) :
    Fintype { t : KNoncrossingTree k // t.numNodes = n ∧ P t } := Fintype.ofFinite _

private def subtypeAndEquiv {α : Type*} {p q : α → Prop} :
    { s : { x : α // p x } // q s.1 } ≃ { x : α // p x ∧ q x } :=
  ⟨fun s ↦ ⟨s.1.1, s.1.2, s.2⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Bijective cardinality identity between non-crossing trees with `j` left edges and
`2`-non-crossing trees with `n` nodes and `j` type-`0` edges. -/
theorem card_noncrossingTree_eq_card_kNoncrossingTree (n : ℕ) [NeZero n] (j : ℕ)
    [Fintype { t : KNoncrossingTree 2 // t.numNodes = n ∧ t.edgeCountOfType 0 = j }] :
    Fintype.card { T : NoncrossingTree n // T.leftEdgeCount = j } =
      Fintype.card { t : KNoncrossingTree 2 // t.numNodes = n ∧ t.edgeCountOfType 0 = j } :=
  Fintype.card_congr (((noncrossingTreeEquivKNoncrossingTree n).subtypeEquiv fun T ↦ by
    rw [noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_zero]).trans subtypeAndEquiv)

/-- Bijective cardinality identity between non-crossing trees with `(j, r)` left/right edges and
`2`-non-crossing trees with `n` nodes and edge profile `(j, r)`. -/
theorem card_noncrossingTree_edgeProfile (n : ℕ) [NeZero n] (j r : ℕ)
    [Fintype { t : KNoncrossingTree 2 //
      t.numNodes = n ∧ t.edgeCountOfType = fun i : Fin 2 ↦ if i = 0 then j else r }] :
    Fintype.card { T : NoncrossingTree n // T.leftEdgeCount = j ∧ T.rightEdgeCount = r } =
      Fintype.card { t : KNoncrossingTree 2 //
        t.numNodes = n ∧ t.edgeCountOfType = fun i : Fin 2 ↦ if i = 0 then j else r } :=
  Fintype.card_congr (((noncrossingTreeEquivKNoncrossingTree n).subtypeEquiv fun T ↦ by
    rw [← noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_zero (n := n) T,
      ← noncrossingTreeEquivKNoncrossingTree_edgeCountOfType_one (n := n) T]
    exact ⟨fun ⟨h0, h1⟩ ↦ by funext i; fin_cases i <;> simp [h0, h1],
      fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩⟩).trans subtypeAndEquiv)

/-- End-to-end bijection between rooted non-crossing trees on `N + 1` vertices and non-negative
`2`-Dyck paths with `N` down-steps, obtained by composing `noncrossingTreeEquivKNoncrossingTree`
with `rotatedWalkEquiv 2`. -/
noncomputable def noncrossingTreeEquivDyck (N : ℕ) :
    NoncrossingTree (N + 1) ≃ { p : BoundedKDyckPath 2 0 // p.numDown = N } :=
  (noncrossingTreeEquivKNoncrossingTree (N + 1)).trans
    { toFun := fun t ↦ ⟨rotatedWalkEquiv 2 t.1, by
        have := numDown_rotatedWalkEquiv (k := 2) t.1
        have := t.1.numEdges_add_one; have := t.2; omega⟩
      invFun := fun p ↦ ⟨(rotatedWalkEquiv 2).symm p.1, by
        have hd := numDown_rotatedWalkEquiv (k := 2) ((rotatedWalkEquiv 2).symm p.1)
        rw [(rotatedWalkEquiv 2).apply_symm_apply, p.2] at hd
        have := ((rotatedWalkEquiv 2).symm p.1).numEdges_add_one; omega⟩
      left_inv := fun t ↦ Subtype.ext ((rotatedWalkEquiv 2).symm_apply_apply t.1)
      right_inv := fun p ↦ Subtype.ext ((rotatedWalkEquiv 2).apply_symm_apply p.1) }

/-- Forward evaluation of `noncrossingTreeEquivDyck`. -/
theorem noncrossingTreeEquivDyck_apply (N : ℕ) (T : NoncrossingTree (N + 1)) :
    (noncrossingTreeEquivDyck N T).1 = rotatedWalkEquiv 2 (toKNoncrossingTree T) := by rfl

/-- Under `noncrossingTreeEquivDyck`, the number of down-steps landing at odd height (residue
index `0`) equals `T.leftEdgeCount`. -/
theorem downCountMod_zero_noncrossingTreeEquivDyck (N : ℕ) (T : NoncrossingTree (N + 1)) :
    (noncrossingTreeEquivDyck N T).1.downCountMod 0 = T.leftEdgeCount := by
  rw [noncrossingTreeEquivDyck_apply, downCountMod_rotatedWalkEquiv,
    toKNoncrossingTree_edgeCountOfType_zero]

/-- Under `noncrossingTreeEquivDyck`, the number of down-steps landing at even height (residue
index `1`) equals `T.rightEdgeCount`. -/
theorem downCountMod_one_noncrossingTreeEquivDyck (N : ℕ) (T : NoncrossingTree (N + 1)) :
    (noncrossingTreeEquivDyck N T).1.downCountMod 1 = T.rightEdgeCount := by
  rw [noncrossingTreeEquivDyck_apply, downCountMod_rotatedWalkEquiv,
    toKNoncrossingTree_edgeCountOfType_one]

/-! ### 5. Concrete 10-Vertex Witness -/

/-- Concrete `2`-non-crossing tree with `10` nodes serving as the butterfly witness. -/
def fig1ButterflyTree : KNoncrossingTree 2 :=
  let leaf : KButterfly 2 := .node fun _ ↦ []
  let b2 : KButterfly 2 := .node fun i : Fin 2 ↦ if i = 0 then [leaf] else [leaf]
  let b4 : KButterfly 2 := .node fun i : Fin 2 ↦ if i = 0 then [b2] else [leaf, leaf, leaf]
  let b8 : KButterfly 2 := .node fun i : Fin 2 ↦ if i = 0 then [] else [leaf]
  ⟨[b4, b8]⟩

private def fig1Parent : Fin 10 → Fin 10
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 2 | 4 => 0 | 5 => 4 | 6 => 4 | 7 => 4 | 8 => 0 | 9 => 8

private lemma fig1Parent_eq_parentMapOf : parentMapOf fig1ButterflyTree = fig1Parent := by
  funext x; fin_cases x <;> rfl

private lemma fig1Parent_reaches_zero : ∀ v : Fin 10, ∃ k, fig1Parent^[k] v = 0 := by
  intro v; fin_cases v <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

/-- Concrete 10-vertex rooted non-crossing tree on `Fin 10` with two left edges and seven right
edges. -/
def fig1Tree : NoncrossingTree 10 where
  graph := SimpleGraph.graphOfParentMap fig1Parent
  isTree := SimpleGraph.isTree_graphOfParentMap rfl fig1Parent_reaches_zero
  noncrossing := fig1Parent_eq_parentMapOf ▸ (ofKNoncrossingTree fig1ButterflyTree).noncrossing

private lemma fig1Tree_parent : fig1Tree.parent = fig1Parent := by
  funext v; rw [NoncrossingTree.parent_def]
  exact congrFun (rootParent_graphOfParentMap fig1Parent rfl fig1Parent_reaches_zero
    fig1Tree.isTree) v

private lemma card_filter_fin10 (P Q : Fin 10 → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, P v ↔ Q v) :
    (Finset.univ.filter P).card = ((List.finRange 10).map fun v ↦ if Q v then 1 else 0).sum := by
  rw [Finset.card_filter, ← List.sum_toFinset _ (List.nodup_finRange 10), List.toFinset_finRange]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [h v]

/-- The concrete witness `fig1Tree` has `2` left edges (`{1, 2}` and `{2, 4}`). -/
theorem fig1Tree_leftEdgeCount : fig1Tree.leftEdgeCount = 2 := by
  classical rw [fig1Tree.leftEdgeCount_eq_card_filter,
    card_filter_fin10 _ (fun v ↦ v ≠ 0 ∧ v < fig1Parent v) fun v ↦ by simp [fig1Tree_parent]]
  decide

/-- The concrete witness `fig1Tree` has `7` right edges. -/
theorem fig1Tree_rightEdgeCount : fig1Tree.rightEdgeCount = 7 := by
  classical rw [fig1Tree.rightEdgeCount_eq_card_filter,
    card_filter_fin10 _ (fun v ↦ v ≠ 0 ∧ fig1Parent v < v) fun v ↦ by simp [fig1Tree_parent]]
  decide

/-- `noncrossingTreeEquivKNoncrossingTree 10` maps `fig1Tree` to `fig1ButterflyTree`. -/
theorem fig1Tree_equiv :
    (noncrossingTreeEquivKNoncrossingTree 10 fig1Tree).1 = fig1ButterflyTree := by
  have hnum : fig1ButterflyTree.numNodes = 10 := rfl
  have hsymm : (noncrossingTreeEquivKNoncrossingTree 10).symm ⟨fig1ButterflyTree, hnum⟩ =
      fig1Tree := by
    rw [noncrossingTreeEquivKNoncrossingTree_symm_apply]
    exact NoncrossingTree.ext (congrArg SimpleGraph.graphOfParentMap fig1Parent_eq_parentMapOf)
  exact (congrArg Subtype.val
    (((noncrossingTreeEquivKNoncrossingTree 10).apply_symm_apply
      ⟨fig1ButterflyTree, hnum⟩).symm.trans
      (congrArg (noncrossingTreeEquivKNoncrossingTree 10) hsymm))).symm

end Papers.arxiv_2403_13937
