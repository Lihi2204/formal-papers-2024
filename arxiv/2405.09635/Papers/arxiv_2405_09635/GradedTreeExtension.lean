module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.TreeHasse

/-!
# Graded Tree Extensions and Exact Layer Index of Tree Posets

This module formalizes Lemma 2.4 and Remark 2.5 together with
the exact layer-index identity $e(P) = k - 1$ from Section 1 of `arXiv:2405.09635v2` (*On the
number of $P$-free set systems for tree posets $P$* by József Balogh, Ramon I. Garcia, and
Michael C. Wigal), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.bukh_graded_tree_extension`: Lemma 2.4
  (`\label{lem:kRankedContention}`, `\cite[Lemma 5]{Bukh}`), embedding any finite tree poset $P$
  of height $k$ as an induced subposet of a finite graded tree poset $\hat{P}$ of height $k$.
* `Papers.arxiv_2405_09635.exists_graded_tree_extension`: Lemma 2.4 and Remark 2.5, embedding
  any finite tree poset $P$ of height $k$ as an induced subposet of a finite graded tree poset
  $\hat{P}$ of height $k$ with $|\hat{P}| \le s k$, where $s$ is the number of maximal chains
  of $P$.
* `Papers.arxiv_2405_09635.posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset`: exact layer
  index $e(P) = k - 1$ for every finite tree poset $P$ of height $k$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * Section 1 prose (line 90): `posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset`.
  * `\label{lem:kRankedContention}` and following remark (lines 218–224):
    `bukh_graded_tree_extension`, `exists_graded_tree_extension`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

universe u

private lemma exists_covBy_le_of_lt {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x < y) : ∃ z : P, x ⋖ z ∧ z ≤ y := by
  let hwf : WellFounded ((· < ·) : P → P → Prop) := Finite.to_wellFoundedLT
  let S : Set P := {z : P | x < z ∧ z ≤ y}
  have hne : S.Nonempty := ⟨y, hxy, le_rfl⟩
  refine ⟨hwf.min S hne, covBy_iff_lt_and_eq_or_eq.mpr ⟨(hwf.min_mem S hne).1, fun w hxw hwm ↦ ?_⟩,
    (hwf.min_mem S hne).2⟩
  exact (eq_or_lt_of_le hxw).elim (fun h ↦ Or.inl h.symm) fun hxlt ↦
    (eq_or_lt_of_le hwm).elim Or.inr fun hwlt ↦
      False.elim (hwf.not_lt_min S ⟨hxlt, hwlt.le.trans (hwf.min_mem S hne).2⟩ hwlt)

private lemma exists_ge_covBy_of_lt {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x < y) : ∃ z : P, x ≤ z ∧ z ⋖ y :=
  let ⟨z, hyz, hzx⟩ := exists_covBy_le_of_lt (show OrderDual.toDual y < OrderDual.toDual x
    from hxy)
  ⟨OrderDual.ofDual z, hzx, toDual_covBy_toDual_iff.mp hyz⟩

private lemma exists_lt_of_not_min {P : Type*} [PartialOrder P] {x : P} (h : ¬ IsMin x) :
    ∃ z : P, z < x := by
  by_contra! hall
  exact h fun z hzx ↦ (eq_or_lt_of_le hzx).elim (fun e ↦ e ▸ le_rfl) fun l ↦ (hall z l).elim

private lemma exists_gt_of_not_max {P : Type*} [PartialOrder P] {x : P} (h : ¬ IsMax x) :
    ∃ z : P, x < z := exists_lt_of_not_min (P := Pᵒᵈ) h

/-! ### Lemma 2.4 and Remark 2.5: embedding tree posets into graded tree posets -/

private inductive GradedTreeExt (P : Type u) [PartialOrder P] : Type u
  | base (x : P)
  | edge (x y : P) (hxy : x ⋖ y) (i : Fin (gradedRank y - gradedRank x - 1))
  | up (y : P) (hy : IsMax y) (i : Fin (posetHeight P - 1 - gradedRank y))

private noncomputable def extRank {P : Type u} [PartialOrder P] : GradedTreeExt P → ℕ
  | .base x => gradedRank x
  | .edge x _ _ i => gradedRank x + 1 + i.1
  | .up y _ i => gradedRank y + 1 + i.1

private def projUpper {P : Type u} [PartialOrder P] : GradedTreeExt P → P
  | .base x => x | .edge _ y _ _ => y | .up y _ _ => y

private def projLower {P : Type u} [PartialOrder P] : GradedTreeExt P → P
  | .base x => x | .edge x _ _ _ => x | .up y _ _ => y

private noncomputable def lastBefore {P : Type u} [PartialOrder P] (x y : P) (hxy : x ⋖ y) :
    GradedTreeExt P :=
  if h : gradedRank y - gradedRank x - 1 = 0 then .base x
  else .edge x y hxy ⟨gradedRank y - gradedRank x - 2, by omega⟩

private def ExtStep {P : Type u} [PartialOrder P] : GradedTreeExt P → GradedTreeExt P → Prop
  | u, .base y => ∃ (x : P) (hxy : x ⋖ y), u = lastBefore x y hxy
  | u, .edge x y hxy i =>
    u = if hi : i.1 = 0 then .base x else .edge x y hxy ⟨i.1 - 1, by omega⟩
  | u, .up y hy i =>
    u = if hi : i.1 = 0 then .base y else .up y hy ⟨i.1 - 1, by omega⟩

private lemma extStep_extRank {P : Type u} [PartialOrder P] [Finite P]
    {u v : GradedTreeExt P} (h : ExtStep u v) : extRank v = extRank u + 1 := by
  cases v with
  | base y =>
    obtain ⟨x, hxy, rfl⟩ := h; have := gradedRank_add_one_le_of_lt hxy.lt
    simp only [lastBefore]; split_ifs <;> simp [extRank] <;> omega
  | edge _ _ _ _ => subst h; split_ifs <;> simp [extRank] <;> omega
  | up _ _ _ => subst h; split_ifs <;> simp [extRank] <;> omega

private lemma extStep_projUpper_le {P : Type u} [PartialOrder P]
    {u v : GradedTreeExt P} (h : ExtStep u v) : projUpper u ≤ projUpper v := by
  cases v with
  | base _ =>
    obtain ⟨_, hxy, rfl⟩ := h; simp only [lastBefore]; split_ifs <;> simp [projUpper, hxy.lt.le]
  | edge _ _ hxy _ => subst h; split_ifs <;> simp [projUpper, hxy.lt.le]
  | up _ _ _ => subst h; split_ifs <;> simp [projUpper]

private lemma reflTransGen_extStep_rank {P : Type u} [PartialOrder P] [Finite P]
    {u v : GradedTreeExt P} (h : Relation.ReflTransGen ExtStep u v) :
    extRank u ≤ extRank v ∧ (u ≠ v → extRank u < extRank v) := by
  induction h with
  | refl => exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  | tail _ hbc _ => have := extStep_extRank hbc; exact ⟨by omega, fun _ ↦ by omega⟩

private instance instPartialOrderGradedTreeExt (P : Type u) [PartialOrder P] [Finite P] :
    PartialOrder (GradedTreeExt P) where
  le := Relation.ReflTransGen ExtStep
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ huv hvu := by
    by_contra hne
    have := (reflTransGen_extStep_rank huv).2 hne
    have := (reflTransGen_extStep_rank hvu).2 (Ne.symm hne); omega

private instance instFiniteGradedTreeExt (P : Type u) [PartialOrder P] [Finite P] :
    Finite (GradedTreeExt P) := by
  let f : GradedTreeExt P →
      P ⊕ ((p : P × P) × Fin (gradedRank p.2 - gradedRank p.1 - 1)) ⊕
        ((y : P) × Fin (posetHeight P - 1 - gradedRank y)) := fun
    | .base x => Sum.inl x
    | .edge x y _ i => Sum.inr (Sum.inl ⟨(x, y), i⟩)
    | .up y _ i => Sum.inr (Sum.inr ⟨y, i⟩)
  refine Finite.of_injective f fun u v huv ↦ ?_
  cases u <;> cases v
  · exact congrArg GradedTreeExt.base (Sum.inl.inj huv)
  · cases huv
  · cases huv
  · cases huv
  · obtain ⟨⟨rfl, rfl⟩, hi⟩ := Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj huv))
    exact congrArg _ (eq_of_heq hi)
  · cases huv
  · cases huv
  · cases huv
  · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj huv))
    exact congrArg _ (eq_of_heq hi)

private lemma gradedTreeExt_covBy_iff {P : Type u} [PartialOrder P] [Finite P]
    {u v : GradedTreeExt P} : u ⋖ v ↔ ExtStep u v := by
  refine ⟨fun ⟨hlt, hmid⟩ ↦ ?_, fun hstep ↦ ?_⟩
  · rcases Relation.ReflTransGen.cases_head hlt.le with rfl | ⟨w, huw, hwv⟩
    · exact absurd rfl hlt.ne
    · have huw_lt : u < w := lt_of_le_of_ne (Relation.ReflTransGen.single huw) fun heq ↦ by
        have := extStep_extRank (heq ▸ huw); omega
      have hwv_le : w ≤ v := hwv
      rcases eq_or_lt_of_le hwv_le with rfl | hwv_lt
      · exact huw
      · exact False.elim (hmid huw_lt hwv_lt)
  · have hr := extStep_extRank hstep
    refine ⟨lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun h ↦ by subst h; omega,
      fun w huw hwv ↦ ?_⟩
    have := (reflTransGen_extStep_rank huw.le).2 huw.ne
    have := (reflTransGen_extStep_rank hwv.le).2 hwv.ne; omega

private lemma edge_mono {P : Type u} [PartialOrder P] [Finite P] {x y : P} (hxy : x ⋖ y)
    {a b : ℕ} (hb : b < gradedRank y - gradedRank x - 1) (hab : a ≤ b) :
    (GradedTreeExt.edge x y hxy ⟨a, by omega⟩ : GradedTreeExt P) ≤ .edge x y hxy ⟨b, hb⟩ := by
  induction b with
  | zero => have ha0 : a = 0 := by omega
            subst ha0; exact le_rfl
  | succ m ih =>
    exact (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; exact le_rfl) fun _ ↦
      (ih (by omega) (by omega)).trans
        (Relation.ReflTransGen.single (by simp [ExtStep] : ExtStep (.edge x y hxy ⟨m, _⟩) _))

private lemma up_mono {P : Type u} [PartialOrder P] [Finite P] {y : P} (hy : IsMax y)
    {a b : ℕ} (hb : b < posetHeight P - 1 - gradedRank y) (hab : a ≤ b) :
    (GradedTreeExt.up y hy ⟨a, by omega⟩ : GradedTreeExt P) ≤ .up y hy ⟨b, hb⟩ := by
  induction b with
  | zero => have ha0 : a = 0 := by omega
            subst ha0; exact le_rfl
  | succ m ih =>
    exact (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; exact le_rfl) fun _ ↦
      (ih (by omega) (by omega)).trans
        (Relation.ReflTransGen.single (by simp [ExtStep] : ExtStep (.up y hy ⟨m, _⟩) _))

private lemma base_le_edge {P : Type u} [PartialOrder P] [Finite P] {x y : P} (hxy : x ⋖ y)
    (i : Fin (gradedRank y - gradedRank x - 1)) :
    (GradedTreeExt.base x : GradedTreeExt P) ≤ .edge x y hxy i :=
  (Relation.ReflTransGen.single
    (b := .edge x y hxy ⟨0, by have := i.2; omega⟩) (by simp [ExtStep])).trans
    (edge_mono hxy i.2 (Nat.zero_le i.1))

private lemma edge_le_base {P : Type u} [PartialOrder P] [Finite P] {x y : P} (hxy : x ⋖ y)
    (i : Fin (gradedRank y - gradedRank x - 1)) :
    (GradedTreeExt.edge x y hxy i : GradedTreeExt P) ≤ .base y := by
  have h1 : GradedTreeExt.edge x y hxy i ≤ lastBefore x y hxy := by
    simp only [lastBefore]; split_ifs with h0
    · exact absurd h0 (by have := i.2; omega)
    · exact edge_mono hxy _ (by have := i.2; omega)
  exact h1.trans (Relation.ReflTransGen.single ⟨x, hxy, rfl⟩)

private lemma base_le_up {P : Type u} [PartialOrder P] [Finite P] {y : P} (hy : IsMax y)
    (i : Fin (posetHeight P - 1 - gradedRank y)) :
    (GradedTreeExt.base y : GradedTreeExt P) ≤ .up y hy i :=
  (Relation.ReflTransGen.single
    (b := .up y hy ⟨0, by have := i.2; omega⟩) (by simp [ExtStep])).trans
    (up_mono hy i.2 (Nat.zero_le i.1))

private lemma base_le_of_covBy {P : Type u} [PartialOrder P] [Finite P] {x y : P}
    (hxy : x ⋖ y) : (GradedTreeExt.base x : GradedTreeExt P) ≤ .base y := by
  by_cases h0 : gradedRank y - gradedRank x - 1 = 0
  · exact Relation.ReflTransGen.single ⟨x, hxy, by simp [lastBefore, h0]⟩
  · exact (base_le_edge hxy ⟨0, by omega⟩).trans (edge_le_base hxy ⟨0, by omega⟩)

private def baseOrderEmbedding (P : Type u) [PartialOrder P] [Finite P] :
    P ↪o GradedTreeExt P where
  toFun := GradedTreeExt.base
  inj' _ _ h := GradedTreeExt.base.inj h
  map_rel_iff' := by
    refine ⟨fun hle ↦ ?_, fun hxy ↦ ?_⟩
    · have hproj : ∀ {u v : GradedTreeExt P}, u ≤ v → projUpper u ≤ projUpper v :=
        fun {_ _} h ↦ by
          induction h with
          | refl => exact le_rfl
          | tail _ hbc ih => exact ih.trans (extStep_projUpper_le hbc)
      exact hproj hle
    · obtain ⟨w, hw⟩ := exists_isUpwardHasseWalk_of_le hxy; clear hxy
      induction w with
      | nil => exact le_rfl
      | cons _ _ ih =>
        rw [isUpwardHasseWalk_cons] at hw; exact (base_le_of_covBy hw.1).trans (ih hw.2)

private lemma natCard_hasse_edgeSet {Q : Type*} [PartialOrder Q] :
    Nat.card (SimpleGraph.hasse Q).edgeSet = Nat.card {p : Q × Q // p.1 ⋖ p.2} := by
  refine Nat.card_congr (Equiv.ofBijective (fun p : {p : Q × Q // p.1 ⋖ p.2} ↦
    ⟨s(p.1.1, p.1.2), by simp [SimpleGraph.hasse_adj, p.2]⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    exact (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
      (fun ⟨h, k⟩ ↦ by subst h k; rfl)
      fun ⟨h, k⟩ ↦ by subst h k; exact absurd h₂.lt h₁.lt.asymm
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact (SimpleGraph.hasse_adj.mp (by simpa using he)).elim
        (fun hab ↦ ⟨⟨(a, b), hab⟩, rfl⟩) fun hba ↦ ⟨⟨(b, a), hba⟩, Subtype.ext Sym2.eq_swap⟩

private lemma gradedTreeExt_isTreePoset {P : Type u} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) : IsTreePoset (GradedTreeExt P) := by
  have : Nonempty P := hP.nonempty
  have : Nonempty (GradedTreeExt P) := ⟨.base (Classical.arbitrary P)⟩
  rw [isTreePoset_iff, SimpleGraph.isTree_iff_connected_and_card]
  have hreach_le : ∀ {u v : GradedTreeExt P}, u ≤ v →
      (SimpleGraph.hasse (GradedTreeExt P)).Reachable u v := fun {_ _} huv ↦ by
    induction huv with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      exact ih.trans
        (SimpleGraph.hasse_adj.mpr (Or.inl (gradedTreeExt_covBy_iff.mpr hbc))).reachable
  have hP_reach : ∀ x y : P,
      (SimpleGraph.hasse (GradedTreeExt P)).Reachable (.base x) (.base y) := fun x y ↦ by
    obtain ⟨w⟩ := hP.isTree.connected.preconnected x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      exact (SimpleGraph.hasse_adj.mp hadj).elim
        (fun hc ↦ (hreach_le (base_le_of_covBy hc)).trans ih)
        (fun hc ↦ (hreach_le (base_le_of_covBy hc)).symm.trans ih)
  have hlow : ∀ u : GradedTreeExt P,
      (SimpleGraph.hasse (GradedTreeExt P)).Reachable (.base (projLower u)) u := fun
    | .base _ => SimpleGraph.Reachable.refl _
    | .edge _ _ hxy i => hreach_le (base_le_edge hxy i)
    | .up _ hy i => hreach_le (base_le_up hy i)
  refine ⟨SimpleGraph.Connected.mk fun u v ↦
    (hlow u).symm.trans ((hP_reach _ _).trans (hlow v)), ?_⟩
  let NonBase := {v : GradedTreeExt P // ¬ ∃ y : P, v = .base y}
  have hvert : Nat.card (GradedTreeExt P) = Nat.card P + Nat.card NonBase := by
    classical
    rw [← Nat.card_sum]
    refine Nat.card_congr
      (Equiv.ofBijective (fun s : P ⊕ NonBase ↦ s.elim GradedTreeExt.base Subtype.val)
        ⟨?_, fun u ↦ if hb : ∃ y : P, u = .base y then ⟨Sum.inl hb.choose, hb.choose_spec.symm⟩
          else ⟨Sum.inr ⟨u, hb⟩, rfl⟩⟩).symm
    rintro (x₁ | ⟨v₁, hv₁⟩) (x₂ | ⟨v₂, hv₂⟩) h
    · exact congrArg Sum.inl (GradedTreeExt.base.inj h)
    · exact absurd ⟨x₁, h.symm⟩ hv₂
    · exact absurd ⟨x₂, h⟩ hv₁
    · exact congrArg Sum.inr (Subtype.ext h)
  have hedge : Nat.card {q : GradedTreeExt P × GradedTreeExt P // q.1 ⋖ q.2} =
      Nat.card {p : P × P // p.1 ⋖ p.2} + Nat.card NonBase := by
    rw [← Nat.card_sum]
    let toEdge : {p : P × P // p.1 ⋖ p.2} ⊕ NonBase →
        {q : GradedTreeExt P × GradedTreeExt P // q.1 ⋖ q.2} := fun
      | Sum.inl ⟨⟨x, y⟩, hxy⟩ =>
        ⟨(lastBefore x y hxy, .base y), gradedTreeExt_covBy_iff.mpr ⟨x, hxy, rfl⟩⟩
      | Sum.inr ⟨.base y, hnb⟩ => False.elim (hnb ⟨y, rfl⟩)
      | Sum.inr ⟨.edge x y hxy i, _⟩ =>
        ⟨(if hi : i.1 = 0 then .base x else .edge x y hxy ⟨i.1 - 1, by omega⟩,
          .edge x y hxy i), gradedTreeExt_covBy_iff.mpr rfl⟩
      | Sum.inr ⟨.up y hy i, _⟩ =>
        ⟨(if hi : i.1 = 0 then .base y else .up y hy ⟨i.1 - 1, by omega⟩,
          .up y hy i), gradedTreeExt_covBy_iff.mpr rfl⟩
    refine Nat.card_congr (Equiv.ofBijective toEdge ⟨?_, ?_⟩).symm
    · intro a b hab
      have hfst : (toEdge a).1.1 = (toEdge b).1.1 := congrArg (fun z ↦ z.1.1) hab
      have hsnd : (toEdge a).1.2 = (toEdge b).1.2 := congrArg (fun z ↦ z.1.2) hab
      have hpl : ∀ (x y : P) (hxy : x ⋖ y), projLower (lastBefore x y hxy) = x := fun _ _ _ ↦ by
        simp only [lastBefore]; split_ifs <;> rfl
      rcases a with ⟨⟨x₁, y₁⟩, h₁⟩ | ⟨v₁, hv₁⟩ <;> rcases b with ⟨⟨x₂, y₂⟩, h₂⟩ | ⟨v₂, hv₂⟩
      · simp only [toEdge] at hfst hsnd
        have hy : y₁ = y₂ := GradedTreeExt.base.inj hsnd
        have hx : x₁ = x₂ := by
          rw [← hpl x₁ y₁ h₁, ← hpl x₂ y₂ h₂]; exact congrArg projLower hfst
        subst hx hy; rfl
      · cases v₂ with | base z => exact absurd ⟨z, rfl⟩ hv₂ | _ => cases hsnd
      · cases v₁ with | base z => exact absurd ⟨z, rfl⟩ hv₁ | _ => cases hsnd
      · cases v₁ <;> cases v₂
        · exact absurd ⟨_, rfl⟩ hv₁
        · exact absurd ⟨_, rfl⟩ hv₁
        · exact absurd ⟨_, rfl⟩ hv₁
        · exact absurd ⟨_, rfl⟩ hv₂
        · exact congrArg Sum.inr (Subtype.ext hsnd)
        · cases hsnd
        · exact absurd ⟨_, rfl⟩ hv₂
        · cases hsnd
        · exact congrArg Sum.inr (Subtype.ext hsnd)
    · rintro ⟨⟨u, v⟩, huv⟩
      have hstep := gradedTreeExt_covBy_iff.mp huv
      cases v with
      | base y => obtain ⟨x, hxy, rfl⟩ := hstep; exact ⟨Sum.inl ⟨(x, y), hxy⟩, rfl⟩
      | edge x y hxy i =>
        subst hstep; exact ⟨Sum.inr ⟨.edge x y hxy i, by rintro ⟨z, hz⟩; cases hz⟩, rfl⟩
      | up y hy i =>
        subst hstep; exact ⟨Sum.inr ⟨.up y hy i, by rintro ⟨z, hz⟩; cases hz⟩, rfl⟩
  have hP_tree := (SimpleGraph.isTree_iff_connected_and_card.mp hP.isTree).2
  rw [natCard_hasse_edgeSet] at hP_tree ⊢; omega

/-- Every finite tree poset $P$ of height $k$ embeds as an order-isomorphic induced subposet into
a finite graded tree poset $\hat{P}$ of height $k$ with $|\hat{P}| \le s k$, where $s$ is the
number of maximal chains of $P$. -/
theorem exists_graded_tree_extension {P : Type u} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    ∃ (Phat : Type u) (_ : PartialOrder Phat) (_ : Finite Phat),
      IsTreePoset Phat ∧
      IsGradedPoset Phat ∧
      posetHeight Phat = posetHeight P ∧
      Nonempty (P ↪o Phat) ∧
      Nat.card Phat ≤ Nat.card {C : Set P // IsMaxChain (· ≤ ·) C} * posetHeight P := by
  have : Nonempty P := hP.nonempty; have hk_pos : 1 ≤ posetHeight P := posetHeight_pos P
  have hTree : IsTreePoset (GradedTreeExt P) := gradedTreeExt_isTreePoset hP
  have : Nonempty (GradedTreeExt P) := hTree.nonempty
  have hmin_rank : ∀ u : GradedTreeExt P, IsMin u → extRank u = 0 := fun u hu ↦ by
    cases u with
    | base y =>
      by_cases hy : IsMin y
      · exact (isMin_iff_gradedRank_eq_zero y).mp hy
      · obtain ⟨x, _, hxy⟩ := exists_ge_covBy_of_lt (exists_lt_of_not_min hy).choose_spec
        have hc : lastBefore x y hxy ⋖ .base y := gradedTreeExt_covBy_iff.mpr ⟨x, hxy, rfl⟩
        exact absurd (hu hc.lt.le) hc.lt.not_ge
    | edge x y hxy i =>
      have hc : (if hi : i.1 = 0 then GradedTreeExt.base x
          else .edge x y hxy ⟨i.1 - 1, by omega⟩) ⋖ .edge x y hxy i :=
        gradedTreeExt_covBy_iff.mpr rfl
      exact absurd (hu hc.lt.le) hc.lt.not_ge
    | up y hy i =>
      have hc : (if hi : i.1 = 0 then GradedTreeExt.base y
          else .up y hy ⟨i.1 - 1, by omega⟩) ⋖ .up y hy i := gradedTreeExt_covBy_iff.mpr rfl
      exact absurd (hu hc.lt.le) hc.lt.not_ge
  have hmax_rank : ∀ u : GradedTreeExt P, IsMax u → extRank u = posetHeight P - 1 := fun u hu ↦ by
    cases u with
    | base x =>
      by_cases hx : IsMax x
      · by_cases hr : gradedRank x = posetHeight P - 1
        · exact hr
        · have := gradedRank_lt_posetHeight x
          have hc : (GradedTreeExt.base x) ⋖ .up x hx ⟨0, by omega⟩ :=
            gradedTreeExt_covBy_iff.mpr (by simp [ExtStep])
          exact absurd (hu hc.lt.le) hc.lt.not_ge
      · obtain ⟨y, hxy, _⟩ := exists_covBy_le_of_lt (exists_gt_of_not_max hx).choose_spec
        have hlt : (GradedTreeExt.base x : GradedTreeExt P) < .base y :=
          lt_of_le_of_ne (base_le_of_covBy hxy) fun h ↦ hxy.ne (GradedTreeExt.base.inj h)
        exact absurd (hu hlt.le) hlt.not_ge
    | edge x y hxy i =>
      by_cases hlast : i.1 + 1 < gradedRank y - gradedRank x - 1
      · have hc : GradedTreeExt.edge x y hxy i ⋖ .edge x y hxy ⟨i.1 + 1, hlast⟩ :=
          gradedTreeExt_covBy_iff.mpr (by simp [ExtStep])
        exact absurd (hu hc.lt.le) hc.lt.not_ge
      · have heq : GradedTreeExt.edge x y hxy i = lastBefore x y hxy := by
          have := i.2; simp only [lastBefore]; split_ifs with h0
          · omega
          · exact congrArg _ (Fin.ext (by simp; omega))
        have hc : GradedTreeExt.edge x y hxy i ⋖ .base y :=
          gradedTreeExt_covBy_iff.mpr ⟨x, hxy, heq⟩
        exact absurd (hu hc.lt.le) hc.lt.not_ge
    | up y hy i =>
      by_cases hlast : i.1 + 1 < posetHeight P - 1 - gradedRank y
      · have hc : GradedTreeExt.up y hy i ⋖ .up y hy ⟨i.1 + 1, hlast⟩ :=
          gradedTreeExt_covBy_iff.mpr (by simp [ExtStep])
        exact absurd (hu hc.lt.le) hc.lt.not_ge
      · have := i.2; simp only [extRank]; omega
  have hwalk_len : ∀ {a b : GradedTreeExt P} {w : (SimpleGraph.hasse (GradedTreeExt P)).Walk a b},
      IsUpwardHasseWalk w → extRank b = extRank a + w.length := fun {_ _ w} hw ↦ by
    induction w with
    | nil => simp
    | cons _ _ ih =>
      rw [isUpwardHasseWalk_cons] at hw
      have := extStep_extRank (gradedTreeExt_covBy_iff.mp hw.1)
      have := ih hw.2; simp only [SimpleGraph.Walk.length_cons]; omega
  have hall_max : ∀ M : Set (GradedTreeExt P), IsMaxChain (· ≤ ·) M → M.ncard = posetHeight P :=
      fun M hM ↦ by
    obtain ⟨a, b, w, ha, hb, hw, hsupp⟩ := exists_isUpwardHasseWalk_of_isMaxChain hM
    have hnc := hw.ncard_support; have hlen := hwalk_len hw
    rw [hmin_rank a ha, hmax_rank b hb] at hlen; rw [← hsupp, hnc]; omega
  have hheight : posetHeight (GradedTreeExt P) = posetHeight P :=
    let ⟨_, hM, hMc⟩ := exists_isMaxChain_ncard_eq_posetHeight (GradedTreeExt P)
    hMc.symm.trans (hall_max _ hM)
  have hgrad : IsGradedPoset (GradedTreeExt P) := by
    rw [isGradedPoset_iff_forall_isMaxChain_ncard, hheight]; exact hall_max
  have hcard_bound : Nat.card (GradedTreeExt P) ≤
      Nat.card {C : Set P // IsMaxChain (· ≤ ·) C} * posetHeight P := by
    classical
    let Chains := {C : Set P // IsMaxChain (· ≤ ·) C}
    have : Fintype Chains := Fintype.ofFinite Chains
    have : Fintype (GradedTreeExt P) := Fintype.ofFinite (GradedTreeExt P)
    let chainEnds (c : Chains) := exists_isUpwardHasseWalk_of_isMaxChain c.2
    let topVert (b : P) (hb : IsMax b) : GradedTreeExt P :=
      if h : posetHeight P - 1 - gradedRank b = 0 then .base b
      else .up b hb ⟨posetHeight P - 1 - gradedRank b - 1, by omega⟩
    let liftSet (c : Chains) : Set (GradedTreeExt P) :=
      Set.Icc (.base (chainEnds c).choose)
        (topVert (chainEnds c).choose_spec.choose
          (chainEnds c).choose_spec.choose_spec.choose_spec.2.1)
    have hmem_of_chain : ∀ (c : Chains),
        (∀ z ∈ c.1, (chainEnds c).choose ≤ z ∧ z ≤ (chainEnds c).choose_spec.choose) ∧
        .base (chainEnds c).choose_spec.choose ≤
          topVert (chainEnds c).choose_spec.choose
            (chainEnds c).choose_spec.choose_spec.choose_spec.2.1 := fun c ↦ by
      have hspec := (chainEnds c).choose_spec.choose_spec.choose_spec
      refine ⟨fun z hz ↦ hspec.2.2.1.isChain_support.1 (hspec.2.2.2.symm ▸ hz), ?_⟩
      simp only [topVert]; split_ifs with h0
      · exact le_rfl
      · exact base_le_up hspec.2.1 _
    have hcov_univ : (Set.univ : Set (GradedTreeExt P)) ⊆ ⋃ c : Chains, liftSet c := fun u _ ↦ by
      rw [Set.mem_iUnion]
      cases u with
      | base x =>
        obtain ⟨M, hM, hxM⟩ := (Set.subsingleton_singleton (a := x)).isChain.exists_maxChain
        obtain ⟨hbnds, htop⟩ := hmem_of_chain ⟨M, hM⟩
        obtain ⟨hax, hxb⟩ := hbnds x (hxM (Set.mem_singleton x))
        exact ⟨⟨M, hM⟩, (baseOrderEmbedding P).monotone hax,
          ((baseOrderEmbedding P).monotone hxb).trans htop⟩
      | edge x y hxy i =>
        have hpair : IsChain (· ≤ ·) ({x, y} : Set P) := fun p hp q hq hne ↦ by
          rcases Set.mem_insert_iff.mp hp with rfl | hp' <;>
            rcases Set.mem_insert_iff.mp hq with rfl | hq'
          · exact absurd rfl hne
          · exact Or.inl ((Set.mem_singleton_iff.mp hq') ▸ hxy.lt.le)
          · exact Or.inr ((Set.mem_singleton_iff.mp hp') ▸ hxy.lt.le)
          · exact absurd ((Set.mem_singleton_iff.mp hp').trans
              (Set.mem_singleton_iff.mp hq').symm) hne
        obtain ⟨M, hM, hsub⟩ := hpair.exists_maxChain
        obtain ⟨hbnds, htop⟩ := hmem_of_chain ⟨M, hM⟩
        exact ⟨⟨M, hM⟩, ((baseOrderEmbedding P).monotone
            (hbnds x (hsub (Set.mem_insert x _))).1).trans (base_le_edge hxy i),
          (edge_le_base hxy i).trans (((baseOrderEmbedding P).monotone
            (hbnds y (hsub (Set.mem_insert_of_mem x (Set.mem_singleton y)))).2).trans htop)⟩
      | up y hy i =>
        obtain ⟨M, hM, hyM⟩ := (Set.subsingleton_singleton (a := y)).isChain.exists_maxChain
        obtain ⟨hay, hyb⟩ := (hmem_of_chain ⟨M, hM⟩).1 y (hyM (Set.mem_singleton y))
        refine ⟨⟨M, hM⟩, ((baseOrderEmbedding P).monotone hay).trans (base_le_up hy i), ?_⟩
        obtain rfl := le_antisymm hyb (hy hyb)
        simp only [topVert]; split_ifs with h0
        · exact absurd h0 (by have := i.2; omega)
        · exact up_mono hy _ (by have := i.2; omega)
    let finLift (c : Chains) : Finset (GradedTreeExt P) := (liftSet c).toFinite.toFinset
    have huniv_sub : (Finset.univ : Finset (GradedTreeExt P)) ⊆ Finset.univ.biUnion finLift :=
      fun u _ ↦ let ⟨c, hc⟩ := Set.mem_iUnion.mp (hcov_univ (Set.mem_univ u))
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, (Set.Finite.mem_toFinset _).mpr hc⟩
    have h3 : ∑ c : Chains, #(finLift c) ≤ ∑ _ : Chains, posetHeight P :=
      Finset.sum_le_sum fun c _ ↦ by
        have hnc : (liftSet c).ncard ≤ posetHeight (GradedTreeExt P) :=
          ncard_le_posetHeight_of_isChain (isChain_Icc_of_isTreePoset hTree _ _)
        rwa [Set.ncard_eq_toFinset_card (liftSet c) (Set.toFinite _), hheight] at hnc
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (Finset.card_le_card huniv_sub).trans (Finset.card_biUnion_le.trans h3)
  exact ⟨GradedTreeExt P, inferInstance, inferInstance, hTree, hgrad, hheight,
    ⟨baseOrderEmbedding P⟩, hcard_bound⟩

/-- Bukh's graded tree extension lemma: every finite tree poset $P$ of height $k$ embeds as an
order-isomorphic induced subposet into a finite graded tree poset $\hat{P}$ of height $k$. -/
theorem bukh_graded_tree_extension {P : Type u} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    ∃ (Phat : Type u) (_ : PartialOrder Phat) (_ : Finite Phat),
      IsTreePoset Phat ∧ IsGradedPoset Phat ∧
      posetHeight Phat = posetHeight P ∧ Nonempty (P ↪o Phat) :=
  let ⟨Phat, hPO, hFin, hT, hG, hH, hE, _⟩ := exists_graded_tree_extension hP
  ⟨Phat, hPO, hFin, hT, hG, hH, hE⟩

/-! ### Exact layer index $e(P) = k - 1$ for tree posets -/

/-- For every finite tree poset $P$ of height $k$, the extremal layer parameter $e(P)$ is equal
to $k - 1$. -/
theorem posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset {P : Type*} [PartialOrder P]
    [Finite P] (hP : IsTreePoset P) :
    posetLayerIndex P = posetHeight P - 1 := by
  classical
  have : Nonempty P := hP.nonempty
  refine le_antisymm ?_ (posetHeight_sub_one_le_posetLayerIndex P)
  by_contra! hgt
  have hk_le : posetHeight P ≤ posetLayerIndex P := by omega
  obtain ⟨Q, _, _, hQtree, hQgrad, hQheight, ⟨embPQ⟩, _⟩ := exists_graded_tree_extension hP
  have : Nonempty Q := hQtree.nonempty
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Q, IsMin x₀ :=
    let ⟨_, hM, _⟩ := exists_isMaxChain_ncard_eq_posetHeight Q
    let ⟨a, _, _, ha, _, _, _⟩ := exists_isUpwardHasseWalk_of_isMaxChain hM; ⟨a, ha⟩
  let p (x : Q) : (SimpleGraph.hasse Q).Walk x₀ x := (hQtree.existsUnique_path x₀ x).choose
  have hp_path : ∀ x : Q, (p x).IsPath := fun x ↦ (hQtree.existsUnique_path x₀ x).choose_spec.1
  have hp_uniq : ∀ (x : Q) (q : (SimpleGraph.hasse Q).Walk x₀ x), q.IsPath → q = p x :=
    fun x q hq ↦ (hQtree.existsUnique_path x₀ x).choose_spec.2 q hq
  let par (z : Q) : Q := (p z).penultimate
  let S (x : Q) : Set Q :=
    {z : Q | z ≠ x₀ ∧ ((par z ⋖ z ∧ z ∈ (p x).support) ∨ (z ⋖ par z ∧ z ∉ (p x).support))}
  have hpar_adj : ∀ {z : Q}, z ≠ x₀ → par z ⋖ z ∨ z ⋖ par z := fun {z} hz ↦
    SimpleGraph.hasse_adj.mp ((p z).adj_penultimate fun hn ↦ hz <| List.mem_singleton.mp <|
      (SimpleGraph.Walk.nil_iff_support_eq.mp hn) ▸ (p z).end_mem_support)
  have hcov_step : ∀ {a b : Q}, a ⋖ b → ∃ z : Q, z ∉ S a ∧ S b = insert z (S a) :=
      fun {a b} hab ↦ by
    have hstep_gen : ∀ {u v : Q} (huv : (SimpleGraph.hasse Q).Adj u v), p v = (p u).concat huv →
        ∃ z : Q, ((u ⋖ v → z = v ∧ z ∉ S u ∧ S v = insert z (S u)) ∧
          (v ⋖ u → z = v ∧ z ∉ S v ∧ S u = insert z (S v))) := fun {u v} huv hpv ↦ by
      have hv_not : v ∉ (p u).support := fun hv_in ↦ by
        have hnd := (hp_path v).support_nodup
        rw [hpv, SimpleGraph.Walk.support_concat, List.nodup_append] at hnd
        exact hnd.2.2 v hv_in v (List.mem_singleton.mpr rfl) rfl
      have hvx₀ : v ≠ x₀ := fun h ↦ hv_not (h ▸ (p u).start_mem_support)
      have hpar_v : par v = u := by
        change (p v).penultimate = u; rw [hpv, SimpleGraph.Walk.penultimate_concat]
      have hs : ∀ z : Q, z ∈ (p v).support ↔ z ∈ (p u).support ∨ z = v := fun z ↦ by
        rw [hpv, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
      refine ⟨v, fun hup ↦ ⟨rfl, fun hvS ↦ hvS.2.elim (fun h ↦ hv_not h.2)
          (fun h ↦ lt_asymm hup.lt (hpar_v ▸ h.1).lt), Set.ext fun z ↦ ?_⟩,
        fun hdn ↦ ⟨rfl, fun hvS ↦ hvS.2.elim (fun h ↦ lt_asymm hdn.lt (hpar_v ▸ h.1).lt)
          (fun h ↦ h.2 (p v).end_mem_support), Set.ext fun z ↦ ?_⟩⟩
      · simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff]
        by_cases hzv : z = v
        · subst hzv; simp [hvx₀, hpar_v, hup]
        · simp [hzv, hs]
      · simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff]
        by_cases hzv : z = v
        · subst hzv; simp [hvx₀, hpar_v, hdn, hv_not]
        · simp [hzv, hs]
    have hadj := SimpleGraph.hasse_adj.mpr (Or.inl hab)
    by_cases ha : a ∈ (p b).support
    · obtain ⟨z, hz, _⟩ :=
        hstep_gen hadj (hQtree.isAcyclic.path_concat (hp_path a) (hp_path b) hadj ha)
      exact ⟨z, (hz hab).2⟩
    · obtain ⟨z, _, hz⟩ := hstep_gen hadj.symm
        (hQtree.isAcyclic.path_concat (hp_path b) (hp_path a) hadj.symm
          (hQtree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            (hp_path a) (hp_path b) hadj ha))
      exact ⟨z, (hz hab).2⟩
  have hS_mono : Monotone S := fun a b hab ↦ by
    obtain ⟨w, hw⟩ := exists_isUpwardHasseWalk_of_le hab; clear hab
    induction w with
    | nil => exact Set.Subset.rfl
    | cons _ _ ih =>
      rw [isUpwardHasseWalk_cons] at hw
      obtain ⟨z, _, hins⟩ := hcov_step hw.1
      exact (hins ▸ Set.subset_insert z _).trans (ih hw.2)
  have hwalk_inv : ∀ {a b : Q} (w : (SimpleGraph.hasse Q).Walk a b),
      (S a).ncard + gradedRank b = (S b).ncard + gradedRank a := fun {_ _} w ↦ by
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      rcases SimpleGraph.hasse_adj.mp hadj with huv | hvu
      · obtain ⟨z, hz, hins⟩ := hcov_step huv
        have : (S v).ncard = (S u).ncard + 1 := by
          rw [hins, Set.ncard_insert_of_notMem hz (Set.toFinite _)]
        have := CovBy.gradedRank_eq hQgrad huv; omega
      · obtain ⟨z, hz, hins⟩ := hcov_step hvu
        have : (S u).ncard = (S v).ncard + 1 := by
          rw [hins, Set.ncard_insert_of_notMem hz (Set.toFinite _)]
        have := CovBy.gradedRank_eq hQgrad hvu; omega
  have hS_card : ∀ x : Q, (S x).ncard = (S x₀).ncard + gradedRank x := fun x ↦ by
    obtain ⟨w⟩ := hQtree.isTree.connected.preconnected x₀ x
    have hinv := hwalk_inv w; rw [(isMin_iff_gradedRank_eq_zero x₀).mp hx₀] at hinv; omega
  have hsep : ∀ {a b : Q}, b ∉ (p a).support → S a ≠ S b := fun {a b} hb heq ↦ by
    have hbx₀ : b ≠ x₀ := fun h ↦ hb (h ▸ (p a).start_mem_support)
    rcases hpar_adj hbx₀ with hup | hdn
    · have hb_in : b ∈ S a := heq ▸ ⟨hbx₀, Or.inl ⟨hup, (p b).end_mem_support⟩⟩
      exact hb_in.2.elim (fun h ↦ hb h.2) fun h ↦ lt_asymm hup.lt h.1.lt
    · have hb_in : b ∈ S b := heq ▸ ⟨hbx₀, Or.inr ⟨hdn, hb⟩⟩
      exact hb_in.2.elim (fun h ↦ lt_asymm hdn.lt h.1.lt) fun h ↦ h.2 (p b).end_mem_support
  have hS_inj : Function.Injective S := fun a b hab ↦ by
    by_contra hne
    by_cases hb : b ∈ (p a).support
    · by_cases ha : a ∈ (p b).support
      · have htake : (p a).takeUntil b hb = p b := hp_uniq b _ ((hp_path a).takeUntil hb)
        have hnd := (hp_path a).support_nodup
        rw [← SimpleGraph.Walk.take_spec (p a) hb, SimpleGraph.Walk.support_append,
          List.nodup_append] at hnd
        have ha_tl : a ∈ ((p a).dropUntil b hb).support.tail := by
          cases hs : ((p a).dropUntil b hb).support with
          | nil => exact absurd (SimpleGraph.Walk.support_ne_nil _ hs) id
          | cons hd tl =>
            have hhd : hd = b := by
              simpa [hs] using SimpleGraph.Walk.head_support ((p a).dropUntil b hb)
            exact (List.mem_cons.mp (hs ▸ SimpleGraph.Walk.end_mem_support _)).elim
              (fun h ↦ absurd (h.trans hhd) hne) id
        exact hnd.2.2 a (htake.symm ▸ ha) a ha_tl rfl
      · exact hsep ha hab.symm
    · exact hsep hb hab
  have : Fintype Q := Fintype.ofFinite Q
  let m := Fintype.card Q; let eqv : Q ≃ Fin m := Fintype.equivFin Q
  let F (x : Q) : Finset (Fin m) := ((S x).toFinite.toFinset).map eqv.toEmbedding
  have hF_mem : ∀ x : Q, F x ∈ consecutiveLayers m (S x₀).ncard (posetHeight P) := fun x ↦ by
    rw [mem_consecutiveLayers]
    have hcard : #(F x) = (S x).ncard := by
      rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (S x) (Set.toFinite (S x))]
    have := hQheight ▸ gradedRank_lt_posetHeight x
    rw [hcard, hS_card x]; omega
  have hF_inj : Function.Injective F := fun a b hab ↦ hS_inj <| Set.ext fun z ↦ by
    have hz : eqv z ∈ F a ↔ eqv z ∈ F b := by rw [hab]
    simp only [F, Finset.mem_map, Equiv.toEmbedding_apply, Set.Finite.mem_toFinset,
      eqv.injective.eq_iff, exists_eq_right] at hz
    exact hz
  have hF_mono : Monotone F := fun a b hab y hy ↦ by
    simp only [F, Finset.mem_map, Set.Finite.mem_toFinset] at hy ⊢
    exact let ⟨z, hz, hyz⟩ := hy; ⟨z, hS_mono hab hz, hyz⟩
  exact isPosetFree_consecutiveLayers_of_le_posetLayerIndex hk_le m (S x₀).ncard
    (Order.IsWeakSubposet.trans ⟨embPQ, embPQ.injective, embPQ.monotone⟩
      ⟨fun x ↦ ⟨F x, hF_mem x⟩, fun _ _ h ↦ hF_inj (congrArg Subtype.val h), fun _ _ h ↦ hF_mono h⟩)

end Papers.arxiv_2405_09635
