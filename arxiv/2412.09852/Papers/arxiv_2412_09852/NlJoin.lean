module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Keehan, Arkadii Slinko, "A
   composition of Condorcet domains", arXiv:2412.09852, https://arxiv.org/abs/2412.09852v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09852.DomainBridge

import Mathlib.Tactic.FinCases

/-!
# Never-Last Composition, Right Obstructions, and Condorcet Preservation

This module defines the never-last composition `nlJoin`, interior restriction union
`joinInterior`, right obstructions `IsRightObstruction`, proves the never-condition
characterization of right obstructions (`Proposition 1`), and proves the Condorcetness part of
repaired `Theorem 1` (`nlJoin_isCondorcet`).

## Main declarations

- `nlJoin`, `nlJoin_def`, `mem_nlJoin_iff`, `joinInterior`, `joinInterior_eq_restrictSet`
- `IsRightObstruction`, `isRightObstruction_def`, `isRightObstruction_image_map_apply_iff`,
  `isRightObstruction_iff`
- `atTripleRank_of_chain`, `nlJoin_isCondorcet`

## Source correspondence

Corresponds to Section 1 of `NLjoins.tex` (`arXiv:2412.09852v1`):
never-last composition (`L102–L115`), right obstruction definition (`L132–L134`),
right obstruction characterization (`Proposition`, `L136–L150`), and the Condorcetness part of
`\label{thm:maxmax}` (`L152–L160`).

## Formalization Notes

Theorem `\label{thm:maxmax}` (`NLjoins.tex:152–156`) has three issues documented in
`README.md#formalization-notes`:
1. Line 154 writes `(D₁)_{-(n-1)} ∪ (D₂)_{-1}` instead of `(D₁)_{-1} ∪ (D₂)_{-n}` (`L159`).
2. Even with `E = (D₁)_{-1} ∪ (D₂)_{-n}`, Condorcetness requires that neither `a₁` in `D₁` nor
   `aₙ` in `D₂` satisfies never-third on `{a₁, i, j}` or `{i, j, aₙ}`.
3. Copiousness and maximality require `4 ≤ |α|` (or ampleness) and finiteness of `α`
   (proved in `NlJoinProperties.lean`).
Counterexamples to the unguarded claims are formalized in `SmallDomains.lean`.
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section Definitions

/-- The never-last composition `D₁ ◇ D₂` extending `D₁` with bottom `aₙ` and `D₂` with
bottom `a₁`. -/
def nlJoin {α : Type*} (a₁ aₙ : α)
    (D₁ : Set (LinearOrdering {x : α // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : α // x ≠ a₁})) : Set (LinearOrdering α) :=
  LinearOrdering.extendBottom aₙ '' D₁ ∪ LinearOrdering.extendBottom a₁ '' D₂

/-- Definitional unfolding of `nlJoin`. -/
theorem nlJoin_def {α : Type*} (a₁ aₙ : α)
    (D₁ : Set (LinearOrdering {x : α // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : α // x ≠ a₁})) :
    nlJoin a₁ aₙ D₁ D₂ =
      LinearOrdering.extendBottom aₙ '' D₁ ∪ LinearOrdering.extendBottom a₁ '' D₂ := by
  unfold nlJoin; rfl

/-- Membership characterization for `nlJoin`. -/
@[simp]
theorem mem_nlJoin_iff {α : Type*} (a₁ aₙ : α)
    (D₁ : Set (LinearOrdering {x : α // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : α // x ≠ a₁})) (w : LinearOrdering α) :
    w ∈ nlJoin a₁ aₙ D₁ D₂ ↔
      (∃ u ∈ D₁, LinearOrdering.extendBottom aₙ u = w) ∨
        (∃ v ∈ D₂, LinearOrdering.extendBottom a₁ v = w) := by
  rw [nlJoin_def]; simp [Set.mem_union, Set.mem_image]

/-- The interior union `(D₁)_{-a₁} ∪ (D₂)_{-aₙ}` on alternatives distinct from `a₁` and `aₙ`. -/
def joinInterior {α : Type*} (a₁ aₙ : α)
    (D₁ : Set (LinearOrdering {x : α // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : α // x ≠ a₁})) :
    Set (LinearOrdering {x : α // x ≠ a₁ ∧ x ≠ aₙ}) :=
  {w | ∃ u ∈ D₁, ∀ x y : {x : α // x ≠ a₁ ∧ x ≠ aₙ}, w.lt x y ↔ u.lt ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩} ∪
  {w | ∃ v ∈ D₂, ∀ x y : {x : α // x ≠ a₁ ∧ x ≠ aₙ}, w.lt x y ↔ v.lt ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩}

/-- `joinInterior` equals the restriction of `nlJoin` to `{x : α | x ≠ a₁ ∧ x ≠ aₙ}`. -/
theorem joinInterior_eq_restrictSet {α : Type*} (a₁ aₙ : α)
    (D₁ : Set (LinearOrdering {x : α // x ≠ aₙ}))
    (D₂ : Set (LinearOrdering {x : α // x ≠ a₁})) :
    joinInterior a₁ aₙ D₁ D₂ =
      restrictSet {x : α | x ≠ a₁ ∧ x ≠ aₙ} (nlJoin a₁ aₙ D₁ D₂) := by
  ext w
  rw [joinInterior, Set.mem_union, mem_restrictSet]
  simp only [Set.mem_ofPred_eq, mem_nlJoin_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨u, hu, huw⟩ | ⟨v, hv, hvw⟩)
    · refine ⟨LinearOrdering.extendBottom aₙ u, Or.inl ⟨u, hu, rfl⟩, ?_⟩
      ext x y
      simp only [LinearOrdering.restrict_lt, LinearOrdering.extendBottom_lt_of_ne u x.2.2 y.2.2]
      exact (huw x y).symm
    · refine ⟨LinearOrdering.extendBottom a₁ v, Or.inr ⟨v, hv, rfl⟩, ?_⟩
      ext x y
      simp only [LinearOrdering.restrict_lt, LinearOrdering.extendBottom_lt_of_ne v x.2.1 y.2.1]
      exact (hvw x y).symm
  · rintro ⟨w₀, ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩
    · left; refine ⟨u, hu, fun x y ↦ ?_⟩
      exact (LinearOrdering.restrict_lt {x : α | x ≠ a₁ ∧ x ≠ aₙ}
        (LinearOrdering.extendBottom aₙ u) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).trans
        (LinearOrdering.extendBottom_lt_of_ne u x.2.2 y.2.2)
    · right; refine ⟨v, hv, fun x y ↦ ?_⟩
      exact (LinearOrdering.restrict_lt {x : α | x ≠ a₁ ∧ x ≠ aₙ}
        (LinearOrdering.extendBottom a₁ v) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).trans
        (LinearOrdering.extendBottom_lt_of_ne v x.2.1 y.2.1)

end Definitions

section RightObstruction

/-- Alternative `a` is a **right obstruction** to the swap `b c → c b` in `D` if some
ordering in `D` realizes `b ≺ c ≺ a` while extending `D|_{a, b, c}` by `c ≺ b ≺ a` violates
Condorcetness. -/
def IsRightObstruction {α : Type*} (D : Set (LinearOrdering α)) (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (∃ w ∈ D, w.lt b c ∧ w.lt c a) ∧
    ∃ u : LinearOrdering ({a, b, c} : Set α),
      u.lt ⟨c, by simp⟩ ⟨b, by simp⟩ ∧ u.lt ⟨b, by simp⟩ ⟨a, by simp⟩ ∧
        ¬IsCondorcet (insert u (restrictSet ({a, b, c} : Set α) D))

/-- Definitional unfolding of `IsRightObstruction`. -/
theorem isRightObstruction_def {α : Type*} (D : Set (LinearOrdering α)) (a b c : α) :
    IsRightObstruction D a b c ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (∃ w ∈ D, w.lt b c ∧ w.lt c a) ∧
        ∃ u : LinearOrdering ({a, b, c} : Set α),
          u.lt ⟨c, by simp⟩ ⟨b, by simp⟩ ∧ u.lt ⟨b, by simp⟩ ⟨a, by simp⟩ ∧
            ¬IsCondorcet (insert u (restrictSet ({a, b, c} : Set α) D)) := by
  unfold IsRightObstruction; rfl

private def setCastEquiv {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem satisfiesNever_restrictSet_triple_iff {α : Type*}
    (D : Set (LinearOrdering α)) {x a b c : α} (hx : x ∈ ({a, b, c} : Set α)) (k : RankPos) :
    SatisfiesNever (restrictSet ({a, b, c} : Set α) D)
      ⟨x, hx⟩ ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ k ↔
      SatisfiesNever D x a b c k := by
  simp only [satisfiesNever_def, mem_restrictSet, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, atTripleRank_restrict_iff]

private noncomputable def tripleEquivFin3 {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ≃ ({a, b, c} : Set α) where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨a, by simp⟩
    | ⟨1, _⟩ => ⟨b, by simp⟩
    | ⟨2, _⟩ => ⟨c, by simp⟩
  invFun y :=
    let _ := Classical.propDecidable
    if y.1 = a then 0 else if y.1 = b then 1 else 2
  left_inv i := by
    let _ := Classical.propDecidable
    fin_cases i
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]
  right_inv y := by
    let _ := Classical.propDecidable
    rcases y with ⟨y, rfl | rfl | rfl⟩
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]

/-- Rank characterization of a chain `w.lt a b` and `w.lt b c` on `{a, b, c}`. -/
theorem atTripleRank_of_chain {α : Type*} {w : LinearOrdering α} {a b c : α}
    (hab : w.lt a b) (hbc : w.lt b c) :
    AtTripleRank w a a b c .first ∧
      AtTripleRank w b a b c .second ∧
      AtTripleRank w c a b c .third := by
  have hac : w.lt a c := w.trans hab hbc
  have h1 : AtTripleRank w a a b c .first := by
    rw [atTripleRank_first_iff]
    refine ⟨by simp, fun y hy hne ↦ ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hab
    · exact hac
  have h2 : AtTripleRank w b a b c .second := by
    rw [atTripleRank_second_iff]
    exact ⟨by simp, a, by simp, c, by simp, w.ne_of_lt hab, (w.ne_of_lt hbc).symm,
      w.ne_of_lt hac, hab, hbc⟩
  have h3 : AtTripleRank w c a b c .third := by
    rw [atTripleRank_third_iff]
    refine ⟨by simp, fun y hy hne ↦ ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact hac
    · exact hbc
    · exact absurd rfl hne
  exact ⟨h1, h2, h3⟩

/-- Transport of `IsRightObstruction` along an equivalence `e : α ≃ β`. -/
theorem isRightObstruction_image_map_apply_iff {α β : Type*} (e : α ≃ β)
    (D : Set (LinearOrdering α)) (a b c : α) :
    IsRightObstruction (LinearOrdering.map e '' D) (e a) (e b) (e c) ↔
      IsRightObstruction D a b c := by
  let f : ({a, b, c} : Set α) ≃ ({e a, e b, e c} : Set β) :=
    { toFun := fun x ↦ ⟨e x.1, by
        have hx : x.1 = a ∨ x.1 = b ∨ x.1 = c := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using x.2
        rcases hx with hx | hx | hx <;> simp [hx]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 = e a ∨ y.1 = e b ∨ y.1 = e c := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using y.2
        rcases hy with hy | hy | hy <;> simp [hy]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have himg : LinearOrdering.map f '' restrictSet ({a, b, c} : Set α) D =
      restrictSet ({e a, e b, e c} : Set β) (LinearOrdering.map e '' D) := by
    ext u
    simp only [Set.mem_image, mem_restrictSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w.map e, ⟨w, hw, rfl⟩, ?_⟩
      ext x y; simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, f]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w.restrict {a, b, c}, ⟨w, hw, rfl⟩, ?_⟩
      ext x y; simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, f]
  rw [isRightObstruction_def, isRightObstruction_def]
  simp only [e.injective.ne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hw_iff : (∃ w ∈ LinearOrdering.map e '' D, w.lt (e b) (e c) ∧ w.lt (e c) (e a)) ↔
      (∃ w ∈ D, w.lt b c ∧ w.lt c a) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, hw, by simpa using h1, by simpa using h2⟩
    · rintro ⟨w, hw, h1, h2⟩
      exact ⟨w.map e, ⟨w, hw, rfl⟩, by simpa using h1, by simpa using h2⟩
  refine and_congr hw_iff ⟨?_, ?_⟩
  · rintro ⟨u, hcb, hba, hnc⟩
    refine ⟨u.map f.symm, by simpa [f] using hcb, by simpa [f] using hba, fun hc ↦ hnc ?_⟩
    have hc' := (isCondorcet_image_map_iff f _).mpr hc
    rw [Set.image_insert_eq, himg] at hc'
    have hu : (u.map f.symm).map f = u := by rw [LinearOrdering.map_trans]; simp
    rwa [hu] at hc'
  · rintro ⟨u, hcb, hba, hnc⟩
    refine ⟨u.map f, by simpa [f] using hcb, by simpa [f] using hba, fun hc ↦ hnc ?_⟩
    rw [← himg, ← Set.image_insert_eq, isCondorcet_image_map_iff] at hc
    exact hc

private theorem set_triple_eq_triple {α : Type*} {a b c : α} {p q r : ({a, b, c} : Set α)}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ({⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩} : Set ({a, b, c} : Set α)) = {p, q, r} := by
  have h1 : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  have h2 : p.1 ≠ r.1 := fun h ↦ hpr (Subtype.ext h)
  have h3 : q.1 ≠ r.1 := fun h ↦ hqr (Subtype.ext h)
  ext ⟨y, hy⟩
  rcases p with ⟨p, rfl | rfl | rfl⟩ <;> rcases q with ⟨q, rfl | rfl | rfl⟩ <;>
    rcases r with ⟨r, rfl | rfl | rfl⟩ <;> simp at h1 h2 h3 <;>
    rcases hy with rfl | rfl | rfl <;> simp

/-- **Proposition 1**: Alternative `a` is a right obstruction to `b c → c b` in a Condorcet
domain `D` iff `D|_{\{a, b, c\}}` satisfies `cN_{\{a,b,c\}}1` or `bN_{\{a,b,c\}}2` (or both)
and no other never-condition. -/
theorem isRightObstruction_iff {α : Type*} {D : Set (LinearOrdering α)} (hD : IsCondorcet D)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsRightObstruction D a b c ↔
      (SatisfiesNever D c a b c .first ∨ SatisfiesNever D b a b c .second) ∧
        ∀ x ∈ ({a, b, c} : Set α), ∀ k : RankPos,
          SatisfiesNever D x a b c k → (x = c ∧ k = .first) ∨ (x = b ∧ k = .second) := by
  rw [isRightObstruction_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, ⟨w, hw, hbc_w, hca_w⟩, ⟨u, hcb_u, hba_u, hnc⟩⟩
    have hD_has := (isCondorcet_iff_forall_hasNeverCondition.mp hD) a b c hab hac hbc
    have honly : ∀ x ∈ ({a, b, c} : Set α), ∀ k : RankPos,
        SatisfiesNever D x a b c k → (x = c ∧ k = .first) ∨ (x = b ∧ k = .second) := by
      intro x hx k hsat
      have hr : SatisfiesNever (restrictSet ({a, b, c} : Set α) D)
          ⟨x, hx⟩ ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ k :=
        (satisfiesNever_restrictSet_triple_iff D hx k).mpr hsat
      have hnotu : AtTripleRank u ⟨x, hx⟩ ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ k := by
        by_contra hnu
        apply hnc
        rw [isCondorcet_iff_forall_hasNeverCondition]
        intro p q r hpq hpr hqr
        have hset := set_triple_eq_triple hpq hpr hqr
        have hxmem : (⟨x, hx⟩ : ({a, b, c} : Set α)) ∈
            ({⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩} : Set ({a, b, c} : Set α)) := by
          rcases hx with rfl | rfl | rfl <;> simp
        rw [hasNeverCondition_def]
        refine ⟨⟨x, hx⟩, hset ▸ hxmem, k, ?_⟩
        rw [satisfiesNever_congr_set _ _ hset.symm, satisfiesNever_def]
        intro v hv
        rcases hv with rfl | hv'
        · exact hnu
        · exact (satisfiesNever_def _ _ _ _ _ _).mp hr v hv'
      have hchain := atTripleRank_of_chain hcb_u hba_u
      have hnotu' : AtTripleRank u ⟨x, hx⟩ ⟨c, by simp⟩ ⟨b, by simp⟩ ⟨a, by simp⟩ k := by
        refine (atTripleRank_congr_set u ⟨x, hx⟩ ?_ k).mp hnotu
        ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hcb_ne : (⟨c, by simp⟩ : ({a, b, c} : Set α)) ≠ ⟨b, by simp⟩ :=
        fun h ↦ hbc.symm (congrArg Subtype.val h)
      have hca_ne : (⟨c, by simp⟩ : ({a, b, c} : Set α)) ≠ ⟨a, by simp⟩ :=
        fun h ↦ hac.symm (congrArg Subtype.val h)
      have hba_ne : (⟨b, by simp⟩ : ({a, b, c} : Set α)) ≠ ⟨a, by simp⟩ :=
        fun h ↦ hab.symm (congrArg Subtype.val h)
      cases k with
      | first =>
          have hxc := (existsUnique_mem_atTripleRank u hcb_ne hca_ne hba_ne .first).unique
            hnotu' hchain.1
          exact Or.inl ⟨congrArg Subtype.val hxc, rfl⟩
      | second =>
          have hxb := (existsUnique_mem_atTripleRank u hcb_ne hca_ne hba_ne .second).unique
            hnotu' hchain.2.1
          exact Or.inr ⟨congrArg Subtype.val hxb, rfl⟩
      | third =>
          have hxa := (existsUnique_mem_atTripleRank u hcb_ne hca_ne hba_ne .third).unique
            hnotu' hchain.2.2
          have hax : a = x := (congrArg Subtype.val hxa).symm
          subst hax
          have hw3 := (atTripleRank_of_chain hbc_w hca_w).2.2
          have hw3' : AtTripleRank w a a b c .third := by
            refine (atTripleRank_congr_set w a ?_ .third).mp hw3
            ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact absurd hw3' ((satisfiesNever_def _ _ _ _ _ _).mp hsat w hw)
    obtain ⟨x, hx, k, hsat⟩ := (hasNeverCondition_def _ _ _ _).mp hD_has
    refine ⟨?_, honly⟩
    rcases honly x hx k hsat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hsat
    · exact Or.inr hsat
  · rintro ⟨hcb, honly⟩
    refine ⟨hab, hac, hbc, ?_, ?_⟩
    · have hna3 : ¬SatisfiesNever D a a b c .third := fun h ↦ by
        rcases honly a (by simp) .third h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hac rfl
        · exact hab rfl
      rw [satisfiesNever_def] at hna3
      push Not at hna3
      obtain ⟨w, hw, hat⟩ := hna3
      rw [atTripleRank_third_iff] at hat
      have hba_w : w.lt b a := hat.2 b (by simp) hab.symm
      have hca_w : w.lt c a := hat.2 c (by simp) hac.symm
      refine ⟨w, hw, ?_, hca_w⟩
      rcases w.lt_or_gt_of_ne hbc with hbc_w | hcb_w
      · exact hbc_w
      · have hchain := atTripleRank_of_chain hcb_w hba_w
        have hc1 : AtTripleRank w c a b c .first :=
          (atTripleRank_congr_set w c (by ext y; simp; tauto) .first).mp hchain.1
        have hb2 : AtTripleRank w b a b c .second :=
          (atTripleRank_congr_set w b (by ext y; simp; tauto) .second).mp hchain.2.1
        rcases hcb with h1 | h2
        · exact absurd hc1 ((satisfiesNever_def _ _ _ _ _ _).mp h1 w hw)
        · exact absurd hb2 ((satisfiesNever_def _ _ _ _ _ _).mp h2 w hw)
    · let eSwap : ({c, b, a} : Set α) ≃ ({a, b, c} : Set α) :=
        setCastEquiv (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      let eCBA : Fin 3 ≃ ({a, b, c} : Set α) :=
        (tripleEquivFin3 hbc.symm hac.symm hab.symm).trans eSwap
      let u₀ : LinearOrdering ({a, b, c} : Set α) := LinearOrdering.ofEquiv eCBA
      have hcb_u : u₀.lt ⟨c, by simp⟩ ⟨b, by simp⟩ := by
        dsimp only [u₀]
        rw [LinearOrdering.ofEquiv_lt]
        simp [eCBA, eSwap, setCastEquiv, tripleEquivFin3, hbc]
      have hba_u : u₀.lt ⟨b, by simp⟩ ⟨a, by simp⟩ := by
        dsimp only [u₀]
        rw [LinearOrdering.ofEquiv_lt]
        simp [eCBA, eSwap, setCastEquiv, tripleEquivFin3, hbc, hac, hab]
      refine ⟨u₀, hcb_u, hba_u, fun hc ↦ ?_⟩
      obtain ⟨x, _, k, hsat⟩ := (hasNeverCondition_def _ _ _ _).mp
        ((isCondorcet_iff_forall_hasNeverCondition.mp hc)
          ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩
          (fun h ↦ hab (congrArg Subtype.val h))
          (fun h ↦ hac (congrArg Subtype.val h))
          (fun h ↦ hbc (congrArg Subtype.val h)))
      have hxD : SatisfiesNever D x.1 a b c k := by
        rw [← satisfiesNever_restrictSet_triple_iff D x.2 k]
        exact satisfiesNever_of_subset (Set.subset_insert _ _) hsat
      have hx' : x.1 ∈ ({a, b, c} : Set α) := x.2
      have hchain := atTripleRank_of_chain hcb_u hba_u
      rcases honly x.1 hx' k hxD with ⟨hx_eq, rfl⟩ | ⟨hx_eq, rfl⟩
      · have hxsub : x = ⟨c, by simp⟩ := Subtype.ext hx_eq
        subst hxsub
        exact (atTripleRank_congr_set u₀ ⟨c, by simp⟩
          (by ext ⟨y, hy⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          .first).mp hchain.1 |> fun hat ↦
            (satisfiesNever_def _ _ _ _ _ _).mp hsat u₀ (Set.mem_insert _ _) hat
      · have hxsub : x = ⟨b, by simp⟩ := Subtype.ext hx_eq
        subst hxsub
        exact (atTripleRank_congr_set u₀ ⟨b, by simp⟩
          (by ext ⟨y, hy⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          .second).mp hchain.2.1 |> fun hat ↦
            (satisfiesNever_def _ _ _ _ _ _).mp hsat u₀ (Set.mem_insert _ _) hat

end RightObstruction

section Theorem1Condorcet

private theorem eq_of_chain3 {γ : Type*} {p q r : γ} (hcov : ∀ x : γ, x = p ∨ x = q ∨ x = r)
    {u v : LinearOrdering γ} (hu1 : u.lt p q) (hv1 : v.lt p q)
    (hu2 : u.lt q r) (hv2 : v.lt q r) : u = v := by
  have hu3 := u.trans hu1 hu2
  have hv3 := v.trans hv1 hv2
  have hu21 := u.asymm hu1; have hv21 := v.asymm hv1
  have hu32 := u.asymm hu2; have hv32 := v.asymm hv2
  have hu31 := u.asymm hu3; have hv31 := v.asymm hv3
  ext x y
  rcases hcov x with rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl <;>
    simp [u.irrefl, v.irrefl, hu1, hv1, hu2, hv2, hu3, hv3, hu21, hv21, hu32, hv32, hu31, hv31]

private theorem hasNever_triple_bot_of_not_obs {α : Type*} {D : Set (LinearOrdering α)}
    {a i j : α} (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j)
    (hno1 : ¬IsRightObstruction D a i j) (hno2 : ¬IsRightObstruction D a j i)
    (hn3 : ¬SatisfiesNever D a a i j .third)
    (S' : Set (LinearOrdering ({i, j, a} : Set α)))
    (hS' : ∀ u ∈ S', u.lt ⟨i, by simp⟩ ⟨a, by simp⟩ ∧ u.lt ⟨j, by simp⟩ ⟨a, by simp⟩) :
    HasNeverCondition (restrictSet ({i, j, a} : Set α) D ∪ S')
      ⟨i, by simp⟩ ⟨j, by simp⟩ ⟨a, by simp⟩ := by
  have hna := hn3
  rw [satisfiesNever_def] at hna
  push Not at hna
  obtain ⟨w, hw, hat⟩ := hna
  rw [atTripleRank_third_iff] at hat
  have hia_w : w.lt i a := hat.2 i (by simp) hai.symm
  have hja_w : w.lt j a := hat.2 j (by simp) haj.symm
  have hcov : ∀ x : ({i, j, a} : Set α),
      x = ⟨i, by simp⟩ ∨ x = ⟨j, by simp⟩ ∨ x = ⟨a, by simp⟩ := fun ⟨x, hx⟩ ↦ by
    rcases hx with rfl | rfl | rfl <;> simp
  have hcond_union : IsCondorcet (restrictSet ({i, j, a} : Set α) D ∪ S') := by
    let eIJ : ({a, i, j} : Set α) ≃ ({i, j, a} : Set α) :=
      setCastEquiv (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    let eJI : ({a, j, i} : Set α) ≃ ({i, j, a} : Set α) :=
      setCastEquiv (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    rcases w.lt_or_gt_of_ne hij with hij_w | hji_w
    · let e2 : ({j, i, a} : Set α) ≃ ({a, i, j} : Set α) :=
        setCastEquiv (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      let u₀ : LinearOrdering ({a, i, j} : Set α) :=
        LinearOrdering.ofEquiv ((tripleEquivFin3 hij.symm haj.symm hai.symm).trans e2)
      have hji_u : u₀.lt ⟨j, by simp⟩ ⟨i, by simp⟩ := by
        dsimp only [u₀]; rw [LinearOrdering.ofEquiv_lt]
        simp [e2, setCastEquiv, tripleEquivFin3, hij]
      have hia_u : u₀.lt ⟨i, by simp⟩ ⟨a, by simp⟩ := by
        dsimp only [u₀]; rw [LinearOrdering.ofEquiv_lt]
        simp [e2, setCastEquiv, tripleEquivFin3, hij, haj, hai]
      have hC0 : IsCondorcet (insert u₀ (restrictSet ({a, i, j} : Set α) D)) := by
        by_contra hnc
        exact hno1 ⟨hai, haj, hij, ⟨w, hw, hij_w, hja_w⟩, u₀, hji_u, hia_u, hnc⟩
      have himg : LinearOrdering.map eIJ '' restrictSet ({a, i, j} : Set α) D =
          restrictSet ({i, j, a} : Set α) D := by
        ext v; simp only [Set.mem_image, mem_restrictSet]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
          exact ⟨w', hw', by ext x y; simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, eIJ,
            setCastEquiv]⟩
        · rintro ⟨w', hw', rfl⟩
          exact ⟨w'.restrict {a, i, j}, ⟨w', hw', rfl⟩,
            by ext x y; simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, eIJ, setCastEquiv]⟩
      have hC1 : IsCondorcet (insert (u₀.map eIJ) (restrictSet ({i, j, a} : Set α) D)) := by
        rw [← himg, ← Set.image_insert_eq, isCondorcet_image_map_iff]
        exact hC0
      refine hC1.mono ?_
      rintro v (hv | hv)
      · exact Set.mem_insert_of_mem _ hv
      · obtain ⟨hvi, hvj⟩ := hS' v hv
        have hij' : (⟨i, by simp⟩ : ({i, j, a} : Set α)) ≠ ⟨j, by simp⟩ :=
          fun h ↦ hij (congrArg Subtype.val h)
        rcases v.lt_or_gt_of_ne hij' with hvij | hvji
        · refine Set.mem_insert_of_mem _ ((mem_restrictSet _ _ _).mpr ⟨w, hw, ?_⟩)
          exact eq_of_chain3 hcov
            ((LinearOrdering.restrict_lt _ w ⟨i, by simp⟩ ⟨j, by simp⟩).mpr hij_w) hvij
            ((LinearOrdering.restrict_lt _ w ⟨j, by simp⟩ ⟨a, by simp⟩).mpr hja_w) hvj
        · left
          have hcov' : ∀ x : ({i, j, a} : Set α),
              x = ⟨j, by simp⟩ ∨ x = ⟨i, by simp⟩ ∨ x = ⟨a, by simp⟩ := fun x ↦ by
            rcases hcov x with h | h | h <;> simp [h]
          exact eq_of_chain3 hcov' hvji (by simpa [eIJ, setCastEquiv] using hji_u)
            hvi (by simpa [eIJ, setCastEquiv] using hia_u)
    · let e2 : ({i, j, a} : Set α) ≃ ({a, j, i} : Set α) :=
        setCastEquiv (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      let u₀ : LinearOrdering ({a, j, i} : Set α) :=
        LinearOrdering.ofEquiv ((tripleEquivFin3 hij hai.symm haj.symm).trans e2)
      have hij_u : u₀.lt ⟨i, by simp⟩ ⟨j, by simp⟩ := by
        dsimp only [u₀]; rw [LinearOrdering.ofEquiv_lt]
        simp [e2, setCastEquiv, tripleEquivFin3, hij.symm]
      have hja_u : u₀.lt ⟨j, by simp⟩ ⟨a, by simp⟩ := by
        dsimp only [u₀]; rw [LinearOrdering.ofEquiv_lt]
        simp [e2, setCastEquiv, tripleEquivFin3, hij.symm, hai, haj]
      have hC0 : IsCondorcet (insert u₀ (restrictSet ({a, j, i} : Set α) D)) := by
        by_contra hnc
        exact hno2 ⟨haj, hai, hij.symm, ⟨w, hw, hji_w, hia_w⟩, u₀, hij_u, hja_u, hnc⟩
      have himg : LinearOrdering.map eJI '' restrictSet ({a, j, i} : Set α) D =
          restrictSet ({i, j, a} : Set α) D := by
        ext v; simp only [Set.mem_image, mem_restrictSet]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
          exact ⟨w', hw', by ext x y; simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, eJI,
            setCastEquiv]⟩
        · rintro ⟨w', hw', rfl⟩
          exact ⟨w'.restrict {a, j, i}, ⟨w', hw', rfl⟩,
            by ext x y; simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, eJI, setCastEquiv]⟩
      have hC1 : IsCondorcet (insert (u₀.map eJI) (restrictSet ({i, j, a} : Set α) D)) := by
        rw [← himg, ← Set.image_insert_eq, isCondorcet_image_map_iff]
        exact hC0
      refine hC1.mono ?_
      rintro v (hv | hv)
      · exact Set.mem_insert_of_mem _ hv
      · obtain ⟨hvi, hvj⟩ := hS' v hv
        have hij' : (⟨i, by simp⟩ : ({i, j, a} : Set α)) ≠ ⟨j, by simp⟩ :=
          fun h ↦ hij (congrArg Subtype.val h)
        rcases v.lt_or_gt_of_ne hij' with hvij | hvji
        · left
          exact eq_of_chain3 hcov hvij (by simpa [eJI, setCastEquiv] using hij_u)
            hvj (by simpa [eJI, setCastEquiv] using hja_u)
        · refine Set.mem_insert_of_mem _ ((mem_restrictSet _ _ _).mpr ⟨w, hw, ?_⟩)
          have hcov' : ∀ x : ({i, j, a} : Set α),
              x = ⟨j, by simp⟩ ∨ x = ⟨i, by simp⟩ ∨ x = ⟨a, by simp⟩ := fun x ↦ by
            rcases hcov x with h | h | h <;> simp [h]
          exact eq_of_chain3 hcov'
            ((LinearOrdering.restrict_lt _ w ⟨j, by simp⟩ ⟨i, by simp⟩).mpr hji_w) hvji
            ((LinearOrdering.restrict_lt _ w ⟨i, by simp⟩ ⟨a, by simp⟩).mpr hia_w) hvi
  exact (isCondorcet_iff_forall_hasNeverCondition.mp hcond_union)
    ⟨i, by simp⟩ ⟨j, by simp⟩ ⟨a, by simp⟩
    (fun h ↦ hij (congrArg Subtype.val h))
    (fun h ↦ hai.symm (congrArg Subtype.val h))
    (fun h ↦ haj.symm (congrArg Subtype.val h))

private theorem hasNever_of_one_elem_bot {α : Type*} {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : x = a₁ ∨ y = a₁ ∨ z = a₁) (hₙ : x = aₙ ∨ y = aₙ ∨ z = aₙ) :
    HasNeverCondition (nlJoin a₁ aₙ D₁ D₂) x y z := by
  have hm : ∃ m ∈ ({x, y, z} : Set α), m ≠ a₁ ∧ m ≠ aₙ := by
    rcases h1 with rfl | rfl | rfl <;> rcases hₙ with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨z, by simp, hxz.symm, hyz.symm⟩
    · exact ⟨y, by simp, hxy.symm, hyz⟩
    · exact ⟨z, by simp, hyz.symm, hxz.symm⟩
    · exact absurd rfl hne
    · exact ⟨x, by simp, hxy, hxz⟩
    · exact ⟨y, by simp, hyz, hxy.symm⟩
    · exact ⟨x, by simp, hxz, hxy⟩
    · exact absurd rfl hne
  obtain ⟨m, hm_mem, hm1, hmₙ⟩ := hm
  rw [hasNeverCondition_def]
  refine ⟨m, hm_mem, .third, ?_⟩
  rw [satisfiesNever_def]
  intro w hw hat
  rw [atTripleRank_third_iff] at hat
  rw [mem_nlJoin_iff] at hw
  rcases hw with ⟨u, _, rfl⟩ | ⟨v, _, rfl⟩
  · have haₙ_mem : aₙ ∈ ({x, y, z} : Set α) := by
      rcases hₙ with rfl | rfl | rfl <;> simp
    have hlt := hat.2 aₙ haₙ_mem hmₙ.symm
    exact absurd hlt (LinearOrdering.not_extendBottom_lt_self aₙ u m)
  · have ha₁_mem : a₁ ∈ ({x, y, z} : Set α) := by
      rcases h1 with rfl | rfl | rfl <;> simp
    have hlt := hat.2 a₁ ha₁_mem hm1.symm
    exact absurd hlt (LinearOrdering.not_extendBottom_lt_self a₁ v m)

private theorem hasNever_lift_restrict {α : Type*} {D : Set (LinearOrdering α)}
    {S : Set α} {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : HasNeverCondition (restrictSet S D) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩) :
    HasNeverCondition D a b c := by
  rw [hasNeverCondition_def] at h ⊢
  obtain ⟨x, hx, k, hsat⟩ := h
  refine ⟨x.1, ?_, k, ?_⟩
  · rcases hx with h1 | h2 | h3 <;> [rw [h1]; rw [h2]; rw [h3]] <;> simp
  · rw [satisfiesNever_def]
    intro w hw
    have h1 := (satisfiesNever_def _ _ _ _ _ _).mp hsat (w.restrict S)
      ((mem_restrictSet S D (w.restrict S)).mpr ⟨w, hw, rfl⟩)
    rwa [atTripleRank_restrict_iff] at h1

private theorem triple_extract_other {α : Type*} {a x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ha : x = a ∨ y = a ∨ z = a) :
    ∃ i j : α, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ ({x, y, z} : Set α) = {i, j, a} := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨y, z, hyz, hxy.symm, hxz.symm, ?_⟩
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine ⟨x, z, hxz, hxy, hyz.symm, ?_⟩
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine ⟨x, y, hxy, hxz, hyz, ?_⟩
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Theorem 1 (Condorcetness, repaired)**: Under the repaired conditions that
`E = (D₁)_{-a₁} ∪ (D₂)_{-aₙ}` is Condorcet, `aₙ` is neither a right obstruction nor never-third
on any `{i, j, aₙ}` in `D₂`, and `a₁` is neither a right obstruction nor never-third on any
`{a₁, i, j}` in `D₁`, the never-last join `nlJoin a₁ aₙ D₁ D₂` is Condorcet. -/
theorem nlJoin_isCondorcet {α : Type*} {a₁ aₙ : α} (hne : a₁ ≠ aₙ)
    {D₁ : Set (LinearOrdering {x : α // x ≠ aₙ})}
    {D₂ : Set (LinearOrdering {x : α // x ≠ a₁})}
    (hE : IsCondorcet (joinInterior a₁ aₙ D₁ D₂))
    (hno₁ : ∀ i j : {x : α // x ≠ aₙ}, i ≠ j → i.1 ≠ a₁ → j.1 ≠ a₁ →
      ¬IsRightObstruction D₁ ⟨a₁, hne⟩ i j)
    (hno₂ : ∀ i j : {x : α // x ≠ a₁}, i ≠ j → i.1 ≠ aₙ → j.1 ≠ aₙ →
      ¬IsRightObstruction D₂ ⟨aₙ, hne.symm⟩ i j)
    (hnn₁ : ∀ i j : {x : α // x ≠ aₙ}, i ≠ j → i.1 ≠ a₁ → j.1 ≠ a₁ →
      ¬SatisfiesNever D₁ ⟨a₁, hne⟩ ⟨a₁, hne⟩ i j .third)
    (hnn₂ : ∀ i j : {x : α // x ≠ a₁}, i ≠ j → i.1 ≠ aₙ → j.1 ≠ aₙ →
      ¬SatisfiesNever D₂ ⟨aₙ, hne.symm⟩ ⟨aₙ, hne.symm⟩ i j .third) :
    IsCondorcet (nlJoin a₁ aₙ D₁ D₂) := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  intro x y z hxy hxz hyz
  by_cases h1 : x = a₁ ∨ y = a₁ ∨ z = a₁
  · by_cases hₙ : x = aₙ ∨ y = aₙ ∨ z = aₙ
    · exact hasNever_of_one_elem_bot hne hxy hxz hyz h1 hₙ
    · push Not at hₙ
      obtain ⟨i, j, hij, hi1, hj1, hset⟩ := triple_extract_other hxy hxz hyz h1
      have hiₙ : i ≠ aₙ := by
        have hm : i ∈ ({x, y, z} : Set α) := by rw [hset]; simp
        rcases hm with rfl | rfl | rfl <;> tauto
      have hjₙ : j ≠ aₙ := by
        have hm : j ∈ ({x, y, z} : Set α) := by rw [hset]; simp
        rcases hm with rfl | rfl | rfl <;> tauto
      let i' : {t : α // t ≠ aₙ} := ⟨i, hiₙ⟩
      let j' : {t : α // t ≠ aₙ} := ⟨j, hjₙ⟩
      let a₁' : {t : α // t ≠ aₙ} := ⟨a₁, hne⟩
      let S_sub : Set ({t : α // t ≠ aₙ}) := {i', j', a₁'}
      let S' : Set (LinearOrdering S_sub) :=
        {u | u.lt ⟨i', by simp [S_sub]⟩ ⟨a₁', by simp [S_sub]⟩ ∧
             u.lt ⟨j', by simp [S_sub]⟩ ⟨a₁', by simp [S_sub]⟩}
      have hhas := hasNever_triple_bot_of_not_obs
        (fun h ↦ hi1 (congrArg Subtype.val h).symm)
        (fun h ↦ hj1 (congrArg Subtype.val h).symm)
        (fun h ↦ hij (congrArg Subtype.val h))
        (hno₁ i' j' (fun h ↦ hij (congrArg Subtype.val h)) hi1 hj1)
        (hno₁ j' i' (fun h ↦ hij.symm (congrArg Subtype.val h)) hj1 hi1)
        (hnn₁ i' j' (fun h ↦ hij (congrArg Subtype.val h)) hi1 hj1) S' (fun _ hu ↦ hu)
      let e : S_sub ≃ ({i, j, a₁} : Set α) :=
        { toFun := fun t ↦ ⟨t.1.1, by
            have ht : t.1 = i' ∨ t.1 = j' ∨ t.1 = a₁' := by
              simpa only [S_sub, Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, i', j', a₁']⟩
          invFun := fun t ↦ ⟨⟨t.1, by
            have ht : t.1 = i ∨ t.1 = j ∨ t.1 = a₁ := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, hiₙ, hjₙ, hne]⟩, by
            have ht : t.1 = i ∨ t.1 = j ∨ t.1 = a₁ := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [S_sub, ht, i', j', a₁']⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub : restrictSet ({i, j, a₁} : Set α) (nlJoin a₁ aₙ D₁ D₂) ⊆
          LinearOrdering.map e '' (restrictSet S_sub D₁ ∪ S') := by
        intro v hv; rw [mem_restrictSet] at hv; rcases hv with ⟨w, hw, rfl⟩
        rw [mem_nlJoin_iff] at hw
        refine ⟨(w.restrict {i, j, a₁}).map e.symm, ?_, by rw [LinearOrdering.map_trans]; simp⟩
        rcases hw with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
        · left; refine (mem_restrictSet _ _ _).mpr ⟨u, hu, ?_⟩
          ext a b
          simp only [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e]
          exact (LinearOrdering.extendBottom_lt_of_ne u a.1.2 b.1.2).symm
        · right
          refine ⟨?_, ?_⟩
          · simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e, i', a₁',
              LinearOrdering.extendBottom_lt_self v hi1]
          · simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e, j', a₁',
              LinearOrdering.extendBottom_lt_self v hj1]
      rw [hasNeverCondition_congr_set _ hset]
      refine hasNever_lift_restrict (S := {i, j, a₁}) (by simp) (by simp) (by simp) ?_
      have hhas_ij1 : HasNeverCondition
          (LinearOrdering.map e '' (restrictSet S_sub D₁ ∪ S'))
          ⟨i, by simp⟩ ⟨j, by simp⟩ ⟨a₁, by simp⟩ := by
        rw [hasNeverCondition_map_iff]; exact hhas
      exact hasNeverCondition_of_subset hsub hhas_ij1
  · by_cases hₙ : x = aₙ ∨ y = aₙ ∨ z = aₙ
    · push Not at h1
      obtain ⟨i, j, hij, hiₙ, hjₙ, hset⟩ := triple_extract_other hxy hxz hyz hₙ
      have hi1 : i ≠ a₁ := by
        have hm : i ∈ ({x, y, z} : Set α) := by rw [hset]; simp
        rcases hm with rfl | rfl | rfl <;> tauto
      have hj1 : j ≠ a₁ := by
        have hm : j ∈ ({x, y, z} : Set α) := by rw [hset]; simp
        rcases hm with rfl | rfl | rfl <;> tauto
      let i' : {t : α // t ≠ a₁} := ⟨i, hi1⟩
      let j' : {t : α // t ≠ a₁} := ⟨j, hj1⟩
      let aₙ' : {t : α // t ≠ a₁} := ⟨aₙ, hne.symm⟩
      let S_sub : Set ({t : α // t ≠ a₁}) := {i', j', aₙ'}
      let S' : Set (LinearOrdering S_sub) :=
        {u | u.lt ⟨i', by simp [S_sub]⟩ ⟨aₙ', by simp [S_sub]⟩ ∧
             u.lt ⟨j', by simp [S_sub]⟩ ⟨aₙ', by simp [S_sub]⟩}
      have hhas := hasNever_triple_bot_of_not_obs
        (fun h ↦ hiₙ (congrArg Subtype.val h).symm)
        (fun h ↦ hjₙ (congrArg Subtype.val h).symm)
        (fun h ↦ hij (congrArg Subtype.val h))
        (hno₂ i' j' (fun h ↦ hij (congrArg Subtype.val h)) hiₙ hjₙ)
        (hno₂ j' i' (fun h ↦ hij.symm (congrArg Subtype.val h)) hjₙ hiₙ)
        (hnn₂ i' j' (fun h ↦ hij (congrArg Subtype.val h)) hiₙ hjₙ) S' (fun _ hu ↦ hu)
      let e : S_sub ≃ ({i, j, aₙ} : Set α) :=
        { toFun := fun t ↦ ⟨t.1.1, by
            have ht : t.1 = i' ∨ t.1 = j' ∨ t.1 = aₙ' := by
              simpa only [S_sub, Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, i', j', aₙ']⟩
          invFun := fun t ↦ ⟨⟨t.1, by
            have ht : t.1 = i ∨ t.1 = j ∨ t.1 = aₙ := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [ht, hi1, hj1, hne.symm]⟩, by
            have ht : t.1 = i ∨ t.1 = j ∨ t.1 = aₙ := by
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using t.2
            rcases ht with ht | ht | ht <;> simp [S_sub, ht, i', j', aₙ']⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub : restrictSet ({i, j, aₙ} : Set α) (nlJoin a₁ aₙ D₁ D₂) ⊆
          LinearOrdering.map e '' (restrictSet S_sub D₂ ∪ S') := by
        intro v hv; rw [mem_restrictSet] at hv; rcases hv with ⟨w, hw, rfl⟩
        rw [mem_nlJoin_iff] at hw
        refine ⟨(w.restrict {i, j, aₙ}).map e.symm, ?_, by rw [LinearOrdering.map_trans]; simp⟩
        rcases hw with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
        · right
          refine ⟨?_, ?_⟩
          · simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e, i', aₙ',
              LinearOrdering.extendBottom_lt_self u hiₙ]
          · simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e, j', aₙ',
              LinearOrdering.extendBottom_lt_self u hjₙ]
        · left; refine (mem_restrictSet _ _ _).mpr ⟨v, hv, ?_⟩
          ext a b
          simp only [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e]
          exact (LinearOrdering.extendBottom_lt_of_ne v a.1.2 b.1.2).symm
      rw [hasNeverCondition_congr_set _ hset]
      refine hasNever_lift_restrict (S := {i, j, aₙ}) (by simp) (by simp) (by simp) ?_
      have hhas_ijₙ : HasNeverCondition
          (LinearOrdering.map e '' (restrictSet S_sub D₂ ∪ S'))
          ⟨i, by simp⟩ ⟨j, by simp⟩ ⟨aₙ, by simp⟩ := by
        rw [hasNeverCondition_map_iff]; exact hhas
      exact hasNeverCondition_of_subset hsub hhas_ijₙ
    · push Not at h1 hₙ
      rw [joinInterior_eq_restrictSet] at hE
      have hres := (isCondorcet_iff_forall_hasNeverCondition.mp hE)
        ⟨x, h1.1, hₙ.1⟩ ⟨y, h1.2.1, hₙ.2.1⟩ ⟨z, h1.2.2, hₙ.2.2⟩
        (fun h ↦ hxy (congrArg Subtype.val h))
        (fun h ↦ hxz (congrArg Subtype.val h))
        (fun h ↦ hyz (congrArg Subtype.val h))
      exact hasNever_lift_restrict (S := {t | t ≠ a₁ ∧ t ≠ aₙ})
        ⟨h1.1, hₙ.1⟩ ⟨h1.2.1, hₙ.2.1⟩ ⟨h1.2.2, hₙ.2.2⟩ hres

end Theorem1Condorcet

end Papers.arxiv_2412_09852

end
