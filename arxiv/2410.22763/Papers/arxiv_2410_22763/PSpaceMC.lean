module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.UEGReduction
public import Papers.arxiv_2410_22763.Alg3Refutation
public import CslibFrontier.Computability.Complexity.Classes.Space

/-!
# Exact Finite-Skill-Pool Theorems for Quantified Epistemic Skill Logics

Establishes the exact finite-skill-pool soundness and completeness theorems (Section 3.3.2 of
Xiaolong Liang and Yì N. Wáng, *Epistemic Skills: Logical Dynamics of Knowing and Forgetting*,
`arXiv:2410.22763`, EPTCS 409, 2024) on all fragments where a polynomial-sized skill pool is
exact:

1. **All field-knowledge-free (`F`-free) quantifier logics**:
   `ops ⊆ {C, D, E, +, -, =, ≡, ⊞, ⊟, □}`.
   Adding two fresh skills `s, s' ∉ S₁` (where `S₁` collects all skills in `M.edges`, `M.caps`,
   and `φ`) makes `SatisfiesBounded (S₁ ∪ {s, s'})` exact via the collapse congruence
   `collapseSet S₁ s X = (X ∩ S₁) ∪ {t | t = s ∧ (X \ S₁).Nonempty}`.
2. **All `⊞`/`□`-free quantifier logics with field knowledge `F`**:
   `ops ⊆ {C, D, E, F, +, -, =, ≡, ⊟}`.
   Since `⊟` only shrinks capabilities, `C(a) ⊆ S₁` is preserved throughout evaluation, and one
   fresh skill `s' ∉ S₁` suffices for no-op subtraction.

(For the complementary interaction of `F_G` with `{⊞, □}`, see `Alg3Refutation.lean`.)

## Main definitions

* `Papers.arxiv_2410_22763.fFreeOps`: `{C, D, E, +, -, =, ≡, ⊞, ⊟, □}`.
* `Papers.arxiv_2410_22763.boxminusOnlyOps`: `{C, D, E, F, +, -, =, ≡, ⊟}`.

## Main results

* `Papers.arxiv_2410_22763.satisfies_iff_bounded_fFree`: exact 2-fresh-skill pool theorem for
  all `F`-free formulas.
* `Papers.arxiv_2410_22763.satisfies_iff_bounded_boxminusOnly`: exact 2-fresh-skill pool
  theorem for all `⊞`/`□`-free formulas (including `F_G`).
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity PaperLib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- All ten operators excluding field knowledge `F_G`. -/
@[expose]
def fFreeOps : Finset Op :=
  {.C, .D, .E, .add, .sub, .assign, .learn, .boxplus, .boxminus, .box}

/-- All nine operators including `F_G` and `⊟`, excluding `⊞` and `□`. -/
@[expose]
def boxminusOnlyOps : Finset Op :=
  {.C, .D, .E, .F, .add, .sub, .assign, .learn, .boxminus}

theorem mem_boxminusOnlyOps_iff (o : Op) :
    o ∈ boxminusOnlyOps ↔ o = .C ∨ o = .D ∨ o = .E ∨ o = .F ∨
      o = .add ∨ o = .sub ∨ o = .assign ∨ o = .learn ∨ o = .boxminus := by
  simp [boxminusOnlyOps]

/-! ### Part 1: Finite-skill-pool soundness and completeness -/

/-- Collapse a capability set `X` onto `S₁ ∪ {s}` (`s ∉ S₁`) by identifying all fresh skills
outside `S₁` with the single representative `s`. -/
private def collapseSet (S₁ : Finset ℕ) (s : ℕ) (X : Set ℕ) : Set ℕ :=
  (X ∩ (S₁ : Set ℕ)) ∪ {t | t = s ∧ (X \ (S₁ : Set ℕ)).Nonempty}

/-- Collapse a capability function pointwise. -/
private def collapseCap (S₁ : Finset ℕ) (s : ℕ) (C : ℕ → Set ℕ) : ℕ → Set ℕ :=
  fun a => collapseSet S₁ s (C a)

private theorem collapseSet_eq_iff {S₁ : Finset ℕ} {s : ℕ} (hs : s ∉ S₁) {X Y : Set ℕ} :
    collapseSet S₁ s X = collapseSet S₁ s Y ↔
      X ∩ (S₁ : Set ℕ) = Y ∩ (S₁ : Set ℕ) ∧
      ((X \ (S₁ : Set ℕ)).Nonempty ↔ (Y \ (S₁ : Set ℕ)).Nonempty) := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · ext t
      have ht := Set.ext_iff.1 heq t
      simp only [collapseSet, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_coe] at ht ⊢
      constructor
      · intro h
        rcases ht.1 (Or.inl h) with h' | ⟨rfl, _⟩
        · exact h'
        · exact absurd h.2 hs
      · intro h
        rcases ht.2 (Or.inl h) with h' | ⟨rfl, _⟩
        · exact h'
        · exact absurd h.2 hs
    · have ht := Set.ext_iff.1 heq s
      simp only [collapseSet, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_coe, true_and] at ht
      exact ⟨fun h => (ht.1 (Or.inr h)).elim (fun h' => absurd h'.2 hs) id,
        fun h => (ht.2 (Or.inr h)).elim (fun h' => absurd h'.2 hs) id⟩
  · rintro ⟨hinter, hne⟩
    ext t
    simp only [collapseSet, Set.mem_union, Set.mem_ofPred_eq]
    rw [hinter, hne]

private theorem collapseSet_subset_edge {S₁ : Finset ℕ} {s : ℕ} (hs : s ∉ S₁)
    {E : Set ℕ} (hE : E ⊆ (S₁ : Set ℕ)) (X : Set ℕ) :
    collapseSet S₁ s X ⊆ E ↔ X ⊆ E := by
  constructor
  · intro h t ht
    by_cases htS : t ∈ S₁
    · exact h (Or.inl ⟨ht, htS⟩)
    · exact absurd (hE (h (Or.inr ⟨rfl, ⟨t, ht, htS⟩⟩))) hs
  · rintro h t (⟨ht1, _⟩ | ⟨rfl, u, hu1, hu2⟩)
    · exact h ht1
    · exact absurd (hE (h hu1)) hu2

private theorem collapseSet_add_eq {S₁ : Finset ℕ} {s : ℕ} (hs : s ∉ S₁) {X Y Z W : Set ℕ}
    (hXY : collapseSet S₁ s X = collapseSet S₁ s Y)
    (hZW : collapseSet S₁ s Z = collapseSet S₁ s W) :
    collapseSet S₁ s (X ∪ Z) = collapseSet S₁ s (Y ∪ W) := by
  obtain ⟨h1, h2⟩ := (collapseSet_eq_iff hs).1 hXY
  obtain ⟨h3, h4⟩ := (collapseSet_eq_iff hs).1 hZW
  refine (collapseSet_eq_iff hs).2 ⟨?_, ?_⟩
  · rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right, h1, h3]
  · rw [Set.union_sdiff_distrib, Set.union_sdiff_distrib, Set.union_nonempty, Set.union_nonempty,
      h2, h4]

private theorem collapseSet_sub_known {S₁ : Finset ℕ} {s : ℕ} (hs : s ∉ S₁) {X Y : Set ℕ}
    {S : Finset ℕ} (hS : S ⊆ S₁) (hXY : collapseSet S₁ s X = collapseSet S₁ s Y) :
    collapseSet S₁ s (X \ (S : Set ℕ)) = collapseSet S₁ s (Y \ (S : Set ℕ)) := by
  obtain ⟨h1, h2⟩ := (collapseSet_eq_iff hs).1 hXY
  have hsd : ∀ A : Set ℕ, (A \ (S : Set ℕ)) \ (S₁ : Set ℕ) = A \ (S₁ : Set ℕ) := fun A => by
    ext u; simp only [Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun ⟨⟨ha, _⟩, hu⟩ => ⟨ha, hu⟩, fun ⟨ha, hu⟩ => ⟨⟨ha, fun h => hu (hS h)⟩, hu⟩⟩
  refine (collapseSet_eq_iff hs).2 ⟨?_, ?_⟩
  · ext t
    have ht := Set.ext_iff.1 h1 t
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Finset.mem_coe] at ht ⊢
    exact ⟨fun ⟨⟨hX, hns⟩, h1t⟩ => ⟨⟨(ht.1 ⟨hX, h1t⟩).1, hns⟩, h1t⟩,
      fun ⟨⟨hY, hns⟩, h1t⟩ => ⟨⟨(ht.2 ⟨hY, h1t⟩).1, hns⟩, h1t⟩⟩
  · rw [hsd, hsd, h2]

private theorem satisfies_iff_bounded_fFree_aux {World : Type*}
    {M : Model World ℕ ℕ ℕ} {S₁ : Finset ℕ} {s s' : ℕ}
    (hs : s ∉ S₁) (hs' : s' ∉ S₁) (hss' : s ≠ s')
    (hE : ∀ w u, M.edge w u ⊆ (S₁ : Set ℕ)) :
    ∀ (φ : Formula ℕ ℕ ℕ), φ.InSublanguage fFreeOps →
      (∀ t, φ.skillOccurs t → t ∈ S₁) →
      ∀ (C C' : ℕ → Set ℕ) (w : World),
        (∀ a, (C a).Finite) →
        (∀ a, C' a ⊆ ((insert s' (insert s S₁) : Finset ℕ) : Set ℕ)) →
        collapseCap S₁ s C = collapseCap S₁ s C' →
        (Satisfies { M with cap := C } w φ ↔
          SatisfiesBounded (insert s' (insert s S₁)) { M with cap := C' } w φ) := by
  let pool := insert s' (insert s S₁)
  intro φ
  induction φ with
  | atom _ => intro _ _ _ _ _ _ _ _; rfl
  | neg _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    exact not_congr (ih hsub hsk C C' w hfin hC' hcoll)
  | imp _ _ ih₁ ih₂ =>
    intro hsub hsk C C' w hfin hC' hcoll
    exact imp_congr (ih₁ hsub.1 (fun t ht => hsk t (Or.inl ht)) C C' w hfin hC' hcoll)
      (ih₂ hsub.2 (fun t ht => hsk t (Or.inr ht)) C C' w hfin hC' hcoll)
  | know a _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    simp only [satisfies_know, satisfiesBounded_know]
    refine forall_congr' fun u => ?_
    have hsub_eq : (C a ⊆ M.edge w u) ↔ (C' a ⊆ M.edge w u) := by
      rw [← collapseSet_subset_edge hs (hE w u) (C a),
        ← collapseSet_subset_edge hs (hE w u) (C' a)]
      exact congrArg (· ⊆ M.edge w u) (congrFun hcoll a) ▸ Iff.rfl
    rw [hsub_eq]
    exact imp_congr_right fun _ => ih hsub hsk C C' u hfin hC' hcoll
  | common G _ _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    simp only [satisfies_common, satisfiesBounded_common]
    have hrel : (fun x y => ∃ a ∈ G, C' a ⊆ M.edge x y) =
        (fun x y => ∃ a ∈ G, C a ⊆ M.edge x y) := by
      funext x y
      refine propext (exists_congr fun a => and_congr_right fun _ => ?_)
      rw [← collapseSet_subset_edge hs (hE x y) (C a),
        ← collapseSet_subset_edge hs (hE x y) (C' a)]
      exact congrArg (· ⊆ M.edge x y) (congrFun hcoll a).symm ▸ Iff.rfl
    rw [hrel]
    exact forall_congr' fun u => imp_congr_right fun _ => ih hsub.2 hsk C C' u hfin hC' hcoll
  | distrib G _ _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    simp only [satisfies_distrib, satisfiesBounded_distrib, Set.iUnion_subset_iff]
    refine forall_congr' fun u => ?_
    have hcond : (∀ a ∈ G, C' a ⊆ M.edge w u) ↔ (∀ a ∈ G, C a ⊆ M.edge w u) := by
      refine forall_congr' fun a => imp_congr_right fun _ => ?_
      rw [← collapseSet_subset_edge hs (hE w u) (C a),
        ← collapseSet_subset_edge hs (hE w u) (C' a)]
      exact congrArg (· ⊆ M.edge w u) (congrFun hcoll a).symm ▸ Iff.rfl
    rw [hcond]
    exact imp_congr_right fun _ => ih hsub.2 hsk C C' u hfin hC' hcoll
  | everybody G _ _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    simp only [satisfies_everybody, satisfiesBounded_everybody]
    refine forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun u => ?_
    have hsub_eq : (C a ⊆ M.edge w u) ↔ (C' a ⊆ M.edge w u) := by
      rw [← collapseSet_subset_edge hs (hE w u) (C a),
        ← collapseSet_subset_edge hs (hE w u) (C' a)]
      exact congrArg (· ⊆ M.edge w u) (congrFun hcoll a) ▸ Iff.rfl
    rw [hsub_eq]
    exact imp_congr_right fun _ => ih hsub.2 hsk C C' u hfin hC' hcoll
  | field _ _ _ _ =>
    intro hsub; exact False.elim (by simp [Formula.inSublanguage_field, fFreeOps] at hsub)
  | upskill S _ a _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    have hS1 : S ⊆ S₁ := fun t ht => hsk t (Or.inl ht)
    have hSp : (S : Set ℕ) ⊆ (pool : Set ℕ) := fun t ht =>
      Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS1 ht)))
    have hfin' : ∀ x, (capAdd C a (S : Set ℕ) x).Finite := fun x => by
      simp only [capAdd_apply]; split_ifs
      · exact (hfin a).union S.finite_toSet
      · exact hfin x
    have hC'' : ∀ x, capAdd C' a (S : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
      simp only [capAdd_apply]; split_ifs
      · exact Set.union_subset (hC' a) hSp
      · exact hC' x
    have hcoll' : collapseCap S₁ s (capAdd C a (S : Set ℕ)) =
        collapseCap S₁ s (capAdd C' a (S : Set ℕ)) := by
      funext x; simp only [collapseCap, capAdd_apply]; split_ifs
      · exact collapseSet_add_eq hs (congrFun hcoll a) rfl
      · exact congrFun hcoll x
    exact ih hsub.2 (fun t ht => hsk t (Or.inr ht)) _ _ w hfin' hC'' hcoll'
  | downskill S _ a _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    have hS1 : S ⊆ S₁ := fun t ht => hsk t (Or.inl ht)
    have hfin' : ∀ x, (capSub C a (S : Set ℕ) x).Finite := fun x => by
      simp only [capSub_apply]; split_ifs
      · exact (hfin a).sdiff
      · exact hfin x
    have hC'' : ∀ x, capSub C' a (S : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
      simp only [capSub_apply]; split_ifs
      · exact Set.sdiff_subset.trans (hC' a)
      · exact hC' x
    have hcoll' : collapseCap S₁ s (capSub C a (S : Set ℕ)) =
        collapseCap S₁ s (capSub C' a (S : Set ℕ)) := by
      funext x; simp only [collapseCap, capSub_apply]; split_ifs
      · exact collapseSet_sub_known hs hS1 (congrFun hcoll a)
      · exact congrFun hcoll x
    exact ih hsub.2 (fun t ht => hsk t (Or.inr ht)) _ _ w hfin' hC'' hcoll'
  | reskill S _ a _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    have hS1 : S ⊆ S₁ := fun t ht => hsk t (Or.inl ht)
    have hSp : (S : Set ℕ) ⊆ (pool : Set ℕ) := fun t ht =>
      Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS1 ht)))
    have hfin' : ∀ x, (capAssign C a (S : Set ℕ) x).Finite := fun x => by
      simp only [capAssign_apply]; split_ifs
      · exact S.finite_toSet
      · exact hfin x
    have hC'' : ∀ x, capAssign C' a (S : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
      simp only [capAssign_apply]; split_ifs
      · exact hSp
      · exact hC' x
    have hcoll' : collapseCap S₁ s (capAssign C a (S : Set ℕ)) =
        collapseCap S₁ s (capAssign C' a (S : Set ℕ)) := by
      funext x; simp only [collapseCap, capAssign_apply]; split_ifs
      · rfl
      · exact congrFun hcoll x
    exact ih hsub.2 (fun t ht => hsk t (Or.inr ht)) _ _ w hfin' hC'' hcoll'
  | learn b a _ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    have hfin' : ∀ x, (capLearn C a b x).Finite := fun x => by
      simp only [capLearn_apply]; split_ifs
      · exact hfin b
      · exact hfin x
    have hC'' : ∀ x, capLearn C' a b x ⊆ (pool : Set ℕ) := fun x => by
      simp only [capLearn_apply]; split_ifs
      · exact hC' b
      · exact hC' x
    have hcoll' : collapseCap S₁ s (capLearn C a b) = collapseCap S₁ s (capLearn C' a b) := by
      funext x; simp only [collapseCap, capLearn_apply]; split_ifs
      · exact congrFun hcoll b
      · exact congrFun hcoll x
    exact ih hsub.2 hsk _ _ w hfin' hC'' hcoll'
  | boxplus a ψ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    simp only [satisfies_boxplus, satisfiesBounded_boxplus, Model.updateAdd_eq]
    constructor
    · intro hall S hSne hSpool
      have hfin' : ∀ x, (capAdd C a (S : Set ℕ) x).Finite := fun x => by
        simp only [capAdd_apply]; split_ifs
        · exact (hfin a).union S.finite_toSet
        · exact hfin x
      have hC'' : ∀ x, capAdd C' a (S : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
        simp only [capAdd_apply]; split_ifs
        · exact Set.union_subset (hC' a) (Finset.coe_subset.2 hSpool)
        · exact hC' x
      have hcoll' : collapseCap S₁ s (capAdd C a (S : Set ℕ)) =
          collapseCap S₁ s (capAdd C' a (S : Set ℕ)) := by
        funext x; simp only [collapseCap, capAdd_apply]; split_ifs
        · exact collapseSet_add_eq hs (congrFun hcoll a) rfl
        · exact congrFun hcoll x
      exact (ih hsub.2 hsk _ _ w hfin' hC'' hcoll').1 (hall S hSne)
    · intro hbound S hSne
      let S' : Finset ℕ := (S.filter (· ∈ S₁)) ∪ if (∃ t ∈ S, t ∉ S₁) then {s} else ∅
      have hS'ne : S'.Nonempty := by
        obtain ⟨t, ht⟩ := hSne
        by_cases ht1 : t ∈ S₁
        · exact ⟨t, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, ht1⟩)⟩
        · exact ⟨s, Finset.mem_union_right _ (by simp [show ∃ u ∈ S, u ∉ S₁ from ⟨t, ht, ht1⟩])⟩
      have hS'pool : S' ⊆ pool := by
        intro t ht
        simp only [S', Finset.mem_union, Finset.mem_filter, pool, Finset.mem_insert] at ht ⊢
        rcases ht with ⟨_, ht1⟩ | ht2
        · exact Or.inr (Or.inr ht1)
        · split_ifs at ht2
          · exact Or.inr (Or.inl (Finset.mem_singleton.1 ht2))
          · simp at ht2
      have hfin' : ∀ x, (capAdd C a (S : Set ℕ) x).Finite := fun x => by
        simp only [capAdd_apply]; split_ifs
        · exact (hfin a).union S.finite_toSet
        · exact hfin x
      have hC'' : ∀ x, capAdd C' a (S' : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
        simp only [capAdd_apply]; split_ifs
        · exact Set.union_subset (hC' a) (Finset.coe_subset.2 hS'pool)
        · exact hC' x
      have hcollS : collapseSet S₁ s (S : Set ℕ) = collapseSet S₁ s (S' : Set ℕ) := by
        refine (collapseSet_eq_iff hs).2 ⟨?_, ?_⟩
        · ext t
          simp only [S', Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun ⟨htS, ht1⟩ => ⟨Or.inl ⟨htS, ht1⟩, ht1⟩, fun ⟨h, ht1⟩ => ⟨?_, ht1⟩⟩
          rcases h with ⟨htS, _⟩ | h2
          · exact htS
          · split_ifs at h2
            · exact absurd (Finset.mem_singleton.1 h2 ▸ ht1) hs
            · simp at h2
        · simp only [S', Set.Nonempty, Set.mem_sdiff, Finset.mem_coe, Finset.mem_union,
            Finset.mem_filter]
          constructor
          · rintro ⟨u, huS, hu1⟩
            exact ⟨s, Or.inr (by simp [show ∃ v ∈ S, v ∉ S₁ from ⟨u, huS, hu1⟩]), hs⟩
          · rintro ⟨u, ⟨_, hu1⟩ | h2, hu1'⟩
            · exact absurd hu1 hu1'
            · split_ifs at h2 with hex
              · exact hex
              · simp at h2
      have hcoll' : collapseCap S₁ s (capAdd C a (S : Set ℕ)) =
          collapseCap S₁ s (capAdd C' a (S' : Set ℕ)) := by
        funext x; simp only [collapseCap, capAdd_apply]; split_ifs
        · exact collapseSet_add_eq hs (congrFun hcoll a) hcollS
        · exact congrFun hcoll x
      exact (ih hsub.2 hsk _ _ w hfin' hC'' hcoll').2 (hbound S' hS'ne hS'pool)
  | boxminus a ψ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    obtain ⟨hC_inter, hC_ne⟩ := (collapseSet_eq_iff hs).1 (congrFun hcoll a)
    simp only [satisfies_boxminus, satisfiesBounded_boxminus, Model.updateSub_eq]
    constructor
    · intro hall S hSne hSpool
      classical
      let Cfin : Finset ℕ := (hfin a).toFinset
      obtain ⟨t_out, ht_out⟩ := Infinite.exists_notMem_finset (S₁ ∪ Cfin)
      have ht_out1 : t_out ∉ S₁ := fun h => ht_out (Finset.mem_union_left _ h)
      have ht_outC : t_out ∉ C a :=
        fun h => ht_out (Finset.mem_union_right _ ((hfin a).mem_toFinset.2 h))
      let S_orig : Finset ℕ := insert t_out
        ((S.filter (· ∈ S₁)) ∪ if ((C' a \ (S : Set ℕ)) \ (S₁ : Set ℕ)).Nonempty then ∅
          else Cfin.filter (· ∉ S₁))
      have hSo_ne : S_orig.Nonempty := Finset.insert_nonempty _ _
      have hfin' : ∀ x, (capSub C a (S_orig : Set ℕ) x).Finite := fun x => by
        simp only [capSub_apply]; split_ifs
        · exact (hfin a).sdiff
        · exact hfin x
      have hC'' : ∀ x, capSub C' a (S : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
        simp only [capSub_apply]; split_ifs
        · exact Set.sdiff_subset.trans (hC' a)
        · exact hC' x
      have hcoll' : collapseCap S₁ s (capSub C a (S_orig : Set ℕ)) =
          collapseCap S₁ s (capSub C' a (S : Set ℕ)) := by
        funext x; simp only [collapseCap, capSub_apply]; split_ifs
        · refine (collapseSet_eq_iff hs).2 ⟨?_, ?_⟩
          · ext t
            have ht := Set.ext_iff.1 hC_inter t
            simp only [S_orig, Set.mem_inter_iff, Set.mem_sdiff, Finset.mem_coe,
              Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at ht ⊢
            constructor
            · rintro ⟨⟨htC, hno⟩, ht1⟩
              refine ⟨⟨(ht.1 ⟨htC, ht1⟩).1, fun htS => hno (Or.inr (Or.inl ⟨htS, ht1⟩))⟩, ht1⟩
            · rintro ⟨⟨htC', htS⟩, ht1⟩
              refine ⟨⟨(ht.2 ⟨htC', ht1⟩).1, ?_⟩, ht1⟩
              rintro (rfl | ⟨h, _⟩ | h)
              · exact ht_out1 ht1
              · exact htS h
              · split_ifs at h
                · simp at h
                · exact (Finset.mem_filter.1 h).2 ht1
          · constructor
            · rintro ⟨u, ⟨huC, hno⟩, hu1⟩
              by_contra hnot
              refine hno ?_
              simp only [S_orig, hnot, ↓reduceIte, Finset.mem_coe, Finset.mem_insert,
                Finset.mem_union, Finset.mem_filter]
              exact Or.inr (Or.inr ⟨(hfin a).mem_toFinset.2 huC, hu1⟩)
            · intro hne'
              have hneC' : (C' a \ (S₁ : Set ℕ)).Nonempty := by
                obtain ⟨u, ⟨huC', _⟩, hu1⟩ := hne'; exact ⟨u, huC', hu1⟩
              obtain ⟨u, huC, hu1⟩ := hC_ne.2 hneC'
              refine ⟨u, ⟨huC, ?_⟩, hu1⟩
              simp only [S_orig, hne', ↓reduceIte, Finset.union_empty, Finset.mem_coe,
                Finset.mem_insert, Finset.mem_filter, not_or]
              exact ⟨fun h => ht_outC (h ▸ huC), fun h => hu1 h.2⟩
        · exact congrFun hcoll x
      exact (ih hsub.2 hsk _ _ w hfin' hC'' hcoll').1 (hall S_orig hSo_ne)
    · intro hbound S hSne
      classical
      let fresh : ℕ := if s ∈ C' a then s' else s
      let S' : Finset ℕ := (S.filter (· ∈ S₁)) ∪
        if ((C a \ (S : Set ℕ)) \ (S₁ : Set ℕ)).Nonempty then {fresh} else {s, s'}
      have hS'ne : S'.Nonempty := by
        refine Finset.Nonempty.inr ?_
        split_ifs
        · exact Finset.singleton_nonempty _
        · exact Finset.insert_nonempty _ _
      have hS'pool : S' ⊆ pool := by
        intro t ht
        simp only [S', pool, Finset.mem_union, Finset.mem_filter, Finset.mem_insert] at ht ⊢
        rcases ht with ⟨_, ht1⟩ | ht2
        · exact Or.inr (Or.inr ht1)
        · split_ifs at ht2
          · have hfr : fresh = s ∨ fresh = s' := by
              unfold fresh; split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
            rcases Finset.mem_singleton.1 ht2 ▸ hfr with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
            rcases ht2 with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
      have hfin' : ∀ x, (capSub C a (S : Set ℕ) x).Finite := fun x => by
        simp only [capSub_apply]; split_ifs
        · exact (hfin a).sdiff
        · exact hfin x
      have hC'' : ∀ x, capSub C' a (S' : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
        simp only [capSub_apply]; split_ifs
        · exact Set.sdiff_subset.trans (hC' a)
        · exact hC' x
      have hcoll' : collapseCap S₁ s (capSub C a (S : Set ℕ)) =
          collapseCap S₁ s (capSub C' a (S' : Set ℕ)) := by
        funext x; simp only [collapseCap, capSub_apply]; split_ifs
        · refine (collapseSet_eq_iff hs).2 ⟨?_, ?_⟩
          · ext t
            have ht := Set.ext_iff.1 hC_inter t
            simp only [S', Set.mem_inter_iff, Set.mem_sdiff, Finset.mem_coe,
              Finset.mem_union, Finset.mem_filter] at ht ⊢
            constructor
            · rintro ⟨⟨htC, htS⟩, ht1⟩
              refine ⟨⟨(ht.1 ⟨htC, ht1⟩).1, ?_⟩, ht1⟩
              rintro (⟨h, _⟩ | h)
              · exact htS h
              · split_ifs at h
                · have hfr : fresh = s ∨ fresh = s' := by
                    unfold fresh; split_ifs <;> simp
                  rcases Finset.mem_singleton.1 h ▸ hfr with rfl | rfl
                  · exact hs ht1
                  · exact hs' ht1
                · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                  rcases h with rfl | rfl
                  · exact hs ht1
                  · exact hs' ht1
            · rintro ⟨⟨htC', hno⟩, ht1⟩
              exact ⟨⟨(ht.2 ⟨htC', ht1⟩).1, fun htS => hno (Or.inl ⟨htS, ht1⟩)⟩, ht1⟩
          · constructor
            · intro hne
              have hneC : (C a \ (S₁ : Set ℕ)).Nonempty := by
                obtain ⟨u, ⟨huC, _⟩, hu1⟩ := hne; exact ⟨u, huC, hu1⟩
              obtain ⟨u, huC', hu1⟩ := hC_ne.1 hneC
              have hu_ss' : u = s ∨ u = s' := by
                have hup := hC' a huC'
                simp only [Finset.mem_coe, Finset.mem_insert] at hup
                rcases hup with rfl | rfl | h
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact absurd h hu1
              by_cases hsC' : s ∈ C' a
              · refine ⟨s, ⟨hsC', ?_⟩, hs⟩
                simp only [S', hne, ↓reduceIte, fresh, hsC', Finset.mem_coe, Finset.mem_union,
                  Finset.mem_filter, Finset.mem_singleton, not_or]
                exact ⟨fun h => hs h.2, hss'⟩
              · have hs'C' : s' ∈ C' a := by
                  rcases hu_ss' with rfl | rfl
                  · exact absurd huC' hsC'
                  · exact huC'
                refine ⟨s', ⟨hs'C', ?_⟩, hs'⟩
                simp only [S', hne, ↓reduceIte, fresh, hsC', Finset.mem_coe, Finset.mem_union,
                  Finset.mem_filter, Finset.mem_singleton, not_or]
                exact ⟨fun h => hs' h.2, hss'.symm⟩
            · rintro ⟨u, ⟨huC', hno⟩, hu1⟩
              by_contra hnot
              refine hno ?_
              simp only [S', hnot, ↓reduceIte, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              have hup := hC' a huC'
              simp only [Finset.mem_coe, Finset.mem_insert] at hup
              rcases hup with rfl | rfl | h
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
              · exact absurd h hu1
        · exact congrFun hcoll x
      exact (ih hsub.2 hsk _ _ w hfin' hC'' hcoll').2 (hbound S' hS'ne hS'pool)
  | box a ψ ih =>
    intro hsub hsk C C' w hfin hC' hcoll
    simp only [satisfies_box, satisfiesBounded_box, Model.updateAssign_eq]
    constructor
    · intro hall S hSne hSpool
      have hfin' : ∀ x, (capAssign C a (S : Set ℕ) x).Finite := fun x => by
        simp only [capAssign_apply]; split_ifs
        · exact S.finite_toSet
        · exact hfin x
      have hC'' : ∀ x, capAssign C' a (S : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
        simp only [capAssign_apply]; split_ifs
        · exact Finset.coe_subset.2 hSpool
        · exact hC' x
      have hcoll' : collapseCap S₁ s (capAssign C a (S : Set ℕ)) =
          collapseCap S₁ s (capAssign C' a (S : Set ℕ)) := by
        funext x; simp only [collapseCap, capAssign_apply]; split_ifs
        · rfl
        · exact congrFun hcoll x
      exact (ih hsub.2 hsk _ _ w hfin' hC'' hcoll').1 (hall S hSne)
    · intro hbound S hSne
      let S' : Finset ℕ := (S.filter (· ∈ S₁)) ∪ if (∃ t ∈ S, t ∉ S₁) then {s} else ∅
      have hS'ne : S'.Nonempty := by
        obtain ⟨t, ht⟩ := hSne
        by_cases ht1 : t ∈ S₁
        · exact ⟨t, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, ht1⟩)⟩
        · exact ⟨s, Finset.mem_union_right _ (by simp [show ∃ u ∈ S, u ∉ S₁ from ⟨t, ht, ht1⟩])⟩
      have hS'pool : S' ⊆ pool := by
        intro t ht
        simp only [S', pool, Finset.mem_union, Finset.mem_filter, Finset.mem_insert] at ht ⊢
        rcases ht with ⟨_, ht1⟩ | ht2
        · exact Or.inr (Or.inr ht1)
        · split_ifs at ht2
          · exact Or.inr (Or.inl (Finset.mem_singleton.1 ht2))
          · simp at ht2
      have hfin' : ∀ x, (capAssign C a (S : Set ℕ) x).Finite := fun x => by
        simp only [capAssign_apply]; split_ifs
        · exact S.finite_toSet
        · exact hfin x
      have hC'' : ∀ x, capAssign C' a (S' : Set ℕ) x ⊆ (pool : Set ℕ) := fun x => by
        simp only [capAssign_apply]; split_ifs
        · exact Finset.coe_subset.2 hS'pool
        · exact hC' x
      have hcoll' : collapseCap S₁ s (capAssign C a (S : Set ℕ)) =
          collapseCap S₁ s (capAssign C' a (S' : Set ℕ)) := by
        funext x; simp only [collapseCap, capAssign_apply]; split_ifs
        · refine (collapseSet_eq_iff hs).2 ⟨?_, ?_⟩
          · ext t
            simp only [S', Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun ⟨htS, ht1⟩ => ⟨Or.inl ⟨htS, ht1⟩, ht1⟩, fun ⟨h, ht1⟩ => ⟨?_, ht1⟩⟩
            rcases h with ⟨htS, _⟩ | h2
            · exact htS
            · split_ifs at h2
              · exact absurd (Finset.mem_singleton.1 h2 ▸ ht1) hs
              · simp at h2
          · simp only [S', Set.Nonempty, Set.mem_sdiff, Finset.mem_coe, Finset.mem_union,
              Finset.mem_filter]
            constructor
            · rintro ⟨u, huS, hu1⟩
              exact ⟨s, Or.inr (by simp [show ∃ v ∈ S, v ∉ S₁ from ⟨u, huS, hu1⟩]), hs⟩
            · rintro ⟨u, ⟨_, hu1⟩ | h2, hu1'⟩
              · exact absurd hu1 hu1'
              · split_ifs at h2 with hex
                · exact hex
                · simp at h2
        · exact congrFun hcoll x
      exact (ih hsub.2 hsk _ _ w hfin' hC'' hcoll').2 (hbound S' hS'ne hS'pool)

/-- **Exact 2-fresh-skill pool theorem for all `F`-free formulas**: for any model whose edges and
initial capabilities lie in `S₁`, and any `F`-free formula `φ` whose explicit update skills lie in
`S₁`, `Satisfies` agrees with `SatisfiesBounded (S₁ ∪ {s, s'})` for any fresh `s, s' ∉ S₁` with
`s ≠ s'`. -/
theorem satisfies_iff_bounded_fFree {World : Type*}
    {M : Model World ℕ ℕ ℕ} {S₁ : Finset ℕ} {s s' : ℕ}
    (hs : s ∉ S₁) (hs' : s' ∉ S₁) (hss' : s ≠ s')
    (hE : ∀ w u, M.edge w u ⊆ (S₁ : Set ℕ))
    (φ : Formula ℕ ℕ ℕ) (hsub : φ.InSublanguage fFreeOps)
    (hsk : ∀ t, φ.skillOccurs t → t ∈ S₁)
    (C : ℕ → Set ℕ) (w : World) (hC : ∀ a, C a ⊆ (S₁ : Set ℕ)) :
    Satisfies { M with cap := C } w φ ↔
      SatisfiesBounded (insert s' (insert s S₁)) { M with cap := C } w φ :=
  satisfies_iff_bounded_fFree_aux hs hs' hss' hE φ hsub hsk C C w
    (fun a => S₁.finite_toSet.subset (hC a))
    (fun a _ ht => Finset.mem_coe.2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hC a ht))))
    rfl

/-- **Exact 2-fresh-skill pool theorem for all `⊞`/`□`-free formulas (including `F_G`)**:
since no operator can add skills outside `S₁`, `C(a) ⊆ S₁` is preserved and `Satisfies` agrees
with `SatisfiesBounded (insert s' (insert s S₁))` for any fresh `s, s' ∉ S₁`. -/
theorem satisfies_iff_bounded_boxminusOnly {World : Type*}
    {M : Model World ℕ ℕ ℕ} {S₁ : Finset ℕ} {s s' : ℕ} (hs' : s' ∉ S₁) :
    ∀ (φ : Formula ℕ ℕ ℕ), φ.InSublanguage boxminusOnlyOps →
      (∀ t, φ.skillOccurs t → t ∈ S₁) →
      ∀ (C : ℕ → Set ℕ) (w : World),
        (∀ a, C a ⊆ (S₁ : Set ℕ)) →
        (Satisfies { M with cap := C } w φ ↔
          SatisfiesBounded (insert s' (insert s S₁)) { M with cap := C } w φ) := by
  intro φ
  induction φ with
  | atom _ => intro _ _ _ _ _; rfl
  | neg _ ih => intro hsub hsk C w hC; exact not_congr (ih hsub hsk C w hC)
  | imp _ _ ih₁ ih₂ =>
    intro hsub hsk C w hC
    exact imp_congr (ih₁ hsub.1 (fun t ht => hsk t (Or.inl ht)) C w hC)
      (ih₂ hsub.2 (fun t ht => hsk t (Or.inr ht)) C w hC)
  | know _ _ ih =>
    intro hsub hsk C w hC
    exact forall_congr' fun u => imp_congr_right fun _ => ih hsub hsk C u hC
  | common _ _ _ ih =>
    intro hsub hsk C w hC
    exact forall_congr' fun u => imp_congr_right fun _ => ih hsub.2 hsk C u hC
  | distrib _ _ _ ih =>
    intro hsub hsk C w hC
    exact forall_congr' fun u => imp_congr_right fun _ => ih hsub.2 hsk C u hC
  | everybody _ _ _ ih =>
    intro hsub hsk C w hC
    exact forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun u =>
      imp_congr_right fun _ => ih hsub.2 hsk C u hC
  | field _ _ _ ih =>
    intro hsub hsk C w hC
    exact forall_congr' fun u => imp_congr_right fun _ => ih hsub.2 hsk C u hC
  | upskill S _ a _ ih =>
    intro hsub hsk C w hC
    have hC' : ∀ x, capAdd C a (S : Set ℕ) x ⊆ (S₁ : Set ℕ) := fun x => by
      simp only [capAdd_apply]; split_ifs
      · exact Set.union_subset (hC a) (Finset.coe_subset.2 fun t ht => hsk t (Or.inl ht))
      · exact hC x
    exact ih hsub.2 (fun t ht => hsk t (Or.inr ht)) _ w hC'
  | downskill S _ a _ ih =>
    intro hsub hsk C w hC
    have hC' : ∀ x, capSub C a (S : Set ℕ) x ⊆ (S₁ : Set ℕ) := fun x => by
      simp only [capSub_apply]; split_ifs
      · exact Set.sdiff_subset.trans (hC a)
      · exact hC x
    exact ih hsub.2 (fun t ht => hsk t (Or.inr ht)) _ w hC'
  | reskill S _ a _ ih =>
    intro hsub hsk C w hC
    have hC' : ∀ x, capAssign C a (S : Set ℕ) x ⊆ (S₁ : Set ℕ) := fun x => by
      simp only [capAssign_apply]; split_ifs
      · exact Finset.coe_subset.2 fun t ht => hsk t (Or.inl ht)
      · exact hC x
    exact ih hsub.2 (fun t ht => hsk t (Or.inr ht)) _ w hC'
  | learn b a _ ih =>
    intro hsub hsk C w hC
    have hC' : ∀ x, capLearn C a b x ⊆ (S₁ : Set ℕ) := fun x => by
      simp only [capLearn_apply]; split_ifs
      · exact hC b
      · exact hC x
    exact ih hsub.2 hsk _ w hC'
  | boxplus _ _ _ =>
    intro hsub; exact False.elim (by simp [Formula.inSublanguage_boxplus, boxminusOnlyOps] at hsub)
  | box _ _ _ =>
    intro hsub; exact False.elim (by simp [Formula.inSublanguage_box, boxminusOnlyOps] at hsub)
  | boxminus a ψ ih =>
    intro hsub hsk C w hC
    simp only [satisfies_boxminus, satisfiesBounded_boxminus, Model.updateSub_eq]
    constructor
    · intro hall S hSne _
      have hC' : ∀ x, capSub C a (S : Set ℕ) x ⊆ (S₁ : Set ℕ) := fun x => by
        simp only [capSub_apply]; split_ifs
        · exact Set.sdiff_subset.trans (hC a)
        · exact hC x
      exact (ih hsub.2 hsk _ w hC').1 (hall S hSne)
    · intro hbound S hSne
      let S' : Finset ℕ := insert s' (S.filter (· ∈ S₁))
      have hS'ne : S'.Nonempty := Finset.insert_nonempty _ _
      have hS'pool : S' ⊆ insert s' (insert s S₁) := by
        intro t ht
        simp only [S', Finset.mem_insert, Finset.mem_filter] at ht ⊢
        rcases ht with rfl | ⟨_, ht1⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht1)
      have hcap : capSub C a (S : Set ℕ) = capSub C a (S' : Set ℕ) := by
        funext x; simp only [capSub_apply]; split_ifs
        · ext t; simp only [S', Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter]
          refine ⟨fun ⟨htC, htS⟩ => ⟨htC, fun h => ?_⟩,
            fun ⟨htC, hno⟩ => ⟨htC, fun htS => hno (Or.inr ⟨htS, hC a htC⟩)⟩⟩
          rcases h with rfl | ⟨h, _⟩
          · exact hs' (hC a htC)
          · exact htS h
        · rfl
      have hC' : ∀ x, capSub C a (S' : Set ℕ) x ⊆ (S₁ : Set ℕ) := fun x => by
        simp only [capSub_apply]; split_ifs
        · exact Set.sdiff_subset.trans (hC a)
        · exact hC x
      rw [hcap]
      exact (ih hsub.2 hsk _ w hC').2 (hbound S' hS'ne hS'pool)

end Papers.arxiv_2410_22763
