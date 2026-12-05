module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2410_00214.Defs

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Pair Counts and Intersection Estimates

Combinatorial pair partitions, exact cardinalities, and agreement-set upper bounds for
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`):
1. Embedding pairs `embedPairSet`, `embedPairAgreeSet`, partitions, `card_embedPairSet`, and
   `card_biUnion_embedPairAgreeSet_le`.
2. Partial injection cardinality `card_partialInj` and `card_partialInj_real`.
3. Partial injection pairs `partialIsoPairSet` (`\mathscr{H}_{d,r}`) and
   `partialIsoPairAgreeSet` (`\mathscr{H}_{d,r,\ell}`), swap symmetry, `card_partialIsoPairSet`,
   `card_biUnion_partialIsoPairAgreeSet_le`, and `card_partialIsoPairAgreeSet_le`.

## Main declarations

- `embedPairSet`, `embedPairAgreeSet`, `card_embedPairSet`, `card_biUnion_embedPairAgreeSet_le`,
  `card_biUnion_embedPairAgreeSet_zero_eq`, `card_partialInj`, `card_partialInj_real`.
- `partialIsoPairSet`, `partialIsoPairAgreeSet`, `partialIsoPairSet_eq_empty_of_gt`,
  `card_partialIsoPairSet`, `card_biUnion_partialIsoPairAgreeSet_le`,
  `card_partialIsoPairAgreeSet_le`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{Hrdef,Hrldef,cardHr,cardHrl}`: `embedPairSet`,
  `embedPairAgreeSet`, `card_embedPairSet`, `card_biUnion_embedPairAgreeSet_le`,
  `card_biUnion_embedPairAgreeSet_zero_eq`.
- `isomphasetr_arxivV2.tex` `\label{JJsize}`: `card_partialInj`, `card_partialInj_real`.
- `isomphasetr_arxivV2.tex` `\label{CARD1lem,CARD1eq,CARD2lem,CARD2eq}`:
  `card_partialIsoPairSet`, `card_biUnion_partialIsoPairAgreeSet_le`,
  `card_partialIsoPairAgreeSet_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open scoped Finset Nat

/-! ### 1. Embedding pairs (`\mathscr{H}_r` and `\mathscr{H}_{r,\ell}`) -/

section EmbedPairs

/-- Embedding pairs `(f, g)` whose images intersect in `r` vertices (`\mathscr{H}_r`). -/
noncomputable def embedPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq V]
    (r : ℕ) : Finset ((U ↪ V) × (U ↪ V)) := by
  classical
  exact Finset.univ.filter fun p ↦ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = r

/-- Membership criterion for `embedPairSet`. -/
@[simp]
theorem mem_embedPairSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {r : ℕ} {p : (U ↪ V) × (U ↪ V)} :
    p ∈ embedPairSet U V r ↔ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = r := by
  classical
  unfold embedPairSet; simp

/-- Pairs `(f, g) ∈ \mathscr{H}_r` agreeing on `l` vertices (`\mathscr{H}_{r,\ell}`). -/
noncomputable def embedPairAgreeSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq V]
    (r l : ℕ) : Finset ((U ↪ V) × (U ↪ V)) := by
  classical
  exact (embedPairSet U V r).filter fun p ↦ (Finset.univ.filter fun u ↦ p.1 u = p.2 u).card = l

/-- Membership criterion for `embedPairAgreeSet`. -/
@[simp]
theorem mem_embedPairAgreeSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {r l : ℕ} {p : (U ↪ V) × (U ↪ V)} :
    p ∈ embedPairAgreeSet U V r l ↔
      p ∈ embedPairSet U V r ∧ (Finset.univ.filter fun u ↦ p.1 u = p.2 u).card = l := by
  classical
  unfold embedPairAgreeSet; simp

private theorem card_agree_le_card_inter_image {U V : Type*} [Fintype U] [DecidableEq V]
    (f g : U ↪ V) :
    (Finset.univ.filter fun u ↦ f u = g u).card ≤
      (Finset.univ.image f ∩ Finset.univ.image g).card := by
  refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
  have hu' : f u = g u := (Finset.mem_filter.mp hu).2
  exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem f (Finset.mem_univ u),
     hu' ▸ Finset.mem_image_of_mem g (Finset.mem_univ u)⟩)

private lemma card_filter_mem_eq_card_inter_image {U V : Type*} [Fintype U] [DecidableEq V]
    (R : Finset V) (g : U ↪ V) :
    (Finset.univ.filter fun u ↦ g u ∈ R).card = (R ∩ Finset.univ.image g).card :=
  Finset.card_bij (fun u _ ↦ g u)
    (fun u hu ↦ Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hu).2, Finset.mem_image_of_mem g (Finset.mem_univ u)⟩)
    (fun _ _ _ _ h ↦ g.injective h)
    (fun _ hv ↦ by
      rcases Finset.mem_inter.mp hv with ⟨hvR, hvim⟩
      rcases Finset.mem_image.mp hvim with ⟨u, _, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvR⟩, rfl⟩)

/-- Distinct values of `r` yield disjoint `embedPairSet` classes. -/
theorem pairwiseDisjoint_embedPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq V] :
    (Set.univ : Set ℕ).PairwiseDisjoint (embedPairSet U V) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne ((mem_embedPairSet.mp hp₁).symm.trans (mem_embedPairSet.mp hp₂))

/-- The classes `embedPairSet U V r` (`0 ≤ r ≤ |U|`) partition `(U ↪ V) × (U ↪ V)`. -/
theorem biUnion_embedPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq V] :
    (Finset.Icc 0 (Fintype.card U)).biUnion (embedPairSet U V) = Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, mem_embedPairSet,
    Finset.mem_univ, iff_true]
  exact ⟨_, (Finset.card_le_card Finset.inter_subset_left).trans_eq
    (by rw [Finset.card_image_of_injective _ p.1.injective, Finset.card_univ]), rfl⟩

/-- Distinct values of `l` yield disjoint `embedPairAgreeSet` classes. -/
theorem pairwiseDisjoint_embedPairAgreeSet (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq V] (r : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (embedPairAgreeSet U V r) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne ((mem_embedPairAgreeSet.mp hp₁).2.symm.trans (mem_embedPairAgreeSet.mp hp₂).2)

/-- The classes `embedPairAgreeSet U V r l` (`0 ≤ l ≤ r`) partition `embedPairSet U V r`. -/
theorem biUnion_embedPairAgreeSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq V] (r : ℕ) :
    (Finset.Icc 0 r).biUnion (embedPairAgreeSet U V r) = embedPairSet U V r := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, mem_embedPairAgreeSet]
  exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦
    ⟨_, (card_agree_le_card_inter_image p.1 p.2).trans_eq (mem_embedPairSet.mp hp), hp, rfl⟩⟩

private lemma multinomial_three_eq_choose_mul {l r m : ℕ} (hlr : l ≤ r) (hrm : r ≤ m) :
    Nat.multinomial Finset.univ ![l, r - l, m - r] = m.choose l * (m - l).choose (r - l) := by
  have hspec := Nat.multinomial_spec Finset.univ ![l, r - l, m - r]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hspec
  rw [show l + (r - l) + (m - r) = m by omega] at hspec
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < l ! * (r - l)! * (m - r)!)
  rw [hspec]; symm
  have h2 := Nat.choose_mul_factorial_mul_factorial (show r - l ≤ m - l by omega)
  rw [show (m - l) - (r - l) = m - r by omega] at h2
  calc l ! * (r - l)! * (m - r)! * (m.choose l * (m - l).choose (r - l))
      = m.choose l * l ! * ((m - l).choose (r - l) * (r - l)! * (m - r)!) := by ring
    _ = m.choose l * l ! * (m - l)! := by rw [h2]
    _ = m ! := Nat.choose_mul_factorial_mul_factorial (by omega)

/-- Exact cardinality of `embedPairSet U V r`. -/
theorem card_embedPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq V] (r : ℕ) :
    (embedPairSet U V r).card =
      (Fintype.card V).descFactorial (Fintype.card U) * (Fintype.card U).choose r *
        (Fintype.card U).descFactorial r *
        (Fintype.card V - Fintype.card U).descFactorial (Fintype.card U - r) := by
  classical
  have hsplit : (embedPairSet U V r).card =
      ∑ f : U ↪ V, #{g : U ↪ V | (Finset.univ.image f ∩ Finset.univ.image g).card = r} := by
    unfold embedPairSet; rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  rw [hsplit]
  have hfib : ∀ f : U ↪ V, #{g : U ↪ V | (Finset.univ.image f ∩ Finset.univ.image g).card = r} =
      (Fintype.card U).choose r * (Fintype.card U).descFactorial r *
        (Fintype.card V - Fintype.card U).descFactorial (Fintype.card U - r) := fun f ↦ by
    let R : Finset V := Finset.univ.image f
    have hR : R.card = Fintype.card U := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    have hRc : Rᶜ.card = Fintype.card V - Fintype.card U := by rw [Finset.card_compl, hR]
    let Sf : Finset (U ↪ V) := Finset.univ.filter fun g ↦ (R ∩ Finset.univ.image g).card = r
    let toDom : (U ↪ V) → Finset U := fun g ↦ Finset.univ.filter fun u ↦ g u ∈ R
    let T : Finset (Finset U) := (Finset.univ : Finset U).powersetCard r
    have hmap : ∀ g ∈ Sf, toDom g ∈ T := fun g hg ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,
       (card_filter_mem_eq_card_inter_image R g).trans (Finset.mem_filter.mp hg).2⟩
    change Sf.card = _; rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hterm : ∀ U₁ ∈ T, #{g ∈ Sf | toDom g = U₁} = (Fintype.card U).descFactorial r *
        (Fintype.card V - Fintype.card U).descFactorial (Fintype.card U - r) := fun U₁ hU₁ ↦ by
      have hU₁card : U₁.card = r := (Finset.mem_powersetCard.mp hU₁).2
      let eqv : {g : U ↪ V // g ∈ Sf ∧ toDom g = U₁} ≃
          (U₁ ↪ R) × ((U₁ᶜ : Finset U) ↪ (Rᶜ : Finset V)) :=
        { toFun := fun g ↦
            (⟨fun u ↦ ⟨g.1 u.1, by
                have hu : u.1 ∈ toDom g.1 := by rw [g.2.2]; exact u.2
                exact (Finset.mem_filter.mp hu).2⟩,
              fun _ _ h ↦ Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩,
             ⟨fun u ↦ ⟨g.1 u.1, Finset.mem_compl.mpr <| by
                have hu : u.1 ∉ toDom g.1 := by rw [g.2.2]; exact Finset.mem_compl.mp u.2
                simpa [toDom] using hu⟩,
              fun _ _ h ↦ Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩)
          invFun := fun ⟨g₁, g₂⟩ ↦
            let gFun : U → V := fun u ↦
              if hu : u ∈ U₁ then (g₁ ⟨u, hu⟩).1 else (g₂ ⟨u, Finset.mem_compl.mpr hu⟩).1
            let gEmb : U ↪ V := ⟨gFun, fun u₁ u₂ heq ↦ by
              by_cases h₁ : u₁ ∈ U₁ <;> by_cases h₂ : u₂ ∈ U₁ <;>
                simp only [gFun, h₁, ↓reduceDIte, h₂] at heq
              · exact congrArg Subtype.val (g₁.injective (Subtype.ext heq))
              · exact False.elim ((Finset.mem_compl.mp (g₂ _).2) (heq ▸ (g₁ _).2))
              · exact False.elim ((Finset.mem_compl.mp (g₂ _).2) (heq.symm ▸ (g₁ _).2))
              · exact congrArg Subtype.val (g₂.injective (Subtype.ext heq))⟩
            have hdom : toDom gEmb = U₁ := by
              ext u; simp only [toDom, Finset.mem_filter, Finset.mem_univ, true_and]
              change gFun u ∈ R ↔ u ∈ U₁
              by_cases hu : u ∈ U₁
              · simp only [gFun, hu, ↓reduceDIte, iff_true]; exact (g₁ ⟨u, hu⟩).2
              · simp only [gFun, hu, ↓reduceDIte, iff_false]
                exact Finset.mem_compl.mp (g₂ ⟨u, Finset.mem_compl.mpr hu⟩).2
            ⟨gEmb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← card_filter_mem_eq_card_inter_image]
              change (toDom gEmb).card = r; rw [hdom, hU₁card]⟩, hdom⟩
          left_inv := fun ⟨g, _⟩ ↦ Subtype.ext <| by
            ext u; change (if _ : u ∈ U₁ then g u else g u) = g u; split_ifs <;> rfl
          right_inv := fun ⟨g₁, g₂⟩ ↦ by
            ext u
            · change (if hu : u.1 ∈ U₁ then (g₁ ⟨u.1, hu⟩).1 else _) = (g₁ u).1; simp [u.2]
            · change (if hu : u.1 ∈ U₁ then _ else (g₂ ⟨u.1, Finset.mem_compl.mpr hu⟩).1) = (g₂ u).1
              simp [Finset.mem_compl.mp u.2] }
      have hcard : #{g ∈ Sf | toDom g = U₁} = Fintype.card {g : U ↪ V // g ∈ Sf ∧ toDom g = U₁} :=
        (Finset.card_bij (fun g hg ↦ (⟨g, Finset.mem_filter.mp hg⟩ : {g // g ∈ Sf ∧ toDom g = U₁}))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun g _ ↦ ⟨g.1, Finset.mem_filter.mpr g.2, rfl⟩)).trans Finset.card_univ
      rw [hcard, Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_embedding_eq,
        Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
        Fintype.card_coe, hR, hRc, hU₁card, Finset.card_compl, hU₁card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    simp [T, Finset.card_powersetCard, mul_assoc]
  rw [Finset.sum_congr rfl (fun f _ ↦ hfib f), Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, smul_eq_mul]; ring

/-- Upper bound on `|\bigcup_{k=\ell}^r \mathscr{H}_{r,k}|`. -/
theorem card_biUnion_embedPairAgreeSet_le (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq V] {l r : ℕ} (hlr : l ≤ r) (hrm : r ≤ Fintype.card U) :
    ((Finset.Icc l r).biUnion (embedPairAgreeSet U V r)).card ≤
      (Fintype.card V).descFactorial (Fintype.card U) *
        Nat.multinomial Finset.univ ![l, r - l, Fintype.card U - r] *
        (Fintype.card U - l).descFactorial (r - l) *
        (Fintype.card V - Fintype.card U).descFactorial (Fintype.card U - r) := by
  classical
  let m := Fintype.card U; let n := Fintype.card V
  let S : Finset ((U ↪ V) × (U ↪ V)) := (Finset.Icc l r).biUnion (embedPairAgreeSet U V r)
  have hS_eq : S = Finset.univ.filter fun p : (U ↪ V) × (U ↪ V) ↦
      (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = r ∧
        l ≤ (Finset.univ.filter fun u ↦ p.1 u = p.2 u).card := by
    ext p
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, mem_embedPairAgreeSet, mem_embedPairSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨hlk, _⟩, hrp, hkp⟩ ↦ ⟨hrp, hkp ▸ hlk⟩, fun ⟨hrp, hl⟩ ↦
      ⟨_, ⟨hl, (card_agree_le_card_inter_image p.1 p.2).trans_eq hrp⟩, hrp, rfl⟩⟩
  change S.card ≤ n.descFactorial m * Nat.multinomial Finset.univ ![l, r - l, m - r] *
    (m - l).descFactorial (r - l) * (n - m).descFactorial (m - r)
  rw [hS_eq, Finset.card_filter, Fintype.sum_prod_type]
  have hfib : ∀ f : U ↪ V,
      #{g : U ↪ V | (Finset.univ.image f ∩ Finset.univ.image g).card = r ∧
        l ≤ (Finset.univ.filter fun u ↦ f u = g u).card} ≤
        Nat.multinomial Finset.univ ![l, r - l, m - r] * (m - l).descFactorial (r - l) *
          (n - m).descFactorial (m - r) := fun f ↦ by
    let R : Finset V := Finset.univ.image f
    have hR : R.card = m := by rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    have hRc : Rᶜ.card = n - m := by rw [Finset.card_compl, hR]
    let Sf : Finset (U ↪ V) := Finset.univ.filter fun g ↦
      (R ∩ Finset.univ.image g).card = r ∧ l ≤ (Finset.univ.filter fun u ↦ f u = g u).card
    let Idx := Σ (U₁ : (Finset.univ : Finset U).powersetCard l),
      (U₁.1ᶜ : Finset U).powersetCard (r - l)
    let Fib : Idx → Type _ := fun ⟨U₁, U₂⟩ ↦
      (U₂.1 ↪ (R \ U₁.1.image f : Finset V)) ×
        (((U₁.1 ∪ U₂.1)ᶜ : Finset U) ↪ (Rᶜ : Finset V))
    let assemble : (Σ idx : Idx, Fib idx) → (U ↪ V) := fun ⟨⟨U₁, U₂⟩, (g₂, g₃)⟩ ↦
      ⟨fun u ↦ if h₁ : u ∈ U₁.1 then f u else if h₂ : u ∈ U₂.1 then (g₂ ⟨u, h₂⟩).1
        else (g₃ ⟨u, Finset.mem_compl.mpr (by simp [h₁, h₂])⟩).1, fun u₁ u₂ heq ↦ by
        dsimp only at heq
        by_cases h₁ : u₁ ∈ U₁.1 <;> by_cases h₁' : u₂ ∈ U₁.1
        · simp only [h₁, ↓reduceDIte, h₁'] at heq; exact f.injective heq
        · simp only [h₁, ↓reduceDIte, h₁'] at heq
          have hm₁ : f u₁ ∈ U₁.1.image f := Finset.mem_image_of_mem f h₁
          by_cases h₂' : u₂ ∈ U₂.1 <;> simp only [h₂', ↓reduceDIte] at heq
          · exact False.elim ((Finset.mem_sdiff.mp (g₂ ⟨u₂, h₂'⟩).2).2 (heq ▸ hm₁))
          · exact False.elim ((Finset.mem_compl.mp (g₃ _).2)
              (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ u₁)))
        · simp only [h₁, ↓reduceDIte, h₁'] at heq
          have hm₁ : f u₂ ∈ U₁.1.image f := Finset.mem_image_of_mem f h₁'
          by_cases h₂ : u₁ ∈ U₂.1 <;> simp only [h₂, ↓reduceDIte] at heq
          · exact False.elim ((Finset.mem_sdiff.mp (g₂ ⟨u₁, h₂⟩).2).2 (heq.symm ▸ hm₁))
          · exact False.elim ((Finset.mem_compl.mp (g₃ _).2)
              (heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ u₂)))
        · simp only [h₁, ↓reduceDIte, h₁'] at heq
          by_cases h₂ : u₁ ∈ U₂.1 <;> by_cases h₂' : u₂ ∈ U₂.1 <;>
            simp only [h₂, ↓reduceDIte, h₂'] at heq
          · exact congrArg Subtype.val (g₂.injective (Subtype.ext heq))
          · exact False.elim ((Finset.mem_compl.mp (g₃ _).2)
              (heq ▸ (Finset.mem_sdiff.mp (g₂ ⟨u₁, h₂⟩).2).1))
          · exact False.elim ((Finset.mem_compl.mp (g₃ _).2)
              (heq.symm ▸ (Finset.mem_sdiff.mp (g₂ ⟨u₂, h₂'⟩).2).1))
          · exact congrArg Subtype.val (g₃.injective (Subtype.ext heq))⟩
    have hsurj : Sf ⊆ (Finset.univ : Finset (Σ idx : Idx, Fib idx)).image assemble := fun g hg ↦ by
      simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨U₁s, hU₁Z, hU₁card⟩ := Finset.exists_subset_card_eq hg.2
      let U₁ : (Finset.univ : Finset U).powersetCard l :=
        ⟨U₁s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU₁card⟩⟩
      let W := Finset.univ.filter fun u ↦ g u ∈ R
      have hWcard : W.card = r := (card_filter_mem_eq_card_inter_image R g).trans hg.1
      have hU₁W : U₁s ⊆ W := fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        (Finset.mem_filter.mp (hU₁Z hu)).2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ u)⟩
      let U₂ : (U₁.1ᶜ : Finset U).powersetCard (r - l) := ⟨W \ U₁s, Finset.mem_powersetCard.mpr
        ⟨fun _ hu ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2,
         by rw [Finset.card_sdiff_of_subset hU₁W, hWcard, hU₁card]⟩⟩
      let g₂ : U₂.1 ↪ (R \ U₁.1.image f : Finset V) :=
        ⟨fun u ↦ ⟨g u.1, Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp u.2).1).2, fun him ↦ by
            rcases Finset.mem_image.mp him with ⟨u', hu', heq⟩
            exact (Finset.mem_sdiff.mp u.2).2
              (g.injective (heq.symm.trans (Finset.mem_filter.mp (hU₁Z hu')).2) ▸ hu')⟩⟩,
         fun _ _ h ↦ Subtype.ext (g.injective (congrArg Subtype.val h))⟩
      let g₃ : ((U₁.1 ∪ U₂.1)ᶜ : Finset U) ↪ (Rᶜ : Finset V) :=
        ⟨fun u ↦ ⟨g u.1, Finset.mem_compl.mpr fun hgR ↦ by
          by_cases hu₁ : u.1 ∈ U₁s
          · exact (Finset.mem_compl.mp u.2) (Finset.mem_union_left _ hu₁)
          · exact (Finset.mem_compl.mp u.2) (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgR⟩, hu₁⟩))⟩,
         fun _ _ h ↦ Subtype.ext (g.injective (congrArg Subtype.val h))⟩
      refine Finset.mem_image.mpr ⟨⟨⟨U₁, U₂⟩, (g₂, g₃)⟩, Finset.mem_univ _, ?_⟩
      ext u; change (if _ : u ∈ U₁s then f u else if _ : u ∈ W \ U₁s then g u else g u) = g u
      split_ifs with h₁
      · exact (Finset.mem_filter.mp (hU₁Z h₁)).2
      · rfl
      · rfl
    have hIdx : Fintype.card Idx = m.choose l * (m - l).choose (r - l) := by
      rw [Fintype.card_sigma]
      have ht : ∀ U₁ : (Finset.univ : Finset U).powersetCard l,
          Fintype.card ((U₁.1ᶜ : Finset U).powersetCard (r - l)) = (m - l).choose (r - l) :=
        fun U₁ ↦ by rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl,
          (Finset.mem_powersetCard.mp U₁.2).2]
      rw [Finset.sum_congr rfl (fun U₁ _ ↦ ht U₁), Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    have hFib : ∀ idx : Idx,
        Fintype.card (Fib idx) = (m - l).descFactorial (r - l) * (n - m).descFactorial (m - r) :=
      fun ⟨U₁, U₂⟩ ↦ by
        have hU₁c := (Finset.mem_powersetCard.mp U₁.2).2
        have hU₂s := (Finset.mem_powersetCard.mp U₂.2).1
        have hU₂c := (Finset.mem_powersetCard.mp U₂.2).2
        have hdisj : Disjoint U₁.1 U₂.1 := Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
          (Finset.mem_compl.mp (hU₂s hu₂)) hu₁
        have ht1 : (R \ U₁.1.image f).card = m - l := by
          rw [Finset.card_sdiff_of_subset (Finset.image_subset_image (Finset.subset_univ _)), hR,
            Finset.card_image_of_injective _ f.injective, hU₁c]
        have hs2 : ((U₁.1 ∪ U₂.1)ᶜ : Finset U).card = m - r := by
          rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hU₁c, hU₂c]
          change m - (l + (r - l)) = m - r; rw [Nat.add_sub_cancel' hlr]
        simp only [Fib, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe, ht1, hU₂c,
          hs2, hRc]
    refine (Finset.card_le_card hsurj).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_sigma, Finset.sum_congr rfl (fun idx _ ↦ hFib idx),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hIdx,
      multinomial_three_eq_choose_mul hlr hrm]
    exact le_of_eq (by dsimp only [m]; ring)
  refine (Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm).trans_le ?_
  refine (Finset.sum_le_sum fun f _ ↦ hfib f).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, smul_eq_mul]; ring

/-- Equality holds in `card_biUnion_embedPairAgreeSet_le` when `l = 0`. -/
theorem card_biUnion_embedPairAgreeSet_zero_eq (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq V] {r : ℕ} (hr : r ≤ Fintype.card U) :
    ((Finset.Icc 0 r).biUnion (embedPairAgreeSet U V r)).card =
      (Fintype.card V).descFactorial (Fintype.card U) *
        Nat.multinomial Finset.univ ![0, r - 0, Fintype.card U - r] *
        (Fintype.card U - 0).descFactorial (r - 0) *
        (Fintype.card V - Fintype.card U).descFactorial (Fintype.card U - r) := by
  rw [biUnion_embedPairAgreeSet, card_embedPairSet U V r,
    multinomial_three_eq_choose_mul (Nat.zero_le r) hr]
  simp

end EmbedPairs

/-! ### 2. Partial injection cardinality (`|\mathscr{J}_{U,V,m}|`) -/

section PartialInjCount

/-- Constructive decidable equality on `PartialInj U V m`. -/
instance instDecidableEqPartialInj {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} : DecidableEq (PartialInj U V m) :=
  fun f g ↦ decidable_of_iff (∀ u : U, f.toFun u = g.toFun u)
    ⟨fun h ↦ PartialInj.ext (funext h), fun h u ↦ congrFun (congrArg PartialInj.toFun h) u⟩

private def partialInjOfEmb {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    {F : Finset U} {F' : Finset V} (hF : F.card = m) (ψ : F ↪ F') : PartialInj U V m where
  toFun u := if hu : u ∈ F then some (ψ ⟨u, hu⟩).1 else none
  injOn u₁ u₂ _ h₁ h₂ := by
    by_cases hu₁ : u₁ ∈ F <;> by_cases hu₂ : u₂ ∈ F <;> simp [hu₁, hu₂] at h₁ h₂
    exact congrArg Subtype.val (ψ.injective (Subtype.ext (h₁.trans h₂.symm)))
  card_dom_eq := by
    have hdom : Finset.univ.filter (fun u ↦
        ((if hu : u ∈ F then some (ψ ⟨u, hu⟩).1 else none) : Option V).isSome) = F := by
      ext u; by_cases hu : u ∈ F <;> simp [hu]
    rw [hdom, hF]

private lemma partialInjOfEmb_dom {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} {F : Finset U} {F' : Finset V} (hF : F.card = m) (ψ : F ↪ F') :
    (partialInjOfEmb hF ψ).dom = F := by
  ext u; rw [PartialInj.mem_dom_iff]; dsimp [partialInjOfEmb]; by_cases hu : u ∈ F <;> simp [hu]

private lemma partialInjOfEmb_ran {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} {F : Finset U} {F' : Finset V} (hF : F.card = m) (hF' : F'.card = m) (ψ : F ↪ F') :
    (partialInjOfEmb hF ψ).ran = F' := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
    (by rw [hF', (partialInjOfEmb hF ψ).card_ran])
  rcases (PartialInj.mem_ran_iff _).mp hv with ⟨u, hu⟩
  dsimp [partialInjOfEmb] at hu
  by_cases h : u ∈ F
  · simp only [h, ↓reduceDIte, Option.some.injEq] at hu; exact hu ▸ (ψ ⟨u, h⟩).2
  · simp [h] at hu

private def embOfPartialInj {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} {F : Finset U} {F' : Finset V} (f : PartialInj U V m)
    (hfdom : f.dom = F) (hfran : f.ran = F') : F ↪ F' :=
  ⟨fun u ↦ ⟨(f.toFun u.1).get ((PartialInj.mem_dom_iff f).mp (hfdom ▸ u.2)), by
      rw [← hfran, PartialInj.mem_ran_iff]; exact ⟨u.1, by simp⟩⟩, fun u₁ u₂ heq ↦ by
    have h1 : f.toFun u₁.1 =
        some ((f.toFun u₁.1).get ((PartialInj.mem_dom_iff f).mp (hfdom ▸ u₁.2))) := by simp
    have h2 : f.toFun u₂.1 =
        some ((f.toFun u₂.1).get ((PartialInj.mem_dom_iff f).mp (hfdom ▸ u₂.2))) := by simp
    have hval := congrArg Subtype.val heq; dsimp only at hval
    rw [← hval] at h2; exact Subtype.ext (f.injOn h1 h2)⟩

private lemma partialInjOfEmb_embOfPartialInj {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {m : ℕ} {F : Finset U} {F' : Finset V}
    (hF : F.card = m) (f : PartialInj U V m) (hfdom : f.dom = F) (hfran : f.ran = F') :
    partialInjOfEmb hF (embOfPartialInj f hfdom hfran) = f := by
  apply PartialInj.ext; funext u; dsimp [partialInjOfEmb, embOfPartialInj]
  by_cases hu : u ∈ F
  · simp only [hu, ↓reduceDIte]; exact Option.some_get _
  · have hnone : f.toFun u = none := by
      rw [← Option.not_isSome_iff_eq_none, ← PartialInj.mem_dom_iff, hfdom]; exact hu
    simp [hu, hnone]

private def partialInjDomRanEquiv {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {m : ℕ} {F : Finset U} {F' : Finset V} (hF : F.card = m) (hF' : F'.card = m) :
    {f : PartialInj U V m // f.dom = F ∧ f.ran = F'} ≃ (F ↪ F') where
  toFun f := embOfPartialInj f.1 f.2.1 f.2.2
  invFun ψ := ⟨partialInjOfEmb hF ψ, partialInjOfEmb_dom hF ψ, partialInjOfEmb_ran hF hF' ψ⟩
  left_inv f := Subtype.ext (partialInjOfEmb_embOfPartialInj hF f.1 f.2.1 f.2.2)
  right_inv ψ := by ext ⟨u, hu⟩; simp [embOfPartialInj, partialInjOfEmb]

private lemma card_partialInj_dom_ran {U V : Type*} [Fintype U] [Finite V] [DecidableEq U]
    [DecidableEq V] {m : ℕ} {F : Finset U} {F' : Finset V} (hF : F.card = m) (hF' : F'.card = m) :
    ((Finset.univ : Finset (PartialInj U V m)).filter fun f ↦ f.dom = F ∧ f.ran = F').card = m ! :=
  by rw [← Fintype.card_subtype, Fintype.card_congr (partialInjDomRanEquiv hF hF'),
       Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hF, hF',
       Nat.descFactorial_self]

/-- Exact cardinality of `PartialInj U V m`. -/
theorem card_partialInj (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (m : ℕ) :
    Fintype.card (PartialInj U V m) =
      (Fintype.card U).choose m * (Fintype.card V).descFactorial m := by
  let T := (Finset.univ : Finset U).powersetCard m ×ˢ (Finset.univ : Finset V).powersetCard m
  have hmap : ∀ f ∈ (Finset.univ : Finset (PartialInj U V m)), (f.dom, f.ran) ∈ T := fun f _ ↦
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_dom⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_ran⟩⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ q ∈ T,
      ((Finset.univ : Finset (PartialInj U V m)).filter fun f ↦ (f.dom, f.ran) = q).card = m ! := by
    rintro ⟨F, F'⟩ hq
    rcases Finset.mem_product.mp hq with ⟨hF, hF'⟩
    simp only [Prod.mk.injEq]
    exact card_partialInj_dom_ran (Finset.mem_powersetCard.mp hF).2
      (Finset.mem_powersetCard.mp hF').2
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
    mul_assoc, mul_comm ((Fintype.card V).choose m) (m !),
    ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Real-valued cardinality of `PartialInj U V m` as `(n)_m ^ 2 / m !` when `|U| = |V| = n`. -/
theorem card_partialInj_real (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {n m : ℕ} (hU : Fintype.card U = n) (hV : Fintype.card V = n) :
    (Fintype.card (PartialInj U V m) : ℝ) = (n.descFactorial m : ℝ) ^ 2 / (m ! : ℝ) := by
  rw [card_partialInj, hU, hV]
  have hmul_r : (n.choose m : ℝ) * (m ! : ℝ) = (n.descFactorial m : ℝ) := by
    exact_mod_cast (mul_comm (n.choose m) (m !)).trans
      (Nat.descFactorial_eq_factorial_mul_choose n m).symm
  have hmpos : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast; field_simp [hmpos]
  calc (n.choose m : ℝ) * (n.descFactorial m : ℝ) * (m ! : ℝ)
      = ((n.choose m : ℝ) * (m ! : ℝ)) * (n.descFactorial m : ℝ) := by ring
    _ = (n.descFactorial m : ℝ) ^ 2 := by rw [hmul_r, sq]

end PartialInjCount

/-! ### 3. Partial injection pairs (`\mathscr{H}_{d,r}` and `\mathscr{H}_{d,r,\ell}`) -/

section PartialIsoPairs

/-- Pairs `(f, g)` of partial injections with `|dom f ∩ dom g| = d` and `|ran f ∩ ran g| = r`
(`\mathscr{H}_{d,r}`). -/
noncomputable def partialIsoPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (m d r : ℕ) : Finset (PartialInj U V m × PartialInj U V m) :=
  Finset.univ.filter fun p ↦ (p.1.dom ∩ p.2.dom).card = d ∧ (p.1.ran ∩ p.2.ran).card = r

/-- Membership criterion for `partialIsoPairSet`. -/
@[simp]
theorem mem_partialIsoPairSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r : ℕ} {p : PartialInj U V m × PartialInj U V m} :
    p ∈ partialIsoPairSet U V m d r ↔
      (p.1.dom ∩ p.2.dom).card = d ∧ (p.1.ran ∩ p.2.ran).card = r := by
  unfold partialIsoPairSet; simp

/-- Pairs `(f, g) ∈ \mathscr{H}_{d,r}` with `|Z(f, g)| = l` (`\mathscr{H}_{d,r,\ell}`). -/
noncomputable def partialIsoPairAgreeSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (m d r l : ℕ) : Finset (PartialInj U V m × PartialInj U V m) :=
  (partialIsoPairSet U V m d r).filter fun p ↦
    ((p.1.dom ∩ p.2.dom).filter fun u ↦ p.1.toFun u = p.2.toFun u).card = l

/-- Membership criterion for `partialIsoPairAgreeSet`. -/
@[simp]
theorem mem_partialIsoPairAgreeSet {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r l : ℕ} {p : PartialInj U V m × PartialInj U V m} :
    p ∈ partialIsoPairAgreeSet U V m d r l ↔
      p ∈ partialIsoPairSet U V m d r ∧
        ((p.1.dom ∩ p.2.dom).filter fun u ↦ p.1.toFun u = p.2.toFun u).card = l := by
  unfold partialIsoPairAgreeSet; simp

private theorem card_agreeDom_le_min {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r : ℕ} {p : PartialInj U V m × PartialInj U V m}
    (hp : p ∈ partialIsoPairSet U V m d r) :
    ((p.1.dom ∩ p.2.dom).filter fun u ↦ p.1.toFun u = p.2.toFun u).card ≤ min d r := by
  rcases mem_partialIsoPairSet.mp hp with ⟨hd, hr⟩
  refine le_min ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hd) ?_
  let A := (p.1.dom ∩ p.2.dom).filter fun u ↦ p.1.toFun u = p.2.toFun u
  rw [← Finset.card_attach]
  refine (Finset.card_le_card_of_injOn (fun u : {x // x ∈ A} ↦ (p.1.toFun u.1).get
      ((PartialInj.mem_dom_iff p.1).mp (Finset.mem_inter.mp (Finset.mem_filter.mp u.2).1).1))
    (fun u _ ↦ by
      have hu' := Finset.mem_filter.mp u.2
      have hs : p.1.toFun u.1 = some ((p.1.toFun u.1).get
          ((PartialInj.mem_dom_iff p.1).mp (Finset.mem_inter.mp hu'.1).1)) := by simp
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨(PartialInj.mem_ran_iff p.1).mpr ⟨u.1, hs⟩,
         (PartialInj.mem_ran_iff p.2).mpr ⟨u.1, hu'.2.symm.trans hs⟩⟩))
    (fun u₁ _ u₂ _ heq ↦ by
      dsimp only at heq
      have h1 : p.1.toFun u₁.1 = some ((p.1.toFun u₁.1).get ((PartialInj.mem_dom_iff p.1).mp
          (Finset.mem_inter.mp (Finset.mem_filter.mp u₁.2).1).1)) := by simp
      have h2 : p.1.toFun u₂.1 = some ((p.1.toFun u₂.1).get ((PartialInj.mem_dom_iff p.1).mp
          (Finset.mem_inter.mp (Finset.mem_filter.mp u₂.2).1).1)) := by simp
      rw [← heq] at h2; exact Subtype.ext (p.1.injOn h1 h2))).trans_eq hr

/-- Distinct `(d, r)` pairs yield disjoint `partialIsoPairSet` classes. -/
theorem pairwiseDisjoint_partialIsoPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (m : ℕ) :
    (Set.univ : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun q ↦ partialIsoPairSet U V m q.1 q.2) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    have h₁ := mem_partialIsoPairSet.mp hp₁
    have h₂ := mem_partialIsoPairSet.mp hp₂
    hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))

/-- The classes `partialIsoPairSet U V m d r` (`0 ≤ d, r ≤ m`) partition
`PartialInj U V m × PartialInj U V m`. -/
theorem biUnion_partialIsoPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (m : ℕ) :
    ((Finset.Icc 0 m) ×ˢ (Finset.Icc 0 m)).biUnion
      (fun q ↦ partialIsoPairSet U V m q.1 q.2) = Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, zero_le, true_and,
    mem_partialIsoPairSet, Finset.mem_univ, iff_true]
  exact ⟨((p.1.dom ∩ p.2.dom).card, (p.1.ran ∩ p.2.ran).card),
    ⟨(Finset.card_le_card Finset.inter_subset_left).trans_eq p.1.card_dom,
     (Finset.card_le_card Finset.inter_subset_left).trans_eq p.1.card_ran⟩, rfl, rfl⟩

/-- Distinct `l` values yield disjoint `partialIsoPairAgreeSet` classes. -/
theorem pairwiseDisjoint_partialIsoPairAgreeSet (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m d r : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (partialIsoPairAgreeSet U V m d r) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne ((mem_partialIsoPairAgreeSet.mp hp₁).2.symm.trans (mem_partialIsoPairAgreeSet.mp hp₂).2)

/-- The classes `partialIsoPairAgreeSet U V m d r l` (`0 ≤ l ≤ min d r`) partition
`partialIsoPairSet U V m d r`. -/
theorem biUnion_partialIsoPairAgreeSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (m d r : ℕ) :
    (Finset.Icc 0 (min d r)).biUnion (partialIsoPairAgreeSet U V m d r) =
      partialIsoPairSet U V m d r := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, mem_partialIsoPairAgreeSet]
  exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨_, card_agreeDom_le_min hp, hp, rfl⟩⟩

/-- Swap symmetry for `partialIsoPairSet` via `PartialInj.symm`. -/
theorem mem_partialIsoPairSet_symm_iff {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r : ℕ} {p : PartialInj U V m × PartialInj U V m} :
    p ∈ partialIsoPairSet U V m d r ↔ (p.1.symm, p.2.symm) ∈ partialIsoPairSet V U m r d := by
  simp [PartialInj.dom_symm, PartialInj.ran_symm, and_comm]

/-- Symmetry of `partialIsoPairSet` cardinality under swapping `U ↔ V` and `d ↔ r`. -/
theorem card_partialIsoPairSet_symm (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (m d r : ℕ) :
    (partialIsoPairSet U V m d r).card = (partialIsoPairSet V U m r d).card :=
  Finset.card_bij (fun p _ ↦ (p.1.symm, p.2.symm))
    (fun _ hp ↦ mem_partialIsoPairSet_symm_iff.mp hp)
    (fun _ _ _ _ h ↦ Prod.ext
      (by simpa [PartialInj.symm_symm] using congrArg (fun q ↦ q.1.symm) h)
      (by simpa [PartialInj.symm_symm] using congrArg (fun q ↦ q.2.symm) h))
    (fun q hq ↦ ⟨(q.1.symm, q.2.symm),
      mem_partialIsoPairSet_symm_iff.mp (by simpa [PartialInj.symm_symm] using hq), by simp⟩)

/-- Swap symmetry for `partialIsoPairAgreeSet` via `PartialInj.symm`. -/
theorem mem_partialIsoPairAgreeSet_symm_iff {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r l : ℕ} {p : PartialInj U V m × PartialInj U V m} :
    p ∈ partialIsoPairAgreeSet U V m d r l ↔
      (p.1.symm, p.2.symm) ∈ partialIsoPairAgreeSet V U m r d l := by
  have hcard : ((p.1.dom ∩ p.2.dom).filter fun u ↦ p.1.toFun u = p.2.toFun u).card =
      ((p.1.symm.dom ∩ p.2.symm.dom).filter fun v ↦ p.1.symm.toFun v = p.2.symm.toFun v).card := by
    refine Finset.card_bij (fun u hu ↦ (p.1.toFun u).get ((PartialInj.mem_dom_iff p.1).mp
      (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1)) ?_ ?_ ?_
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hs1 : p.1.toFun u = some ((p.1.toFun u).get
          ((PartialInj.mem_dom_iff p.1).mp (Finset.mem_inter.mp hu'.1).1)) := by simp
      have hs1' := (PartialInj.symm_toFun_eq_some p.1).mpr hs1
      have hs2' := (PartialInj.symm_toFun_eq_some p.2).mpr (hu'.2.symm.trans hs1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨(PartialInj.mem_dom_iff p.1.symm).mpr (by simp [hs1']),
         (PartialInj.mem_dom_iff p.2.symm).mpr (by simp [hs2'])⟩, hs1'.trans hs2'.symm⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : p.1.toFun u₁ = some ((p.1.toFun u₁).get ((PartialInj.mem_dom_iff p.1).mp
          (Finset.mem_inter.mp (Finset.mem_filter.mp hu₁).1).1)) := by simp
      have h2 : p.1.toFun u₂ = some ((p.1.toFun u₂).get ((PartialInj.mem_dom_iff p.1).mp
          (Finset.mem_inter.mp (Finset.mem_filter.mp hu₂).1).1)) := by simp
      exact p.1.injOn h1 (heq ▸ h2)
    · intro v hv
      have hv' := Finset.mem_filter.mp hv
      let u := (p.1.symm.toFun v).get
        ((PartialInj.mem_dom_iff p.1.symm).mp (Finset.mem_inter.mp hv'.1).1)
      have hs1' : p.1.symm.toFun v = some u := by simp [u]
      have hs1 : p.1.toFun u = some v := (PartialInj.symm_toFun_eq_some p.1).mp hs1'
      have hs2 : p.2.toFun u = some v :=
        (PartialInj.symm_toFun_eq_some p.2).mp (hv'.2.symm.trans hs1')
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨(PartialInj.mem_dom_iff p.1).mpr (by simp [hs1]),
         (PartialInj.mem_dom_iff p.2).mpr (by simp [hs2])⟩, hs1.trans hs2.symm⟩, by simp [hs1]⟩
  rw [mem_partialIsoPairAgreeSet, mem_partialIsoPairAgreeSet, mem_partialIsoPairSet_symm_iff, hcard]

/-- Symmetry of `partialIsoPairAgreeSet` union cardinality under swapping `U ↔ V` and `d ↔ r`. -/
theorem card_biUnion_partialIsoPairAgreeSet_symm (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m d r l : ℕ) :
    ((Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)).card =
      ((Finset.Icc l (min r d)).biUnion (partialIsoPairAgreeSet V U m r d)).card := by
  refine Finset.card_bij (fun p _ ↦ (p.1.symm, p.2.symm)) ?_ ?_ ?_
  · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    exact Finset.mem_biUnion.mpr ⟨k, min_comm d r ▸ hk, mem_partialIsoPairAgreeSet_symm_iff.mp hpk⟩
  · intro _ _ _ _ h
    exact Prod.ext (by simpa [PartialInj.symm_symm] using congrArg (fun q ↦ q.1.symm) h)
      (by simpa [PartialInj.symm_symm] using congrArg (fun q ↦ q.2.symm) h)
  · intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨k, hk, hqk⟩
    exact ⟨(q.1.symm, q.2.symm), Finset.mem_biUnion.mpr ⟨k, min_comm r d ▸ hk,
      mem_partialIsoPairAgreeSet_symm_iff.mp (by simpa [PartialInj.symm_symm] using hqk)⟩, by simp⟩

private def subsetPairSet (W : Type*) [Fintype W] [DecidableEq W] (m d : ℕ) :
    Finset (Finset W × Finset W) :=
  ((Finset.univ : Finset W).powersetCard m ×ˢ (Finset.univ : Finset W).powersetCard m).filter
    fun p ↦ (p.1 ∩ p.2).card = d

private lemma mem_subsetPairSet {W : Type*} [Fintype W] [DecidableEq W] {m d : ℕ}
    {p : Finset W × Finset W} :
    p ∈ subsetPairSet W m d ↔ p.1.card = m ∧ p.2.card = m ∧ (p.1 ∩ p.2).card = d := by
  simp [subsetPairSet, and_assoc]

private lemma multinomial_four_eq_choose_mul {n m d : ℕ} (hd : d ≤ m) (hnd : 2 * m ≤ n + d) :
    Nat.multinomial Finset.univ ![m - d, m - d, d, n + d - 2 * m] =
      n.choose d * (n - d).choose (m - d) * (n - m).choose (m - d) := by
  have hspec := Nat.multinomial_spec Finset.univ ![m - d, m - d, d, n + d - 2 * m]
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hspec
  rw [show (m - d) + (m - d) + d + (n + d - 2 * m) = n by omega] at hspec
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m - d)! * (m - d)! * d ! * (n + d - 2 * m)!)
  rw [hspec]; symm
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m - d ≤ n - m by omega)
  rw [show (n - m) - (m - d) = n + d - 2 * m by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m - d ≤ n - d by omega)
  rw [show (n - d) - (m - d) = n - m by omega] at h2
  calc (m - d)! * (m - d)! * d ! * (n + d - 2 * m)! *
          (n.choose d * (n - d).choose (m - d) * (n - m).choose (m - d))
      = (n.choose d * d !) * ((n - d).choose (m - d) * (m - d)!) *
          ((n - m).choose (m - d) * (m - d)! * (n + d - 2 * m)!) := by ring
    _ = (n.choose d * d !) * ((n - d).choose (m - d) * (m - d)! * (n - m)!) := by rw [h1]; ring
    _ = n.choose d * d ! * (n - d)! := by rw [h2]
    _ = n ! := Nat.choose_mul_factorial_mul_factorial (by omega)

private theorem card_subsetPairSet (W : Type*) [Fintype W] [DecidableEq W] {m d : ℕ}
    (hd : d ≤ m) (hnd : 2 * m ≤ Fintype.card W + d) :
    (subsetPairSet W m d).card =
      Nat.multinomial Finset.univ ![m - d, m - d, d, Fintype.card W + d - 2 * m] := by
  classical
  let n := Fintype.card W
  let T : Finset (Finset W) := (Finset.univ : Finset W).powersetCard d
  have hmap : ∀ p ∈ subsetPairSet W m d, p.1 ∩ p.2 ∈ T := fun p hp ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_subsetPairSet.mp hp).2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ I ∈ T, #((subsetPairSet W m d).filter fun p ↦ p.1 ∩ p.2 = I) =
      (n - d).choose (m - d) * (n - m).choose (m - d) := fun I hI ↦ by
    have hIc : I.card = d := (Finset.mem_powersetCard.mp hI).2
    let S2 := (Iᶜ.powersetCard (m - d)).sigma fun A ↦ ((I ∪ A)ᶜ).powersetCard (m - d)
    have hS2card : S2.card = (n - d).choose (m - d) * (n - m).choose (m - d) := by
      rw [Finset.card_sigma]
      have hterm : ∀ A ∈ Iᶜ.powersetCard (m - d),
          (((I ∪ A)ᶜ).powersetCard (m - d)).card = (n - m).choose (m - d) := fun A hA ↦ by
        have hdisj : Disjoint I A := Finset.disjoint_left.mpr fun _ hwI hwA ↦
          (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hA).1 hwA)) hwI
        rw [Finset.card_powersetCard, Finset.card_compl, Finset.card_union_of_disjoint hdisj,
          hIc, (Finset.mem_powersetCard.mp hA).2, Nat.add_sub_cancel' hd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_compl, hIc, smul_eq_mul]
    rw [← hS2card]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1 \ I, p.2 \ I⟩) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp; have hp1 := mem_subsetPairSet.mp hp'.1
      have hIp1 : I ⊆ p.1 := hp'.2 ▸ Finset.inter_subset_left
      have hIp2 : I ⊆ p.2 := hp'.2 ▸ Finset.inter_subset_right
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun _ hw ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hw).2,
          by rw [Finset.card_sdiff_of_subset hIp1, hp1.1, hIc]⟩,
        Finset.mem_powersetCard.mpr ⟨fun _ hw ↦ Finset.mem_compl.mpr fun hu ↦ ?_,
          by rw [Finset.card_sdiff_of_subset hIp2, hp1.2.1, hIc]⟩⟩
      rcases Finset.mem_sdiff.mp hw with ⟨hw2, hwI⟩
      rcases Finset.mem_union.mp hu with hwI' | hw1
      · exact hwI hwI'
      · exact hwI (hp'.2 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw1).1, hw2⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hIp11 : I ⊆ p₁.1 := (Finset.mem_filter.mp hp₁).2 ▸ Finset.inter_subset_left
      have hIp12 : I ⊆ p₁.2 := (Finset.mem_filter.mp hp₁).2 ▸ Finset.inter_subset_right
      have hIp21 : I ⊆ p₂.1 := (Finset.mem_filter.mp hp₂).2 ▸ Finset.inter_subset_left
      have hIp22 : I ⊆ p₂.2 := (Finset.mem_filter.mp hp₂).2 ▸ Finset.inter_subset_right
      have ha : p₁.1 \ I = p₂.1 \ I := congrArg Sigma.fst heq
      have hb : p₁.2 \ I = p₂.2 \ I := by simpa using congrArg Sigma.snd heq
      exact Prod.ext
        (by rw [← Finset.union_sdiff_of_subset hIp11, ← Finset.union_sdiff_of_subset hIp21, ha])
        (by rw [← Finset.union_sdiff_of_subset hIp12, ← Finset.union_sdiff_of_subset hIp22, hb])
    · rintro ⟨A, B⟩ hAB
      rcases Finset.mem_sigma.mp hAB with ⟨hA, hB⟩
      have hAc := Finset.mem_powersetCard.mp hA; have hBc := Finset.mem_powersetCard.mp hB
      have hdisjIA : Disjoint I A := Finset.disjoint_left.mpr fun _ hwI hwA ↦
        (Finset.mem_compl.mp (hAc.1 hwA)) hwI
      have hdisjIB : Disjoint I B := Finset.disjoint_left.mpr fun _ hwI hwB ↦
        (Finset.mem_compl.mp (hBc.1 hwB)) (Finset.mem_union_left _ hwI)
      have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hwA hwB ↦
        (Finset.mem_compl.mp (hBc.1 hwB)) (Finset.mem_union_right _ hwA)
      have hinter : (I ∪ A) ∩ (I ∪ B) = I := by
        rw [← Finset.union_inter_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hdisjAB,
          Finset.union_empty]
      exact ⟨(I ∪ A, I ∪ B), Finset.mem_filter.mpr ⟨mem_subsetPairSet.mpr
        ⟨by rw [Finset.card_union_of_disjoint hdisjIA, hIc, hAc.2, Nat.add_sub_cancel' hd],
         by rw [Finset.card_union_of_disjoint hdisjIB, hIc, hBc.2, Nat.add_sub_cancel' hd],
         by rw [hinter, hIc]⟩, hinter⟩, Sigma.ext (Finset.union_sdiff_cancel_left hdisjIA)
          (by simp [Finset.union_sdiff_cancel_left hdisjIB])⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, ← mul_assoc, multinomial_four_eq_choose_mul hd hnd]

private theorem bounds_of_mem_partialIsoPairSet {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m d r : ℕ} {p : PartialInj U V m × PartialInj U V m}
    (hp : p ∈ partialIsoPairSet U V m d r) :
    d ≤ m ∧ r ≤ m ∧ 2 * m ≤ Fintype.card U + d ∧ 2 * m ≤ Fintype.card V + r := by
  rcases mem_partialIsoPairSet.mp hp with ⟨hd, hr⟩
  have hU := Finset.card_union_add_card_inter p.1.dom p.2.dom
  have hV := Finset.card_union_add_card_inter p.1.ran p.2.ran
  have hUle : (p.1.dom ∪ p.2.dom).card ≤ Fintype.card U := Finset.card_le_univ _
  have hVle : (p.1.ran ∪ p.2.ran).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [hd, p.1.card_dom, p.2.card_dom] at hU; rw [hr, p.1.card_ran, p.2.card_ran] at hV
  exact ⟨hd ▸ (Finset.card_le_card Finset.inter_subset_left).trans_eq p.1.card_dom,
    hr ▸ (Finset.card_le_card Finset.inter_subset_left).trans_eq p.1.card_ran, by omega, by omega⟩

/-- `partialIsoPairSet U V m d r` is empty outside the feasible range. -/
theorem partialIsoPairSet_eq_empty_of_gt (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r : ℕ}
    (h : m < d ∨ m < r ∨ Fintype.card U + d < 2 * m ∨ Fintype.card V + r < 2 * m) :
    partialIsoPairSet U V m d r = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨_, _, _, _⟩ := bounds_of_mem_partialIsoPairSet hp; omega

/-- Exact cardinality of `partialIsoPairSet U V m d r`. -/
theorem card_partialIsoPairSet (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r : ℕ} (hd : d ≤ m) (hr : r ≤ m)
    (hUd : 2 * m ≤ Fintype.card U + d) (hVr : 2 * m ≤ Fintype.card V + r) :
    (partialIsoPairSet U V m d r).card =
      Nat.multinomial Finset.univ ![m - d, m - d, d, Fintype.card U + d - 2 * m] *
        Nat.multinomial Finset.univ ![m - r, m - r, r, Fintype.card V + r - 2 * m] *
        (m !) ^ 2 := by
  let T := subsetPairSet U m d ×ˢ subsetPairSet V m r
  let toPairs : PartialInj U V m × PartialInj U V m →
      (Finset U × Finset U) × (Finset V × Finset V) :=
    fun p ↦ ((p.1.dom, p.2.dom), (p.1.ran, p.2.ran))
  have hmap : ∀ p ∈ partialIsoPairSet U V m d r, toPairs p ∈ T := fun p hp ↦ by
    rcases mem_partialIsoPairSet.mp hp with ⟨h1, h2⟩
    exact Finset.mem_product.mpr
      ⟨mem_subsetPairSet.mpr ⟨p.1.card_dom, p.2.card_dom, h1⟩,
       mem_subsetPairSet.mpr ⟨p.1.card_ran, p.2.card_ran, h2⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ q ∈ T,
      ((partialIsoPairSet U V m d r).filter fun p ↦ toPairs p = q).card = (m !) ^ 2 := by
    rintro ⟨⟨F, G⟩, ⟨F', G'⟩⟩ hq
    rcases Finset.mem_product.mp hq with ⟨hFG, hFG'⟩
    rcases mem_subsetPairSet.mp hFG with ⟨hFc, hGc, hFGint⟩
    rcases mem_subsetPairSet.mp hFG' with ⟨hF'c, hG'c, hFG'int⟩
    have hfeq : ((partialIsoPairSet U V m d r).filter fun p ↦ toPairs p = ((F, G), (F', G'))) =
        (Finset.univ.filter fun f : PartialInj U V m ↦ f.dom = F ∧ f.ran = F') ×ˢ
          (Finset.univ.filter fun g : PartialInj U V m ↦ g.dom = G ∧ g.ran = G') := by
      ext ⟨f, g⟩
      simp only [Finset.mem_filter, mem_partialIsoPairSet, Finset.mem_product, Finset.mem_univ,
        true_and, toPairs, Prod.mk.injEq]
      exact ⟨fun ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ↦ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
        fun ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ↦ ⟨⟨hFGint, hFG'int⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    rw [hfeq, Finset.card_product, card_partialInj_dom_ran hFc hF'c,
      card_partialInj_dom_ran hGc hG'c, sq]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_product,
    card_subsetPairSet U hd hUd, card_subsetPairSet V hr hVr]

private theorem card_biUnion_partialIsoPairAgreeSet_mul_le_left (U V : Type*) [Fintype U]
    [Fintype V] [DecidableEq U] [DecidableEq V] {m d r l : ℕ} (hl : l ≤ min d r) :
    ((Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)).card *
        m.descFactorial l ≤
      (partialIsoPairSet U V m d r).card * d.choose l := by
  by_cases hemp : (partialIsoPairSet U V m d r).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hemp
    obtain ⟨hd, hr, hUd, hVr⟩ := bounds_of_mem_partialIsoPairSet hp₀
    have hlm : l ≤ m := (hl.trans (min_le_left d r)).trans hd
    let S := (Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)
    let Base := subsetPairSet U m d × subsetPairSet V m r
    let Idx := Σ (b : Base) (_ : b.1.1.1 ↪ b.2.1.1), (b.1.1.1 ∩ b.1.1.2).powersetCard l
    let imgZ : Idx → Finset V := fun ⟨b, ψ₁, Z⟩ ↦ Z.1.attach.image fun z ↦
      (ψ₁ ⟨z.1, (Finset.mem_inter.mp ((Finset.mem_powersetCard.mp Z.2).1 z.2)).1⟩).1
    let Fib : Idx → Type _ := fun idx ↦ PLift (imgZ idx ⊆ idx.1.2.1.2) ×
      ((idx.1.1.1.2 \ idx.2.2.1 : Finset U) ↪ (idx.1.2.1.2 \ imgZ idx : Finset V))
    let assemble : (Σ idx : Idx, Fib idx) → PartialInj U V m × PartialInj U V m :=
      fun ⟨⟨b, ψ₁, Z⟩, (hfZ, ψ₂)⟩ ↦
        let ψg : b.1.1.2 ↪ b.2.1.2 :=
          ⟨fun u ↦ if huZ : u.1 ∈ Z.1 then
              ⟨(ψ₁ ⟨u.1, (Finset.mem_inter.mp ((Finset.mem_powersetCard.mp Z.2).1 huZ)).1⟩).1,
                hfZ.down (Finset.mem_image.mpr ⟨⟨u.1, huZ⟩, Finset.mem_attach _ _, rfl⟩)⟩
            else ⟨(ψ₂ ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huZ⟩⟩).1,
              (Finset.mem_sdiff.mp (ψ₂ ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huZ⟩⟩).2).1⟩,
           fun u₁ u₂ heq ↦ by
            have hval := congrArg Subtype.val heq; dsimp only at hval
            by_cases h₁ : u₁.1 ∈ Z.1 <;> by_cases h₂ : u₂.1 ∈ Z.1 <;>
              simp only [h₁, ↓reduceDIte, h₂] at hval
            · exact Subtype.ext (Subtype.mk.inj (ψ₁.injective (Subtype.ext hval)))
            · have hm : (ψ₁ ⟨u₁.1, _⟩).1 ∈ imgZ ⟨b, ψ₁, Z⟩ :=
                Finset.mem_image.mpr ⟨⟨u₁.1, h₁⟩, Finset.mem_attach _ _, rfl⟩
              exact False.elim ((Finset.mem_sdiff.mp (ψ₂ _).2).2 (hval ▸ hm))
            · have hm : (ψ₁ ⟨u₂.1, _⟩).1 ∈ imgZ ⟨b, ψ₁, Z⟩ :=
                Finset.mem_image.mpr ⟨⟨u₂.1, h₂⟩, Finset.mem_attach _ _, rfl⟩
              exact False.elim ((Finset.mem_sdiff.mp (ψ₂ _).2).2 (hval.symm ▸ hm))
            · exact Subtype.ext (Subtype.mk.inj (ψ₂.injective (Subtype.ext hval)))⟩
        (partialInjOfEmb (mem_subsetPairSet.mp b.1.2).1 ψ₁,
         partialInjOfEmb (mem_subsetPairSet.mp b.1.2).2.1 ψg)
    have hsurj : S ⊆ (Finset.univ : Finset (Σ idx : Idx, Fib idx)).image assemble := fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
      rcases mem_partialIsoPairAgreeSet.mp hpk with ⟨hpdr, hcard⟩
      rcases mem_partialIsoPairSet.mp hpdr with ⟨hdom_int, hran_int⟩
      let b : Base :=
        (⟨(p.1.dom, p.2.dom), mem_subsetPairSet.mpr ⟨p.1.card_dom, p.2.card_dom, hdom_int⟩⟩,
         ⟨(p.1.ran, p.2.ran), mem_subsetPairSet.mpr ⟨p.1.card_ran, p.2.card_ran, hran_int⟩⟩)
      let ψ₁ : p.1.dom ↪ p.1.ran := embOfPartialInj p.1 rfl rfl
      let ψg₀ : p.2.dom ↪ p.2.ran := embOfPartialInj p.2 rfl rfl
      obtain ⟨Zs, hZs_sub, hZs_card⟩ :=
        Finset.exists_subset_card_eq (hcard ▸ (Finset.mem_Icc.mp hk).1)
      have hZs_inter : Zs ⊆ p.1.dom ∩ p.2.dom := hZs_sub.trans (Finset.filter_subset _ _)
      let Z : (p.1.dom ∩ p.2.dom).powersetCard l :=
        ⟨Zs, Finset.mem_powersetCard.mpr ⟨hZs_inter, hZs_card⟩⟩
      have hfg_eq : ∀ z (hz : z ∈ Zs),
          (ψ₁ ⟨z, (Finset.mem_inter.mp (hZs_inter hz)).1⟩).1 =
            (ψg₀ ⟨z, (Finset.mem_inter.mp (hZs_inter hz)).2⟩).1 := fun z hz ↦
        Option.some.inj ((Option.some_get _).trans
          (((Finset.mem_filter.mp (hZs_sub hz)).2).trans (Option.some_get _).symm))
      have hfZ : imgZ ⟨b, ψ₁, Z⟩ ⊆ p.2.ran := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨⟨z, hz⟩, _, rfl⟩; rw [hfg_eq z hz]; exact (ψg₀ _).2
      let ψ₂ : (p.2.dom \ Zs : Finset U) ↪ (p.2.ran \ imgZ ⟨b, ψ₁, Z⟩ : Finset V) :=
        ⟨fun u ↦ ⟨(ψg₀ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩).1,
            Finset.mem_sdiff.mpr ⟨(ψg₀ _).2, fun him ↦ by
              rcases Finset.mem_image.mp him with ⟨⟨z, hz⟩, _, heq⟩
              rw [hfg_eq z hz] at heq
              exact (Finset.mem_sdiff.mp u.2).2
                (Subtype.mk.inj (ψg₀.injective (Subtype.ext heq)) ▸ hz)⟩⟩,
         fun _ _ h ↦ Subtype.ext (Subtype.mk.inj
           (ψg₀.injective (Subtype.ext (Subtype.mk.inj h))))⟩
      refine Finset.mem_image.mpr ⟨⟨⟨b, ψ₁, Z⟩, (⟨hfZ⟩, ψ₂)⟩, Finset.mem_univ _,
        Prod.ext (partialInjOfEmb_embOfPartialInj p.1.card_dom p.1 rfl rfl) ?_⟩
      dsimp only [assemble]
      convert partialInjOfEmb_embOfPartialInj p.2.card_dom p.2 rfl rfl using 2
      ext u; simp only [Function.Embedding.coeFn_mk, Z]
      split_ifs with huZ
      · exact hfg_eq u.1 huZ
      · rfl
    have hFib_le : ∀ idx : Idx, Fintype.card (Fib idx) ≤ (m - l)! := fun ⟨b, ψ₁, Z⟩ ↦ by
      by_cases hfZ : imgZ ⟨b, ψ₁, Z⟩ ⊆ b.2.1.2
      · let eqvF : Fib ⟨b, ψ₁, Z⟩ ≃
            ((b.1.1.2 \ Z.1 : Finset U) ↪ (b.2.1.2 \ imgZ ⟨b, ψ₁, Z⟩ : Finset V)) :=
          { toFun := fun x ↦ x.2, invFun := fun y ↦ (⟨hfZ⟩, y),
            left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
        have hZc := (Finset.mem_powersetCard.mp Z.2).2
        have hZG := ((Finset.mem_powersetCard.mp Z.2).1).trans Finset.inter_subset_right
        have hc1 : (b.1.1.2 \ Z.1).card = m - l := by
          rw [Finset.card_sdiff_of_subset hZG, (mem_subsetPairSet.mp b.1.2).2.1, hZc]
        have himg_card : (imgZ ⟨b, ψ₁, Z⟩).card = l := by
          dsimp [imgZ]; rw [Finset.card_image_of_injective Z.1.attach (fun _ _ h ↦
            Subtype.ext (Subtype.mk.inj (ψ₁.injective (Subtype.ext h)))), Finset.card_attach, hZc]
        have hc2 : (b.2.1.2 \ imgZ ⟨b, ψ₁, Z⟩).card = m - l := by
          rw [Finset.card_sdiff_of_subset hfZ, (mem_subsetPairSet.mp b.2.2).2.1, himg_card]
        rw [Fintype.card_congr eqvF, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
          hc1, hc2, Nat.descFactorial_self]
      · rw [@Fintype.card_eq_zero _ _ ⟨fun x ↦ hfZ x.1.down⟩]; exact Nat.zero_le _
    have hIdx_card : Fintype.card Idx =
        (subsetPairSet U m d).card * (subsetPairSet V m r).card * m ! * d.choose l := by
      simp only [Idx, Fintype.card_sigma]
      have hinner : ∀ b : Base, (∑ _ : (b.1.1.1 ↪ b.2.1.1),
          Fintype.card ((b.1.1.1 ∩ b.1.1.2).powersetCard l)) = m ! * d.choose l := fun b ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
          Fintype.card_coe, (mem_subsetPairSet.mp b.1.2).1, (mem_subsetPairSet.mp b.2.2).1,
          Nat.descFactorial_self, Fintype.card_coe, Finset.card_powersetCard,
          (mem_subsetPairSet.mp b.1.2).2.2, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun b _ ↦ hinner b), Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, smul_eq_mul]; ring
    have hS_le : S.card ≤ Fintype.card Idx * (m - l)! :=
      (Finset.card_le_card hsurj).trans <| Finset.card_image_le.trans <| by
        rw [Finset.card_univ, Fintype.card_sigma]
        exact (Finset.sum_le_sum fun idx _ ↦ hFib_le idx).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    have hfac : (m - l)! * m.descFactorial l = m ! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact (show (m - l)! * (l ! * m.choose l) = m.choose l * l ! * (m - l)! by ring).trans
        (Nat.choose_mul_factorial_mul_factorial hlm)
    calc S.card * m.descFactorial l ≤ (Fintype.card Idx * (m - l)!) * m.descFactorial l :=
          Nat.mul_le_mul_right _ hS_le
      _ = (subsetPairSet U m d).card * (subsetPairSet V m r).card *
            (m ! * ((m - l)! * m.descFactorial l)) * d.choose l := by rw [hIdx_card]; ring
      _ = (subsetPairSet U m d).card * (subsetPairSet V m r).card * (m !) ^ 2 * d.choose l := by
        rw [hfac, sq]
      _ = (partialIsoPairSet U V m d r).card * d.choose l := by
        rw [card_partialIsoPairSet U V hd hr hUd hVr, card_subsetPairSet U hd hUd,
          card_subsetPairSet V hr hVr]
  · have hemp' := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsub : (Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpk⟩
        exact Finset.notMem_empty p (hemp' ▸ (mem_partialIsoPairAgreeSet.mp hpk).1)
    rw [hsub, hemp']; simp

/-- Multiplicative upper bound on `|\bigcup_{k=\ell}^{d \wedge r} \mathscr{H}_{d,r,k}|`. -/
theorem card_biUnion_partialIsoPairAgreeSet_le (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m d r l : ℕ} (hl : l ≤ min d r) :
    ((Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)).card *
        m.descFactorial l ≤
      (partialIsoPairSet U V m d r).card * (min d r).choose l := by
  rcases min_choice d r with hmin | hmin
  · exact (card_biUnion_partialIsoPairAgreeSet_mul_le_left U V hl).trans_eq (by rw [hmin])
  · calc ((Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)).card *
            m.descFactorial l
        = ((Finset.Icc l (min r d)).biUnion (partialIsoPairAgreeSet V U m r d)).card *
            m.descFactorial l := by rw [card_biUnion_partialIsoPairAgreeSet_symm]
      _ ≤ (partialIsoPairSet V U m r d).card * r.choose l :=
        card_biUnion_partialIsoPairAgreeSet_mul_le_left V U (min_comm d r ▸ hl)
      _ = (partialIsoPairSet U V m d r).card * (min d r).choose l := by
        rw [card_partialIsoPairSet_symm, hmin]

/-- Real-valued estimate for `|\mathscr{H}_{d,r,\ell}|` and
`|\bigcup_{k=\ell}^{d \wedge r} \mathscr{H}_{d,r,k}|`. -/
theorem card_partialIsoPairAgreeSet_le (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {m d r l : ℕ} (hl : l ≤ min d r) (hlm : l ≤ m) :
    ((partialIsoPairAgreeSet U V m d r l).card : ℝ) ≤
        (((Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)).card : ℝ) ∧
      (((Finset.Icc l (min d r)).biUnion (partialIsoPairAgreeSet U V m d r)).card : ℝ) ≤
        ((partialIsoPairSet U V m d r).card : ℝ) * ((min d r).choose l : ℝ) /
          (m.descFactorial l : ℝ) :=
  ⟨by exact_mod_cast Finset.card_le_card
        (Finset.subset_biUnion_of_mem (partialIsoPairAgreeSet U V m d r)
          (Finset.mem_Icc.mpr ⟨le_rfl, hl⟩)),
   by rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hlm))]
      exact_mod_cast card_biUnion_partialIsoPairAgreeSet_le U V hl⟩

end PartialIsoPairs

end Papers.arxiv_2410_00214
