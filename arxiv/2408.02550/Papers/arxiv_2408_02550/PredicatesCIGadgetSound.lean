module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCISlots

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Soundness of Compiled Primitive AEIP Gadgets (`Section 4.7` & `Section 5`)

Proves bit-level soundness of each compiled slot gadget in `PredicatesCISlots` (`Triple`, `Unif`,
`UnifEq`, `Pow`, `Prod2`, `Gesqrt`, `Le`, `UnifK`, `Flip`, and `SatBase`) from vanishing
`cmiBit` values on a `JointDiscreteTuple`.

## Main declarations

- **Block & support helpers**: `compressFin`, `compressFin_eq_iff`, `supportCardRV_eq_of_eq_iff`,
  `boolSet`, `cmiBit`, `supportCardRV_blk_le_bound`, `supportCardRV_blk_le_two_pow`, `blkRV`.
- **Gadget soundness**: `triplePredHas_sound`, `unifPredHas_sound`, `unifEqPredHas_sound`,
  `powPredHas_sound`, `prod2PredHas_sound`, `gesqrtPredHas_sound`, `lePredHas_sound`,
  `unifKPredHas_sound`, `flipPredHas_sound`, `satBasePredHas_sound`.

## Source correspondence

- `ci-conexptime.tex`, Sections 4.2, 4.4, 4.7, and 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section CISoundHelpers

/-- Canonical representative compressing an arbitrary finitary map `X : Fin cardΩ → α` into
`Fin (Fintype.card (Fin cardΩ))` via the least element of each fiber. -/
noncomputable def compressFin {cardΩ : ℕ} {α : Type*} (X : Fin cardΩ → α)
    (ω : Fin cardΩ) : Fin (Fintype.card (Fin cardΩ)) := by
  classical
  let s : Finset (Fin cardΩ) := Finset.univ.filter fun ω' : Fin cardΩ ↦ X ω' = X ω
  have hs : s.Nonempty := ⟨ω, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  exact Fin.cast (Fintype.card_fin cardΩ).symm (s.min' hs)

lemma compressFin_eq_iff {cardΩ : ℕ} {α : Type*} (X : Fin cardΩ → α)
    (ω₁ ω₂ : Fin cardΩ) : compressFin X ω₁ = compressFin X ω₂ ↔ X ω₁ = X ω₂ := by
  classical
  constructor
  · intro h
    let s₁ : Finset (Fin cardΩ) := Finset.univ.filter fun ω' : Fin cardΩ ↦ X ω' = X ω₁
    let s₂ : Finset (Fin cardΩ) := Finset.univ.filter fun ω' : Fin cardΩ ↦ X ω' = X ω₂
    have hs₁ : s₁.Nonempty := ⟨ω₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hs₂ : s₂.Nonempty := ⟨ω₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hm1 : X (s₁.min' hs₁) = X ω₁ := (Finset.mem_filter.1 (Finset.min'_mem s₁ hs₁)).2
    have hm2 : X (s₂.min' hs₂) = X ω₂ := (Finset.mem_filter.1 (Finset.min'_mem s₂ hs₂)).2
    have hval : (s₁.min' hs₁).1 = (s₂.min' hs₂).1 := by
      dsimp only [compressFin] at h
      simpa using congrArg Fin.val h
    have heq : s₁.min' hs₁ = s₂.min' hs₂ := Fin.ext hval
    rw [heq] at hm1
    exact hm1.symm.trans hm2
  · intro h
    have hf : (Finset.univ.filter fun ω' : Fin cardΩ ↦ X ω' = X ω₁) =
        (Finset.univ.filter fun ω' : Fin cardΩ ↦ X ω' = X ω₂) := by
      ext ω'; simp [h]
    dsimp only [compressFin]
    congr 1; simp [hf]

lemma supportCardRV_eq_of_eq_iff {Ω α β : Type*} [Fintype Ω] (p : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (h : ∀ ω₁ ω₂, X ω₁ = X ω₂ ↔ Y ω₁ = Y ω₂) :
    supportCardRV p X = supportCardRV p Y := by
  classical
  let supp : Finset Ω := Finset.univ.filter fun ω : Ω ↦ p ω ≠ 0
  rw [supportCardRV_def, supportCardRV_def]
  suffices hmain : (supp.image X).card = (supp.image Y).card by convert hmain
  refine Finset.card_bij
    (fun a ha ↦ Y (Classical.choose (Finset.mem_image.1 ha)))
    (fun a ha ↦ Finset.mem_image.2 ⟨_, (Classical.choose_spec (Finset.mem_image.1 ha)).1, rfl⟩)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    (fun b hb ↦ ?_)
  · have h1 := (Classical.choose_spec (Finset.mem_image.1 ha₁)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.1 ha₂)).2
    rw [← h1, ← h2]
    exact (h _ _).2 heq
  · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hb
    have hex : X ω ∈ supp.image X := Finset.mem_image.2 ⟨ω, hω, rfl⟩
    refine ⟨X ω, hex, ?_⟩
    exact (h _ _).1 (Classical.choose_spec (Finset.mem_image.1 hex)).2

lemma supportCardRV_compressFin {cardΩ : ℕ} {α : Type*} (p : PMF (Fin cardΩ))
    (X : Fin cardΩ → α) : supportCardRV p (compressFin X) = supportCardRV p X :=
  supportCardRV_eq_of_eq_iff p (compressFin X) X (compressFin_eq_iff X)

private lemma supportCardRV_eq_filter_card {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    (p : PMF Ω) (Z : Ω → γ) :
    supportCardRV p Z = (Finset.univ.filter fun z : γ ↦ p.map Z z ≠ 0).card := by
  classical
  rw [supportCardRV_def]
  congr 1; ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨ω, hω, hzx⟩ ↦ ?_, fun hz ↦ ?_⟩
  · subst hzx
    exact ((p.map Z).mem_support_iff _).1 ((PMF.mem_support_map_iff Z p _).2
      ⟨ω, (p.mem_support_iff ω).2 hω, rfl⟩)
  · obtain ⟨ω, hω, hzx⟩ := (PMF.mem_support_map_iff Z p z).1 (((p.map Z).mem_support_iff z).2 hz)
    exact ⟨ω, (p.mem_support_iff ω).1 hω, hzx⟩

private lemma supportCardRV_prod_of_indep_sound {Ω α β : Type*} [Fintype Ω] [Fintype α]
    [Fintype β] {p : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : mutualInfoBits p X Y = 0) :
    supportCardRV p (fun ω ↦ (X ω, Y ω)) = supportCardRV p X * supportCardRV p Y := by
  classical
  rw [supportCardRV_eq_filter_card p (fun ω ↦ (X ω, Y ω)),
    supportCardRV_eq_filter_card p X, supportCardRV_eq_filter_card p Y, ← Finset.card_product]
  congr 1; ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [(mutualInfoBits_eq_zero_iff p X Y).1 h x y, ne_eq, mul_eq_zero]
  tauto

private lemma prefixTuple_card_eq_prod_sound {Ω : Type*} [Fintype Ω] {l : ℕ}
    {p : PMF Ω} (Z : Fin l → Ω → Fin (Fintype.card Ω))
    (hind : ∀ i : Fin l,
      mutualInfoBits p (Z i) (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω) = 0)
    (k : ℕ) (hk : k ≤ l) :
    supportCardRV p (fun ω (j : Fin k) ↦ Z ⟨j.1, by omega⟩ ω) =
      ∏ j : Fin k, supportCardRV p (Z ⟨j.1, by omega⟩) := by
  classical
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero, supportCardRV_def]
    obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
    let supp : Finset Ω := Finset.univ.filter fun ω : Ω ↦ p ω ≠ 0
    suffices h1 : (supp.image (fun ω (j : Fin 0) ↦ Z ⟨j.1, by omega⟩ ω)).card = 1 by convert h1
    rw [Finset.card_eq_one]
    refine ⟨fun j ↦ Fin.elim0 j, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x _ ↦ ?_⟩⟩
    · refine Finset.mem_image.2 ⟨ω₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (p.mem_support_iff ω₀).1 hω₀⟩, funext fun j ↦ Fin.elim0 j⟩
    · exact funext fun j ↦ Fin.elim0 j
  | succ k ih =>
    have ih' := ih (by omega)
    let e : (Fin (k + 1) → Fin (Fintype.card Ω)) ≃
        Fin (Fintype.card Ω) × (Fin k → Fin (Fintype.card Ω)) :=
      { toFun := fun f ↦ (f ⟨k, Nat.lt_succ_self k⟩, fun j ↦ f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        invFun := fun q i ↦ if h : i.1 < k then q.2 ⟨i.1, h⟩ else q.1
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.1 < k
          · simp [h]
          · have heq : i = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp h))
            simp [heq]
        right_inv := fun q ↦ Prod.ext (by simp) (funext fun j ↦ by simp) }
    have hcomp : (e ∘ fun ω (j : Fin (k + 1)) ↦ Z ⟨j.1, by omega⟩ ω) =
        fun ω ↦ (Z ⟨k, hk⟩ ω, fun j : Fin k ↦ Z ⟨j.1, by omega⟩ ω) := by
      ext ω
      · rfl
      · simp [e]
    rw [← supportCardRV_comp_equiv p (fun ω (j : Fin (k + 1)) ↦ Z ⟨j.1, by omega⟩ ω) e,
      hcomp, supportCardRV_prod_of_indep_sound (hind ⟨k, hk⟩), ih',
      Fin.prod_univ_castSucc, mul_comm]
    congr 1

/-- Finset of `Fin nv` indices where boolean mask `p` evaluates to `true`. -/
def boolSet (nv : ℕ) (p : ℕ → Bool) : Finset (Fin nv) :=
  Finset.univ.filter fun j ↦ p j.1 = true

lemma mem_boolSet {nv : ℕ} (p : ℕ → Bool) (j : Fin nv) :
    j ∈ boolSet nv p ↔ p j.1 = true := by
  simp [boolSet]

lemma boolSet_false (nv : ℕ) : boolSet nv (fun _ ↦ false) = ∅ := by
  ext j; simp [boolSet]

lemma boolSet_eq_of_forall {nv : ℕ} {p q : ℕ → Bool}
    (h : ∀ j < nv, p j = q j) : boolSet nv p = boolSet nv q := by
  ext j; simp [boolSet, h j.1 j.2]

/-- Conditional mutual information `I(A; B | C)` of a 3-slot boolean mask `bit 0, bit 1, bit 2`
evaluated on `JointDiscreteTuple` `T`. -/
noncomputable def cmiBit {nv : ℕ} (T : JointDiscreteTuple nv) (bit : ℕ → ℕ → Bool) : ℝ :=
  condMutualInfoBits T.pmf (T.proj (boolSet nv (bit 0)))
    (T.proj (boolSet nv (bit 1))) (T.proj (boolSet nv (bit 2)))

lemma cmiBit_congr {nv : ℕ} (T : JointDiscreteTuple nv) {b₁ b₂ : ℕ → ℕ → Bool}
    (h : ∀ s < 3, ∀ j < nv, b₁ s j = b₂ s j) : cmiBit T b₁ = cmiBit T b₂ := by
  dsimp only [cmiBit]
  rw [boolSet_eq_of_forall (h 0 (by decide)), boolSet_eq_of_forall (h 1 (by decide)),
    boolSet_eq_of_forall (h 2 (by decide))]

lemma proj_union_eq_iff {nv : ℕ} (T : JointDiscreteTuple nv) (p q : ℕ → Bool)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (fun j ↦ p j || q j)) ω₁ =
        T.proj (boolSet nv (fun j ↦ p j || q j)) ω₂ ↔
      T.proj (boolSet nv p) ω₁ = T.proj (boolSet nv p) ω₂ ∧
      T.proj (boolSet nv q) ω₁ = T.proj (boolSet nv q) ω₂ := by
  constructor
  · intro heq
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · have hj : j.1 ∈ boolSet nv (fun x ↦ p x || q x) := by
        have h1 := (mem_boolSet p j.1).1 j.2
        simp [boolSet, h1]
      exact congrFun heq ⟨j.1, hj⟩
    · have hj : j.1 ∈ boolSet nv (fun x ↦ p x || q x) := by
        have h1 := (mem_boolSet q j.1).1 j.2
        simp [boolSet, h1]
      exact congrFun heq ⟨j.1, hj⟩
  · rintro ⟨hp, hq⟩
    funext j
    have hj := (mem_boolSet _ j.1).1 j.2
    simp only [Bool.or_eq_true] at hj
    rcases hj with hpj | hqj
    · exact congrFun hp ⟨j.1, (mem_boolSet p j.1).2 hpj⟩
    · exact congrFun hq ⟨j.1, (mem_boolSet q j.1).2 hqj⟩

lemma proj_union3_eq_iff {nv : ℕ} (T : JointDiscreteTuple nv) (p q r : ℕ → Bool)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (fun j ↦ p j || q j || r j)) ω₁ =
        T.proj (boolSet nv (fun j ↦ p j || q j || r j)) ω₂ ↔
      T.proj (boolSet nv p) ω₁ = T.proj (boolSet nv p) ω₂ ∧
      T.proj (boolSet nv q) ω₁ = T.proj (boolSet nv q) ω₂ ∧
      T.proj (boolSet nv r) ω₁ = T.proj (boolSet nv r) ω₂ := by
  rw [proj_union_eq_iff T (fun j ↦ p j || q j) r, proj_union_eq_iff T p q, and_assoc]

lemma proj_union4_eq_iff {nv : ℕ} (T : JointDiscreteTuple nv) (p q r s : ℕ → Bool)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (fun j ↦ p j || q j || r j || s j)) ω₁ =
        T.proj (boolSet nv (fun j ↦ p j || q j || r j || s j)) ω₂ ↔
      T.proj (boolSet nv p) ω₁ = T.proj (boolSet nv p) ω₂ ∧
      T.proj (boolSet nv q) ω₁ = T.proj (boolSet nv q) ω₂ ∧
      T.proj (boolSet nv r) ω₁ = T.proj (boolSet nv r) ω₂ ∧
      T.proj (boolSet nv s) ω₁ = T.proj (boolSet nv s) ω₂ := by
  rw [proj_union_eq_iff T (fun j ↦ p j || q j || r j) s, proj_union3_eq_iff T p q r, and_assoc,
    and_assoc]

lemma cmi_eq_zero_of_ce_Triple {nv : ℕ} (T : JointDiscreteTuple nv)
    (p q r : ℕ → Bool) (h : cmiBit T (fun s j ↦ if s < 2 then p j else q j || r j) = 0) :
    condEntropyBits T.pmf (compressFin (T.proj (boolSet nv p)))
      (fun ω ↦ (compressFin (T.proj (boolSet nv q)) ω,
        compressFin (T.proj (boolSet nv r)) ω)) = 0 := by
  rw [condEntropyBits_eq_condMutualInfoBits_self, ← h]
  refine cmi_congr_of_eq_iff (compressFin_eq_iff _) (compressFin_eq_iff _) fun ω₁ ω₂ ↦ ?_
  simp only [Prod.mk.injEq, compressFin_eq_iff]
  exact (proj_union_eq_iff T q r ω₁ ω₂).symm

lemma cmi_eq_zero_of_mi_Pair {nv : ℕ} (T : JointDiscreteTuple nv)
    (p q : ℕ → Bool)
    (h : cmiBit T (fun s j ↦ if s = 0 then p j else if s = 1 then q j else false) = 0) :
    mutualInfoBits T.pmf (compressFin (T.proj (boolSet nv p)))
      (compressFin (T.proj (boolSet nv q))) = 0 := by
  rw [mutualInfoBits_def, ← h]
  refine cmi_congr_of_eq_iff (compressFin_eq_iff _) (compressFin_eq_iff _) fun ω₁ ω₂ ↦ ?_
  have he : boolSet nv (fun j ↦ if 2 = 0 then p j else if 2 = 1 then q j else false) = ∅ := by
    rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun _ _ ↦ rfl
  rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private lemma blkMem_eq_decide (b : Blk) (j : ℕ) :
    blkMem b j = decide (b.1 ≤ j ∧ j < b.1 + b.2) := rfl

private lemma supportCard_eq_card {nv : ℕ} (T : JointDiscreteTuple nv) (j : Fin nv) :
    T.supportCard j =
      ((Finset.univ.filter fun ω : Fin T.cardΩ ↦ T.pmf ω ≠ 0).image (T.var j)).card := rfl

lemma blkFinset_card {nv : ℕ} {b : Blk} (hb : b.1 + b.2 ≤ nv) :
    (boolSet nv (blkMem b)).card = b.2 := by
  have he : (Finset.image (fun i : Fin b.2 ↦ (⟨b.1 + i.1, by omega⟩ : Fin nv)) Finset.univ) =
      boolSet nv (blkMem b) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, boolSet, Finset.mem_filter,
      blkMem_eq_decide, decide_eq_true_eq, Fin.ext_iff]
    constructor
    · rintro ⟨i, hi⟩; rw [← hi]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2 _⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨j.1 - b.1, by omega⟩, by dsimp; omega⟩
  rw [← he, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)), Finset.card_fin]

lemma supportCardRV_proj_le_prod {nv : ℕ} (T : JointDiscreteTuple nv) (S : Finset (Fin nv)) :
    supportCardRV T.pmf (T.proj S) ≤ ∏ j ∈ S, T.supportCard j := by
  classical
  rw [supportCardRV_def]
  let supp : Finset (Fin T.cardΩ) := Finset.univ.filter fun ω : Fin T.cardΩ ↦ T.pmf ω ≠ 0
  let imgJ : Fin nv → Finset (Fin T.valBound) := fun j ↦ supp.image (T.var j)
  let unpack : (∀ j : S, imgJ j.1) → (S → Fin T.valBound) := fun f j ↦ (f j).1
  have hinj : Function.Injective unpack := fun f g h ↦ funext fun j ↦ Subtype.ext (congrFun h j)
  have hsub : supp.image (T.proj S) ⊆ Finset.univ.image unpack := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2
      ⟨fun j ↦ ⟨T.var j.1 ω, Finset.mem_image.2 ⟨ω, hω, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  have hcard_j : ∀ j : Fin nv, (imgJ j).card = T.supportCard j := fun j ↦ by
    rw [supportCard_eq_card]
  have hle1 : (supp.image (T.proj S)).card ≤ (Finset.univ : Finset (∀ j : S, imgJ j.1)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have hle2 : (Finset.univ : Finset (∀ j : S, imgJ j.1)).card = ∏ j : S, (imgJ j.1).card := by
    simp
  have hle3 : (∏ j : S, (imgJ j.1).card) = ∏ j ∈ S, T.supportCard j := by
    rw [← Finset.prod_coe_sort S fun j ↦ T.supportCard j]
    exact Finset.prod_congr rfl fun j _ ↦ hcard_j j.1
  convert hle1.trans (le_of_eq (hle2.trans hle3))

lemma supportCardRV_blk_le_bound {nv : ℕ} (T : JointDiscreteTuple nv)
    (boundFn : Fin nv → ℕ) (hB : ∀ j : Fin nv, T.supportCard j ≤ boundFn j)
    (j : ℕ) (hj : j < nv) :
    supportCardRV T.pmf (compressFin (T.proj (boolSet nv (blkMem (j, 1))))) ≤
      boundFn ⟨j, hj⟩ := by
  rw [supportCardRV_compressFin]
  have hs : boolSet nv (blkMem (j, 1)) = {⟨j, hj⟩} := by
    ext x; simp [boolSet, blkMem_eq_decide, Fin.ext_iff]; omega
  calc supportCardRV T.pmf (T.proj (boolSet nv (blkMem (j, 1))))
      ≤ ∏ i ∈ boolSet nv (blkMem (j, 1)), T.supportCard i := supportCardRV_proj_le_prod T _
    _ = T.supportCard ⟨j, hj⟩ := by rw [hs, Finset.prod_singleton]
    _ ≤ boundFn ⟨j, hj⟩ := hB ⟨j, hj⟩

lemma supportCardRV_blk_le_two_pow {nv : ℕ} (T : JointDiscreteTuple nv)
    {b : Blk} (hb : b.1 + b.2 ≤ nv) (hB : ∀ j ∈ boolSet nv (blkMem b), T.supportCard j ≤ 2) :
    supportCardRV T.pmf (compressFin (T.proj (boolSet nv (blkMem b)))) ≤ 2 ^ b.2 := by
  rw [supportCardRV_compressFin]
  calc supportCardRV T.pmf (T.proj (boolSet nv (blkMem b)))
      ≤ ∏ j ∈ boolSet nv (blkMem b), T.supportCard j := supportCardRV_proj_le_prod T _
    _ ≤ ∏ _j ∈ boolSet nv (blkMem b), 2 := Finset.prod_le_prod hB
    _ = 2 ^ b.2 := by rw [Finset.prod_const, blkFinset_card hb]

lemma proj_concat_eq_iff {nv : ℕ} (T : JointDiscreteTuple nv) (off w q : ℕ)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (blkMem (off, q * w))) ω₁ =
        T.proj (boolSet nv (blkMem (off, q * w))) ω₂ ↔
      (fun (j : Fin q) ↦ compressFin (T.proj (boolSet nv (blkMem (off + j.1 * w, w)))) ω₁) =
        (fun (j : Fin q) ↦ compressFin (T.proj (boolSet nv (blkMem (off + j.1 * w, w)))) ω₂) := by
  constructor
  · intro heq
    funext j
    rw [compressFin_eq_iff]
    funext i
    have hi := (mem_boolSet _ i.1).1 i.2
    simp only [blkMem_eq_decide, decide_eq_true_eq] at hi
    have hj : i.1 ∈ boolSet nv (blkMem (off, q * w)) := by
      simp only [boolSet, Finset.mem_filter, Finset.mem_univ, true_and,
        blkMem_eq_decide, decide_eq_true_eq]
      have hmul : (j.1 + 1) * w ≤ q * w := Nat.mul_le_mul_right w j.2
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact ⟨by omega, by omega⟩
    exact congrFun heq ⟨i.1, hj⟩
  · intro heq
    funext i
    have hi := (mem_boolSet _ i.1).1 i.2
    simp only [blkMem_eq_decide, decide_eq_true_eq] at hi
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · omega
    have hq_pos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      subst this; omega
    let r : ℕ := (i.1 - off) / w
    have hmul_comm : i.1.1 - off < w * q := by rw [Nat.mul_comm w q]; omega
    have hr : r < q := Nat.div_lt_of_lt_mul hmul_comm
    have hmod : w * r + (i.1.1 - off) % w = i.1.1 - off := Nat.div_add_mod (i.1.1 - off) w
    have hlt_w : (i.1.1 - off) % w < w := Nat.mod_lt _ hw
    have hi_r : i.1 ∈ boolSet nv (blkMem (off + r * w, w)) := by
      simp only [boolSet, Finset.mem_filter, Finset.mem_univ, true_and,
        blkMem_eq_decide, decide_eq_true_eq]
      have hrw : r * w = w * r := Nat.mul_comm r w
      omega
    have hcon := congrFun heq ⟨r, hr⟩
    rw [compressFin_eq_iff] at hcon
    exact congrFun hcon ⟨i.1, hi_r⟩

lemma blkMem_add (a l₁ l₂ j : ℕ) :
    blkMem (a, l₁ + l₂) j = (blkMem (a, l₁) j || blkMem (a + l₁, l₂) j) := by
  rw [Bool.eq_iff_iff]
  simp only [blkMem_eq_decide, Bool.or_eq_true, decide_eq_true_eq]
  omega

lemma mutualInfoBits_subsingleton_right {Ω α β : Type*} [Fintype α]
    [Fintype β] [Subsingleton β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfoBits p X Y = 0 := by
  rw [mutualInfoBits_def, condMutualInfoBits_comm]
  exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left
    (condEntropyBits_eq_zero_of_eq_iff p Y (fun _ ↦ ()) fun _ _ _ ↦ Subsingleton.elim _ _) X

end CISoundHelpers

section GadgetSound

/-- Random variable obtained by projecting `T` onto block `b` and compressing fibers to
`Fin cardΩ`. -/
noncomputable def blkRV {nv : ℕ} (T : JointDiscreteTuple nv) (b : Blk) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  compressFin (T.proj (boolSet nv (blkMem b)))

lemma blkRV_eq_iff_bit {nv : ℕ} (T : JointDiscreteTuple nv) (b : Blk) (p : ℕ → Bool)
    (hp : ∀ j < nv, p j = blkMem b j) (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv p) ω₁ = T.proj (boolSet nv p) ω₂ ↔ blkRV T b ω₁ = blkRV T b ω₂ := by
  rw [boolSet_eq_of_forall hp, blkRV, compressFin_eq_iff]

lemma triplePredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (Y₁ Y₂ Y₃ : Blk)
    (hPrems : ∀ t < 6, cmiBit T (triplePredHas Y₁ Y₂ Y₃ t) = 0) :
    predTriple T.pmf (blkRV T Y₁) (blkRV T Y₂) (blkRV T Y₃) := by
  rw [predTriple_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cmi_eq_zero_of_ce_Triple T _ _ _ (by
      rw [← hPrems 0 (by decide)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl)
  · exact cmi_eq_zero_of_ce_Triple T _ _ _ (by
      rw [← hPrems 1 (by decide)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl)
  · exact cmi_eq_zero_of_ce_Triple T _ _ _ (by
      rw [← hPrems 2 (by decide)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl)
  · exact cmi_eq_zero_of_mi_Pair T _ _ (by
      rw [← hPrems 3 (by decide)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl)
  · exact cmi_eq_zero_of_mi_Pair T _ _ (by
      rw [← hPrems 4 (by decide)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl)
  · exact cmi_eq_zero_of_mi_Pair T _ _ (by
      rw [← hPrems 5 (by decide)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [triplePredHas_def]; rfl)

lemma unifPredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (bound : ℕ)
    (Y : Blk) (off : ℕ)
    (hPrems : ∀ t < unifPrems, cmiBit T (unifPredHas isConst bound Y off t) = 0) :
    predUnif T.pmf (blkRV T Y) := by
  let w := constWidth isConst bound
  have ht := triplePredHas_sound T Y (off, w) (off + w, w) fun t ht ↦ by
    rw [← hPrems t ht]
    exact cmiBit_congr T fun s _ j _ ↦ rfl
  obtain ⟨_, _, _, hc1, hc2⟩ := lemma_triple ht
  rw [predUnif_def]
  exact ⟨blkRV T (off, w), blkRV T (off + w, w), le_of_eq hc1.symm,
    le_of_eq (hc1.trans hc2).symm, ht⟩

lemma unifEqPredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (boundY : ℕ) (Y Z : Blk) (off : ℕ)
    (hPrems : ∀ t < unifEqPrems, cmiBit T (unifEqPredHas isConst boundY Y Z off t) = 0) :
    predUnifEq T.pmf (blkRV T Y) (blkRV T Z) := by
  let w := constWidth isConst boundY
  have hY : predTriple T.pmf (blkRV T Y) (blkRV T (off, w)) (blkRV T (off + w, w)) :=
    triplePredHas_sound T Y (off, w) (off + w, w) fun t ht ↦ by
      rw [← hPrems t (by rw [unifEqPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [unifEqPredHas_def]; rw [ite_eq_left ht]
  have hZ : predTriple T.pmf (blkRV T Z) (blkRV T (off, w)) (blkRV T (off + 2 * w, w)) :=
    triplePredHas_sound T Z (off, w) (off + 2 * w, w) fun t ht ↦ by
      rw [← hPrems (t + 6) (by rw [unifEqPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [unifEqPredHas_def, ite_eq_right (by omega), show t + 6 - 6 = t by omega]
  obtain ⟨_, _, _, hcY1, hc12⟩ := lemma_triple hY
  obtain ⟨_, _, _, hcZ1, hc13⟩ := lemma_triple hZ
  rw [predUnifEq_def]
  exact ⟨blkRV T (off, w), blkRV T (off + w, w), blkRV T (off + 2 * w, w),
    le_of_eq hcY1.symm, le_of_eq (hcY1.trans hc12).symm,
    le_of_eq (hcY1.trans (hcZ1.symm.trans (hcZ1.trans hc13))).symm, hY, hZ⟩

lemma powPredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (l bY bG : ℕ) (Y G : Blk) (off : ℕ)
    (hPrems : ∀ t < powPrems l, cmiBit T (powPredHas isConst l bY bG Y G off t) = 0) :
    predPow l T.pmf (blkRV T Y) (blkRV T G) := by
  rw [predPow_def, predProd_def]
  let wY := constWidth isConst bY
  let wG := constWidth isConst bG
  let U : Blk := (off + l * wY, wG)
  let offEqGU := off + l * wY + wG
  let offEqYZ := offEqGU + 3 * wG
  let Z : Fin l → Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
    fun q ↦ blkRV T (off + q.1 * wY, wY)
  have hGU : predUnifEq T.pmf (blkRV T G) (blkRV T U) :=
    unifEqPredHas_sound T isConst bG G U offEqGU fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems t (by rw [powPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [powPredHas_def, ite_eq_left ht]
  have hUZ : condEntropyBits T.pmf (blkRV T U) (fun ω (i : Fin l) ↦ Z i ω) = 0 := by
    have hp := hPrems 12 (by rw [powPrems_eq]; omega)
    rw [← hp, condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [powPredHas_def]; rfl) ω₁ ω₂).symm
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [powPredHas_def]; rfl) ω₁ ω₂).symm
    · dsimp only [Z, blkRV]
      rw [← proj_concat_eq_iff T off wY l ω₁ ω₂,
        boolSet_eq_of_forall (fun j _ ↦ by rw [powPredHas_def]; rfl :
          ∀ j < nv, powPredHas isConst l bY bG Y G off 12 2 j = blkMem (off, l * wY) j)]
  have hZU : condEntropyBits T.pmf (fun ω (i : Fin l) ↦ Z i ω) (blkRV T U) = 0 := by
    have hp := hPrems 13 (by rw [powPrems_eq]; omega)
    rw [← hp, condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · dsimp only [Z, blkRV]
      rw [← proj_concat_eq_iff T off wY l ω₁ ω₂,
        boolSet_eq_of_forall (fun j _ ↦ by rw [powPredHas_def]; rfl :
          ∀ j < nv, powPredHas isConst l bY bG Y G off 13 0 j = blkMem (off, l * wY) j)]
    · dsimp only [Z, blkRV]
      rw [← proj_concat_eq_iff T off wY l ω₁ ω₂,
        boolSet_eq_of_forall (fun j _ ↦ by rw [powPredHas_def]; rfl :
          ∀ j < nv, powPredHas isConst l bY bG Y G off 13 1 j = blkMem (off, l * wY) j)]
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [powPredHas_def]; rfl) ω₁ ω₂).symm
  have hYZ : ∀ i : Fin l, predUnifEq T.pmf (blkRV T Y) (Z i) ∧
      mutualInfoBits T.pmf (Z i) (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω) = 0 := fun i ↦ by
    refine ⟨unifEqPredHas_sound T isConst bY Y (off + i.1 * wY, wY)
        (offEqYZ + i.1 * (3 * wY)) fun t ht ↦ ?_, ?_⟩
    · rw [unifEqPrems_eq] at ht
      have hidx : 14 + 13 * i.1 + t < powPrems l := by
        rw [powPrems_eq]; nlinarith [i.2]
      rw [← hPrems (14 + 13 * i.1 + t) hidx]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hq : (14 + 13 * i.1 + t - 14) / 13 = i.1 := by
        rw [show 14 + 13 * i.1 + t - 14 = t + 13 * i.1 by omega,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hr : (14 + 13 * i.1 + t - 14) % 13 = t := by
        rw [show 14 + 13 * i.1 + t - 14 = t + 13 * i.1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [powPredHas_def, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hq, hr, ite_eq_left (by omega)]
    · have hidx : 14 + 13 * i.1 + 12 < powPrems l := by
        rw [powPrems_eq]; nlinarith [i.2]
      rw [mutualInfoBits_def, ← hPrems (14 + 13 * i.1 + 12) hidx]
      have hq : (14 + 13 * i.1 + 12 - 14) / 13 = i.1 := by
        rw [show 14 + 13 * i.1 + 12 - 14 = 12 + 13 * i.1 by omega,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide), Nat.zero_add]
      have hr : (14 + 13 * i.1 + 12 - 14) % 13 = 12 := by
        rw [show 14 + 13 * i.1 + 12 - 14 = 12 + 13 * i.1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
      refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
      · refine (blkRV_eq_iff_bit T _ _ (fun j _ ↦ ?_) ω₁ ω₂).symm
        rw [powPredHas_def, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), hq, hr, ite_eq_right (by omega)]
        rfl
      · have he : boolSet nv (powPredHas isConst l bY bG Y G off (14 + 13 * i.1 + 12) 1) =
            boolSet nv (blkMem (off, i.1 * wY)) := by
          refine boolSet_eq_of_forall fun j _ ↦ ?_
          rw [powPredHas_def, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), hq, hr, ite_eq_right (by omega)]
          rfl
        rw [he, proj_concat_eq_iff T off wY i.1 ω₁ ω₂]; rfl
      · have he : boolSet nv (powPredHas isConst l bY bG Y G off (14 + 13 * i.1 + 12) 2) = ∅ := by
          rw [← boolSet_false nv]
          refine boolSet_eq_of_forall fun j _ ↦ ?_
          rw [powPredHas_def, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), hq, hr, ite_eq_right (by omega)]
          rfl
        rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hcZi : ∀ i : Fin l, supportCardRV T.pmf (Z i) = supportCardRV T.pmf (blkRV T Y) :=
    fun i ↦ (predUnifEq_sound (hYZ i).1).2.2.symm
  have hcUZ : supportCardRV T.pmf (blkRV T U) = ∏ _i : Fin l, supportCardRV T.pmf (blkRV T Y) := by
    rw [le_antisymm (supportCardRV_le_of_condEntropyBits_eq_zero hUZ)
      (supportCardRV_le_of_condEntropyBits_eq_zero hZU)]
    have hpr := prefixTuple_card_eq_prod_sound Z (fun i ↦ (hYZ i).2) l le_rfl
    have heq : (fun ω (j : Fin l) ↦ Z ⟨j.1, by omega⟩ ω) = fun ω i ↦ Z i ω := rfl
    rw [heq] at hpr; rw [hpr]
    exact Finset.prod_congr rfl fun i _ ↦ hcZi i
  exact ⟨Z, blkRV T U, fun i ↦ le_of_eq (hcZi i), le_of_eq hcUZ, hGU, hUZ, hZU, hYZ⟩

private lemma prod2_combine {Ω : Type*} [Fintype Ω]
    {p : PMF Ω} {Y₀ Y₁ G Z₀ Z₁ U : Ω → Fin (Fintype.card Ω)}
    (hGU : predUnifEq p G U)
    (hUZ : condEntropyBits p U (fun ω (i : Fin 2) ↦ (if i.1 = 0 then Z₀ else Z₁) ω) = 0)
    (hZU : condEntropyBits p (fun ω (i : Fin 2) ↦ (if i.1 = 0 then Z₀ else Z₁) ω) U = 0)
    (hY0 : predUnifEq p Y₀ Z₀) (hY1 : predUnifEq p Y₁ Z₁)
    (hMI1 : mutualInfoBits p Z₁ Z₀ = 0) :
    predProd p (fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ Y₀ else Sum.inr ∘ Y₁) G := by
  rw [predProd_def]
  let Z : Fin 2 → Ω → Fin (Fintype.card Ω) := fun i ↦ if i.1 = 0 then Z₀ else Z₁
  have hZ0_eq : Z 0 = Z₀ := by dsimp only [Z]; exact ite_eq_left rfl
  have hZ1_eq : Z 1 = Z₁ := by dsimp only [Z]; exact ite_eq_right (by decide)
  let α := Fin (Fintype.card Ω)
  have hYZ0 : predUnifEq p (Sum.inl ∘ Y₀ : Ω → α ⊕ α) (Z 0) ∧
      mutualInfoBits p (Z 0) (fun ω (j : Fin (0 : Fin 2).1) ↦ Z ⟨j.1, by omega⟩ ω) = 0 := by
    have hsub : Subsingleton (Fin (0 : Fin 2).1 → α) :=
      ⟨fun a b ↦ funext fun j ↦ False.elim (by
        have hj : j.1 < (0 : Fin 2).1 := j.2
        have h0 : (0 : Fin 2).1 = 0 := rfl
        omega)⟩
    refine ⟨?_, @mutualInfoBits_subsingleton_right _ _ _ _ _ hsub p _ _⟩
    rw [hZ0_eq]
    change predUnifEq p (Sum.inl ∘ Y₀) (id ∘ Z₀)
    exact predUnifEq_comp_inj hY0 Sum.inl_injective Function.injective_id
  have hYZ1 : predUnifEq p (Sum.inr ∘ Y₁ : Ω → α ⊕ α) (Z 1) ∧
      mutualInfoBits p (Z 1) (fun ω (j : Fin (1 : Fin 2).1) ↦ Z ⟨j.1, by omega⟩ ω) = 0 := by
    refine ⟨?_, ?_⟩
    · rw [hZ1_eq]
      change predUnifEq p (Sum.inr ∘ Y₁) (id ∘ Z₁)
      exact predUnifEq_comp_inj hY1 Sum.inr_injective Function.injective_id
    · have hZ0_iff : ∀ ω₁ ω₂,
          (fun ω (j : Fin (1 : Fin 2).1) ↦ Z ⟨j.1, by omega⟩ ω) ω₁ =
            (fun ω (j : Fin (1 : Fin 2).1) ↦ Z ⟨j.1, by omega⟩ ω) ω₂ ↔
          Z₀ ω₁ = Z₀ ω₂ := fun ω₁ ω₂ ↦ by
        constructor
        · intro h
          have hj0 : (0 : ℕ) < (1 : Fin 2).1 := by decide
          have h0 := congrFun h ⟨0, hj0⟩
          have hZ0 : Z ⟨0, by omega⟩ = Z₀ := by dsimp only [Z]; exact ite_eq_left rfl
          dsimp only at h0
          rwa [hZ0] at h0
        · intro h; funext j; dsimp only
          have hj0 : j.1 = 0 := by have := j.2; have h1 : (1 : Fin 2).1 = 1 := rfl; omega
          have hZ : Z ⟨j.1, by omega⟩ = Z₀ := by dsimp only [Z]; exact ite_eq_left hj0
          rw [hZ, h]
      rw [hZ1_eq, mutualInfoBits_def, ← hMI1, mutualInfoBits_def]
      exact cmi_congr_of_eq_iff (fun _ _ ↦ Iff.rfl) hZ0_iff (fun _ _ ↦ Iff.rfl)
  have hYZ : ∀ i : Fin 2,
      predUnifEq p (if i.1 = 0 then Sum.inl ∘ Y₀ else Sum.inr ∘ Y₁) (Z i) ∧
      mutualInfoBits p (Z i) (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω) = 0 := by
    intro i; fin_cases i
    · exact hYZ0
    · exact hYZ1
  have hc0 : supportCardRV p (Z 0) =
      supportCardRV p (if (0 : Fin 2).1 = 0 then Sum.inl ∘ Y₀ else Sum.inr ∘ Y₁) :=
    (predUnifEq_sound (hYZ 0).1).2.2.symm
  have hc1 : supportCardRV p (Z 1) =
      supportCardRV p (if (1 : Fin 2).1 = 0 then Sum.inl ∘ Y₀ else Sum.inr ∘ Y₁) :=
    (predUnifEq_sound (hYZ 1).1).2.2.symm
  have hcUZ : supportCardRV p U =
      ∏ i : Fin 2, supportCardRV p (if i.1 = 0 then Sum.inl ∘ Y₀ else Sum.inr ∘ Y₁) := by
    rw [le_antisymm (supportCardRV_le_of_condEntropyBits_eq_zero hUZ)
      (supportCardRV_le_of_condEntropyBits_eq_zero hZU)]
    have hpr := prefixTuple_card_eq_prod_sound Z (fun i ↦ (hYZ i).2) 2 le_rfl
    have heq : (fun ω (j : Fin 2) ↦ Z ⟨j.1, by omega⟩ ω) = fun ω i ↦ Z i ω :=
      funext fun ω ↦ funext fun j ↦ congrArg (fun k ↦ Z k ω) (Fin.eta j j.2)
    rw [heq] at hpr
    have hpr2 : ∏ j : Fin 2, supportCardRV p (Z ⟨j.1, by omega⟩) =
        supportCardRV p (Z 0) * supportCardRV p (Z 1) := by
      rw [Fin.prod_univ_two]
    rw [hpr, hpr2, Fin.prod_univ_two, hc0, hc1]
  refine ⟨Z, U, fun i ↦ ?_, le_of_eq hcUZ, hGU, hUZ, hZU, hYZ⟩
  fin_cases i
  · exact le_of_eq hc0
  · exact le_of_eq hc1

lemma prod2PredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (b₀ b₁ bG : ℕ) (Y₀ Y₁ G : Blk) (off : ℕ)
    (hPrems : ∀ t < prod2Prems, cmiBit T (prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off t) = 0) :
    predProd T.pmf
      (fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ blkRV T Y₀ else Sum.inr ∘ blkRV T Y₁)
      (blkRV T G) := by
  let w₀ := constWidth isConst b₀
  let w₁ := constWidth isConst b₁
  let wG := constWidth isConst bG
  let Z₀ : Blk := (off, w₀)
  let Z₁ : Blk := (off + w₀, w₁)
  let U : Blk := (off + w₀ + w₁, wG)
  let offEqGU := off + w₀ + w₁ + wG
  let offEq0 := offEqGU + 3 * wG
  let offEq1 := offEq0 + 3 * w₀
  let Z : Fin 2 → Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
    fun i ↦ if i.1 = 0 then blkRV T Z₀ else blkRV T Z₁
  have hZ0_fun : Z 0 = blkRV T Z₀ := by dsimp only [Z]; exact ite_eq_left rfl
  have hZ1_fun : Z 1 = blkRV T Z₁ := by dsimp only [Z]; exact ite_eq_right (by decide)
  have hZall_iff : ∀ ω₁ ω₂,
      T.proj (boolSet nv (blkMem (off, w₀ + w₁))) ω₁ =
        T.proj (boolSet nv (blkMem (off, w₀ + w₁))) ω₂ ↔
      (fun ω (i : Fin 2) ↦ Z i ω) ω₁ = (fun ω (i : Fin 2) ↦ Z i ω) ω₂ := fun ω₁ ω₂ ↦ by
    have he : boolSet nv (blkMem (off, w₀ + w₁)) =
        boolSet nv (fun j ↦ blkMem Z₀ j || blkMem Z₁ j) :=
      boolSet_eq_of_forall fun j _ ↦ blkMem_add off w₀ w₁ j
    rw [he, proj_union_eq_iff]
    constructor
    · rintro ⟨h0, h1⟩; funext i
      by_cases hi : i.1 = 0
      · have hZi : Z i = blkRV T Z₀ := by dsimp only [Z]; exact ite_eq_left hi
        dsimp only; rw [hZi, blkRV, compressFin_eq_iff]; exact h0
      · have hZi : Z i = blkRV T Z₁ := by dsimp only [Z]; exact ite_eq_right hi
        dsimp only; rw [hZi, blkRV, compressFin_eq_iff]; exact h1
    · intro h
      have h0 : Z 0 ω₁ = Z 0 ω₂ := congrFun h 0
      have h1 : Z 1 ω₁ = Z 1 ω₂ := congrFun h 1
      rw [hZ0_fun, blkRV, compressFin_eq_iff] at h0
      rw [hZ1_fun, blkRV, compressFin_eq_iff] at h1
      exact ⟨h0, h1⟩
  have hGU : predUnifEq T.pmf (blkRV T G) (blkRV T U) :=
    unifEqPredHas_sound T isConst bG G U offEqGU fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems t (by rw [prod2Prems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [prod2PredHas_def]; dsimp only; rw [ite_eq_left ht]
  have hUZ : condEntropyBits T.pmf (blkRV T U) (fun ω (i : Fin 2) ↦ Z i ω) = 0 := by
    rw [← hPrems 12 (by rw [prod2Prems_eq]; omega), condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [prod2PredHas_def]; rfl) ω₁ ω₂).symm
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [prod2PredHas_def]; rfl) ω₁ ω₂).symm
    · rw [← hZall_iff ω₁ ω₂,
        boolSet_eq_of_forall (fun j _ ↦ by rw [prod2PredHas_def]; rfl :
          ∀ j < nv, prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off 12 2 j = blkMem (off, w₀ + w₁) j)]
  have hZU : condEntropyBits T.pmf (fun ω (i : Fin 2) ↦ Z i ω) (blkRV T U) = 0 := by
    rw [← hPrems 13 (by rw [prod2Prems_eq]; omega), condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · rw [← hZall_iff ω₁ ω₂,
        boolSet_eq_of_forall (fun j _ ↦ by rw [prod2PredHas_def]; rfl :
          ∀ j < nv, prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off 13 0 j = blkMem (off, w₀ + w₁) j)]
    · rw [← hZall_iff ω₁ ω₂,
        boolSet_eq_of_forall (fun j _ ↦ by rw [prod2PredHas_def]; rfl :
          ∀ j < nv, prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off 13 1 j = blkMem (off, w₀ + w₁) j)]
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [prod2PredHas_def]; rfl) ω₁ ω₂).symm
  have hY0 : predUnifEq T.pmf (blkRV T Y₀) (blkRV T Z₀) :=
    unifEqPredHas_sound T isConst b₀ Y₀ Z₀ offEq0 fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems (14 + t) (by rw [prod2Prems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [prod2PredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), show 14 + t - 14 = t by omega]
  have hY1 : predUnifEq T.pmf (blkRV T Y₁) (blkRV T Z₁) :=
    unifEqPredHas_sound T isConst b₁ Y₁ Z₁ offEq1 fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems (27 + t) (by rw [prod2Prems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [prod2PredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          show 27 + t - 27 = t by omega]
  have hMI1 : mutualInfoBits T.pmf (blkRV T Z₁) (blkRV T Z₀) = 0 := by
    rw [mutualInfoBits_def, ← hPrems 39 (by rw [prod2Prems_eq]; omega)]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · exact (blkRV_eq_iff_bit T Z₁ _ (fun j _ ↦ by rw [prod2PredHas_def]; rfl) ω₁ ω₂).symm
    · exact (blkRV_eq_iff_bit T Z₀ _ (fun j _ ↦ by rw [prod2PredHas_def]; rfl) ω₁ ω₂).symm
    · have he : boolSet nv (prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off 39 2) = ∅ := by
        rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun _ _ ↦ by rw [prod2PredHas_def]; rfl
      rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact prod2_combine hGU hUZ hZU hY0 hY1 hMI1

lemma gesqrtPredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (bY bG : ℕ) (Y G : Blk) (off : ℕ)
    (hPrems : ∀ t < gesqrtPrems, cmiBit T (gesqrtPredHas isConst bY bG Y G off t) = 0) :
    predGesqrt T.pmf (blkRV T Y) (blkRV T G) := by
  rw [predGesqrt_def]
  let wY := constWidth isConst bY
  let wG := constWidth isConst bG
  let W : Blk := (off, wG)
  let U : Blk := (off + wG, wG)
  let V : Blk := (off + 2 * wG, wY)
  let Z : Blk := (off + 2 * wG + wY, wY)
  let offEqYZ := off + 2 * wG + 2 * wY
  let offUnifW := offEqYZ + 3 * wY
  let offEqGU := offUnifW + 2 * wG
  let offEqZV := offEqGU + 3 * wG
  have hYZ : predUnifEq T.pmf (blkRV T Y) (blkRV T Z) :=
    unifEqPredHas_sound T isConst bY Y Z offEqYZ fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems t (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [gesqrtPredHas_def]; dsimp only; rw [ite_eq_left ht]
  have hW : predUnif T.pmf (blkRV T W) :=
    unifPredHas_sound T isConst bG W offUnifW fun t ht ↦ by
      rw [unifPrems_eq] at ht
      rw [← hPrems (12 + t) (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [gesqrtPredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show 12 + t - 12 = t by omega]
  have hWZ : mutualInfoBits T.pmf (blkRV T W) (blkRV T Z) = 0 :=
    cmi_eq_zero_of_mi_Pair T (blkMem W) (blkMem Z) (by
      rw [← hPrems 18 (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [gesqrtPredHas_def]; rfl)
  have hGU : predUnifEq T.pmf (blkRV T G) (blkRV T U) :=
    unifEqPredHas_sound T isConst bG G U offEqGU fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems (19 + t) (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [gesqrtPredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), show 19 + t - 19 = t by omega]
  have hUZW : condEntropyBits T.pmf (blkRV T U) (fun ω ↦ (blkRV T Z ω, blkRV T W ω)) = 0 :=
    cmi_eq_zero_of_ce_Triple T (blkMem U) (blkMem Z) (blkMem W) (by
      rw [← hPrems 31 (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [gesqrtPredHas_def]; rfl)
  have hZWU : condEntropyBits T.pmf (fun ω ↦ (blkRV T Z ω, blkRV T W ω)) (blkRV T U) = 0 := by
    rw [← hPrems 32 (by rw [gesqrtPrems_eq]; omega), condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (gesqrtPredHas isConst bY bG Y G off 32 0) =
          boolSet nv (fun j ↦ blkMem Z j || blkMem W j) :=
        boolSet_eq_of_forall fun j _ ↦ by rw [gesqrtPredHas_def]; rfl
      rw [he, proj_union_eq_iff]; simp only [Prod.mk.injEq, blkRV, compressFin_eq_iff]
    · have he : boolSet nv (gesqrtPredHas isConst bY bG Y G off 32 1) =
          boolSet nv (fun j ↦ blkMem Z j || blkMem W j) :=
        boolSet_eq_of_forall fun j _ ↦ by rw [gesqrtPredHas_def]; rfl
      rw [he, proj_union_eq_iff]; simp only [Prod.mk.injEq, blkRV, compressFin_eq_iff]
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by rw [gesqrtPredHas_def]; rfl) ω₁ ω₂).symm
  have hZV : predUnifEq T.pmf (blkRV T Z) (blkRV T V) :=
    unifEqPredHas_sound T isConst bY Z V offEqZV fun t ht ↦ by
      rw [unifEqPrems_eq] at ht
      rw [← hPrems (33 + t) (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [gesqrtPredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), show 33 + t - 33 = t by omega]
  have hUZV : condEntropyBits T.pmf (blkRV T U) (fun ω ↦ (blkRV T Z ω, blkRV T V ω)) = 0 :=
    cmi_eq_zero_of_ce_Triple T (blkMem U) (blkMem Z) (blkMem V) (by
      rw [← hPrems 45 (by rw [gesqrtPrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by rw [gesqrtPredHas_def]; rfl)
  have hcYZ := (predUnifEq_sound hYZ).2.2
  have hcGU := (predUnifEq_sound hGU).2.2
  have hcZV := (predUnifEq_sound hZV).2.2
  have hcUZW : supportCardRV T.pmf (blkRV T U) =
      supportCardRV T.pmf (fun ω ↦ (blkRV T Z ω, blkRV T W ω)) :=
    le_antisymm (supportCardRV_le_of_condEntropyBits_eq_zero hUZW)
      (supportCardRV_le_of_condEntropyBits_eq_zero hZWU)
  have hcZW_comm : supportCardRV T.pmf (fun ω ↦ (blkRV T Z ω, blkRV T W ω)) =
      supportCardRV T.pmf (fun ω ↦ (blkRV T W ω, blkRV T Z ω)) :=
    (supportCardRV_comp_equiv T.pmf _ (Equiv.prodComm _ _)).symm
  have hcZW := supportCardRV_prod_of_indep_sound hWZ
  have hcW_le : supportCardRV T.pmf (blkRV T W) ≤ supportCardRV T.pmf (blkRV T G) := by
    rw [hcGU, hcUZW, hcZW_comm, hcZW]
    exact Nat.le_mul_of_pos_right _ (supportCardRV_pos T.pmf _)
  exact ⟨blkRV T W, blkRV T U, blkRV T V, blkRV T Z, hcW_le, le_of_eq hcGU.symm,
    le_of_eq (hcYZ.trans hcZV).symm, le_of_eq hcYZ.symm, hYZ, hW, hWZ, hGU, hUZW, hZWU, hZV, hUZV⟩

lemma lePredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (bY bZ : ℕ) (Y Z : Blk) (off : ℕ)
    (hPrems : ∀ t < lePrems, cmiBit T (lePredHas isConst bY bZ Y Z off t) = 0) :
    predLe T.pmf (blkRV T Y) (blkRV T Z) := by
  rw [predLe_def]
  let bU := bY * bZ
  let wU := constWidth isConst bU
  let U : Blk := (off, wU)
  let offP := off + wU
  let offG := offP + prod2Vars isConst bY bZ bU
  have hP := prod2PredHas_sound T isConst bY bZ bU Y Z U offP fun t ht ↦ by
    rw [prod2Prems_eq] at ht
    rw [← hPrems t (by rw [lePrems_eq]; omega)]
    exact cmiBit_congr T fun s _ j _ ↦ by
      rw [lePredHas_def]; dsimp only; rw [ite_eq_left (by rw [prod2Prems_eq]; exact ht)]
  have hG := gesqrtPredHas_sound T isConst bZ bU Z U offG fun t ht ↦ by
    rw [gesqrtPrems_eq] at ht
    rw [← hPrems (prod2Prems + t) (by rw [lePrems_eq, prod2Prems_eq]; omega)]
    exact cmiBit_congr T fun s _ j _ ↦ by
      rw [lePredHas_def]; dsimp only
      rw [ite_eq_right (by rw [prod2Prems_eq]; omega),
        show prod2Prems + t - prod2Prems = t by omega]
  obtain ⟨_, _, hcU⟩ := predProd_sound hP
  rw [Fin.prod_univ_two] at hcU
  let α := Fin (Fintype.card (Fin T.cardΩ))
  have hc0 :
      supportCardRV T.pmf ((Sum.inl : α → α ⊕ α) ∘ blkRV T Y) = supportCardRV T.pmf (blkRV T Y) :=
    supportCardRV_comp_inj_map T.pmf (blkRV T Y) Sum.inl_injective
  have hc1 :
      supportCardRV T.pmf ((Sum.inr : α → α ⊕ α) ∘ blkRV T Z) = supportCardRV T.pmf (blkRV T Z) :=
    supportCardRV_comp_inj_map T.pmf (blkRV T Z) Sum.inr_injective
  have h0eq : (if (0 : Fin 2).1 = 0 then Sum.inl ∘ blkRV T Y else Sum.inr ∘ blkRV T Z) =
      (Sum.inl : α → α ⊕ α) ∘ blkRV T Y := rfl
  have h1eq : (if (1 : Fin 2).1 = 0 then Sum.inl ∘ blkRV T Y else Sum.inr ∘ blkRV T Z) =
      (Sum.inr : α → α ⊕ α) ∘ blkRV T Z := rfl
  rw [h0eq, h1eq, hc0, hc1] at hcU
  exact ⟨blkRV T U, le_of_eq hcU, hP, hG⟩

lemma unifKPredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (k : ℕ) (rk : UnifRatParams k) (rk1 : UnifRatParams (k + 1)) (B Y : Blk) (off : ℕ)
    (hBc : supportCardRV T.pmf (blkRV T B) = 2)
    (hPrems : ∀ t < unifKPrems rk.p rk.q rk1.p rk1.q,
      cmiBit T (unifKPredHas isConst k rk.p rk.q rk1.p rk1.q B Y off t) = 0) :
    predUnifK T.pmf (blkRV T B) k rk rk1 (blkRV T Y) := by
  rw [predUnifK_def]
  let bV1 := 2 ^ rk.p; let bV2 := 2 ^ rk1.p; let bW1 := k ^ rk.q; let bW2 := k ^ rk1.q
  let w2 := constWidth isConst 2
  let wV1 := constWidth isConst bV1; let wV2 := constWidth isConst bV2
  let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
  let U : Blk := (off, w2)
  let V₁ : Blk := (off + w2, wV1)
  let V₂ : Blk := (off + w2 + wV1, wV2)
  let W₁ : Blk := (off + w2 + wV1 + wV2, wW1)
  let W₂ : Blk := (off + w2 + wV1 + wV2 + wW1, wW2)
  let o0 := off + w2 + wV1 + wV2 + wW1 + wW2
  let o1 := o0 + unifEqVars isConst 2
  let o2 := o1 + unifVars isConst k
  let o3 := o2 + powVars isConst rk.p 2 bV1
  let o4 := o3 + powVars isConst rk.q k bW1
  let o5 := o4 + leVars isConst bV1 bW1
  let o6 := o5 + powVars isConst rk1.p 2 bV2
  let o7 := o6 + powVars isConst rk1.q k bW2
  let t1 := unifEqPrems
  let t2 := t1 + unifPrems
  let t3 := t2 + powPrems rk.p
  let t4 := t3 + powPrems rk.q
  let t5 := t4 + lePrems
  let t6 := t5 + powPrems rk1.p
  let t7 := t6 + powPrems rk1.q
  have hu1 : unifEqPrems = 12 := unifEqPrems_eq
  have hu2 : unifPrems = 6 := unifPrems_eq
  have hp1 : powPrems rk.p = 14 + 13 * rk.p := powPrems_eq rk.p
  have hq1 : powPrems rk.q = 14 + 13 * rk.q := powPrems_eq rk.q
  have hl0 : lePrems = 86 := lePrems_eq
  have hp2 : powPrems rk1.p = 14 + 13 * rk1.p := powPrems_eq rk1.p
  have hq2 : powPrems rk1.q = 14 + 13 * rk1.q := powPrems_eq rk1.q
  have huK : unifKPrems rk.p rk.q rk1.p rk1.q = 246 + 13 * (rk.p + rk.q + rk1.p + rk1.q) :=
    unifKPrems_eq _ _ _ _
  have hUB : predUnifEq T.pmf (blkRV T U) (blkRV T B) :=
    unifEqPredHas_sound T isConst 2 U B o0 fun t ht ↦ by
      rw [hu1] at ht
      rw [← hPrems t (by rw [huK]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [unifKPredHas_def]; dsimp only; rw [ite_eq_left (by rw [hu1]; exact ht)]
  have hY : predUnif T.pmf (blkRV T Y) :=
    unifPredHas_sound T isConst k Y o1 fun t ht ↦ by
      rw [hu2] at ht
      rw [← hPrems (t1 + t) (by dsimp only [t1]; rw [huK, hu1]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t1 + t - unifEqPrems = t := by dsimp only [t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_left (by rw [hu1, hu2]; omega), hsub]
  have hPV1 : predPow rk.p T.pmf (blkRV T U) (blkRV T V₁) :=
    powPredHas_sound T isConst rk.p 2 bV1 U V₁ o2 fun t ht ↦ by
      rw [hp1] at ht
      rw [← hPrems (t2 + t) (by dsimp only [t2, t1]; rw [huK, hu1, hu2]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t2 + t - (unifEqPrems + unifPrems) = t := by dsimp only [t2, t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_right (by rw [hu1, hu2]; omega),
        ite_eq_left (by rw [hu1, hu2, hp1]; omega), hsub]
  have hPW1 : predPow rk.q T.pmf (blkRV T Y) (blkRV T W₁) :=
    powPredHas_sound T isConst rk.q k bW1 Y W₁ o3 fun t ht ↦ by
      rw [hq1] at ht
      rw [← hPrems (t3 + t) (by dsimp only [t3, t2, t1]; rw [huK, hu1, hu2, hp1]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t3 + t - (unifEqPrems + unifPrems + powPrems rk.p) = t := by
        dsimp only [t3, t2, t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_right (by rw [hu1, hu2]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1]; omega),
        ite_eq_left (by rw [hu1, hu2, hp1, hq1]; omega), hsub]
  have hLe1 : predLe T.pmf (blkRV T V₁) (blkRV T W₁) :=
    lePredHas_sound T isConst bV1 bW1 V₁ W₁ o4 fun t ht ↦ by
      rw [hl0] at ht
      rw [← hPrems (t4 + t)
        (by dsimp only [t4, t3, t2, t1]; rw [huK, hu1, hu2, hp1, hq1]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t4 + t - (unifEqPrems + unifPrems + powPrems rk.p + powPrems rk.q) = t := by
        dsimp only [t4, t3, t2, t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_right (by rw [hu1, hu2]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1]; omega),
        ite_eq_left (by rw [hu1, hu2, hp1, hq1, hl0]; omega), hsub]
  have hPV2 : predPow rk1.p T.pmf (blkRV T U) (blkRV T V₂) :=
    powPredHas_sound T isConst rk1.p 2 bV2 U V₂ o5 fun t ht ↦ by
      rw [hp2] at ht
      rw [← hPrems (t5 + t)
        (by dsimp only [t5, t4, t3, t2, t1]; rw [huK, hu1, hu2, hp1, hq1, hl0]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub :
          t5 + t - (unifEqPrems + unifPrems + powPrems rk.p + powPrems rk.q + lePrems) = t := by
        dsimp only [t5, t4, t3, t2, t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_right (by rw [hu1, hu2]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1, hl0]; omega),
        ite_eq_left (by rw [hu1, hu2, hp1, hq1, hl0, hp2]; omega), hsub]
  have hPW2 : predPow rk1.q T.pmf (blkRV T Y) (blkRV T W₂) :=
    powPredHas_sound T isConst rk1.q k bW2 Y W₂ o6 fun t ht ↦ by
      rw [hq2] at ht
      rw [← hPrems (t6 + t)
        (by dsimp only [t6, t5, t4, t3, t2, t1]; rw [huK, hu1, hu2, hp1, hq1, hl0, hp2]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t6 + t - (unifEqPrems + unifPrems + powPrems rk.p + powPrems rk.q + lePrems +
          powPrems rk1.p) = t := by
        dsimp only [t6, t5, t4, t3, t2, t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_right (by rw [hu1, hu2]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1, hl0]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1, hl0, hp2]; omega),
        ite_eq_left (by rw [hu1, hu2, hp1, hq1, hl0, hp2, hq2]; omega), hsub]
  have hLe2 : predLe T.pmf (blkRV T W₂) (blkRV T V₂) :=
    lePredHas_sound T isConst bW2 bV2 W₂ V₂ o7 fun t ht ↦ by
      rw [hl0] at ht
      rw [← hPrems (t7 + t)
        (by dsimp only [t7, t6, t5, t4, t3, t2, t1]
            rw [huK, hu1, hu2, hp1, hq1, hl0, hp2, hq2]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t7 + t - (unifEqPrems + unifPrems + powPrems rk.p + powPrems rk.q + lePrems +
          powPrems rk1.p + powPrems rk1.q) = t := by
        dsimp only [t7, t6, t5, t4, t3, t2, t1]; omega
      rw [unifKPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu1]; omega), ite_eq_right (by rw [hu1, hu2]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1, hl0]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1, hl0, hp2]; omega),
        ite_eq_right (by rw [hu1, hu2, hp1, hq1, hl0, hp2, hq2]; omega), hsub]
  have hcU : supportCardRV T.pmf (blkRV T U) = 2 :=
    (predUnifEq_sound hUB).2.2.trans hBc
  have hcV1 : supportCardRV T.pmf (blkRV T V₁) = 2 ^ rk.p := by
    rw [(predPow_sound rk.hp_pos hPV1).2.2, hcU]
  have hcV2 : supportCardRV T.pmf (blkRV T V₂) = 2 ^ rk1.p := by
    rw [(predPow_sound rk1.hp_pos hPV2).2.2, hcU]
  have hcW1 : supportCardRV T.pmf (blkRV T W₁) = supportCardRV T.pmf (blkRV T Y) ^ rk.q :=
    (predPow_sound rk.hq_pos hPW1).2.2
  have hcW2 : supportCardRV T.pmf (blkRV T W₂) = supportCardRV T.pmf (blkRV T Y) ^ rk1.q :=
    (predPow_sound rk1.hq_pos hPW2).2.2
  exact ⟨blkRV T U, blkRV T V₁, blkRV T V₂, blkRV T W₁, blkRV T W₂,
    le_of_eq hcU, le_of_eq hcV1, le_of_eq hcV2, le_of_eq hcW1, le_of_eq hcW2,
    hUB, hY, hPV1, hPW1, hLe1, hPV2, hPW2, hLe2⟩

lemma flipPredHas_sound {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (B F G₁ G₂ : Blk) (off : ℕ) (hBc : supportCardRV T.pmf (blkRV T B) = 2)
    (hPrems : ∀ t < flipPrems, cmiBit T (flipPredHas isConst B F G₁ G₂ off t) = 0) :
    predFlip T.pmf (blkRV T B) (blkRV T F) (blkRV T G₁) (blkRV T G₂) := by
  rw [predFlip_def]
  let w4 := constWidth isConst 4; let w3 := constWidth isConst 3
  let U : Blk := (off, w4)
  let Z₁ : Blk := (off + w4, w3)
  let Z₂ : Blk := (off + w4 + w3, w3)
  let o0 := off + w4 + w3 + w3
  let o1 := o0 + unifKVars isConst 4 5 3 9 4
  let o2 := o1 + unifKVars isConst 2 1 2 3 2
  let o3 := o2 + unifKVars isConst 3 3 2 5 3
  let t1 := unifKPrems 5 3 9 4
  let t2 := t1 + unifKPrems 1 2 3 2
  let t3 := t2 + 2
  let t4 := t3 + unifKPrems 3 2 5 3 + 2
  have hu4 : unifKPrems 5 3 9 4 = 519 := by rw [unifKPrems_eq]
  have hu2 : unifKPrems 1 2 3 2 = 350 := by rw [unifKPrems_eq]
  have hu3 : unifKPrems 3 2 5 3 = 415 := by rw [unifKPrems_eq]
  have ht1 : t1 = 519 := hu4
  have ht2 : t2 = 869 := by dsimp only [t2]; rw [ht1, hu2]
  have ht3 : t3 = 871 := by dsimp only [t3]; rw [ht2]
  have ht4 : t4 = 1288 := by dsimp only [t4]; rw [ht3, hu3]
  have hfl : flipPrems = 1705 := flipPrems_val
  have h4p : unifRat4.p = 5 := rfl; have h4q : unifRat4.q = 3 := rfl
  have h5p : unifRat5.p = 9 := rfl; have h5q : unifRat5.q = 4 := rfl
  have h2p : unifRat2.p = 1 := rfl; have h2q : unifRat2.q = 2 := rfl
  have h3p : unifRat3.p = 3 := rfl; have h3q : unifRat3.q = 2 := rfl
  have hU : predUnifK T.pmf (blkRV T B) 4 unifRat4 unifRat5 (blkRV T U) :=
    unifKPredHas_sound T isConst 4 unifRat4 unifRat5 B U o0 hBc fun t ht ↦ by
      rw [h4p, h4q, h5p, h5q, hu4] at ht
      rw [← hPrems t (by rw [hfl]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_left (by rw [hu4]; omega), h4p, h4q, h5p, h5q]
  have hF : predUnifK T.pmf (blkRV T B) 2 unifRat2 unifRat3 (blkRV T F) :=
    unifKPredHas_sound T isConst 2 unifRat2 unifRat3 B F o1 hBc fun t ht ↦ by
      rw [h2p, h2q, h3p, h3q, hu2] at ht
      rw [← hPrems (t1 + t) (by rw [hfl, ht1]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t1 + t - unifKPrems 5 3 9 4 = t := by dsimp only [t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [hu4]; omega), ite_eq_left (by rw [hu4, hu2]; omega),
        hsub, h2p, h2q, h3p, h3q]
  have hFGG_U : condEntropyBits T.pmf
      (fun ω ↦ (blkRV T F ω, blkRV T G₁ ω, blkRV T G₂ ω)) (blkRV T U) = 0 := by
    rw [← hPrems t2 (by rw [hfl, ht2]; omega), condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · have he : boolSet nv (flipPredHas isConst B F G₁ G₂ off t2 0) =
          boolSet nv (fun j ↦ blkMem F j || blkMem G₁ j || blkMem G₂ j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [flipPredHas_def]; dsimp only
          rw [ite_eq_right (by rw [ht2, hu4]; omega),
            ite_eq_right (by rw [ht2, hu4, hu2]; omega),
            ite_eq_left (by rw [ht2, hu4, hu2]), ite_eq_left (by decide)]
      rw [he, proj_union3_eq_iff]; simp only [Prod.mk.injEq, blkRV, compressFin_eq_iff]
    · have he : boolSet nv (flipPredHas isConst B F G₁ G₂ off t2 1) =
          boolSet nv (fun j ↦ blkMem F j || blkMem G₁ j || blkMem G₂ j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [flipPredHas_def]; dsimp only
          rw [ite_eq_right (by rw [ht2, hu4]; omega),
            ite_eq_right (by rw [ht2, hu4, hu2]; omega),
            ite_eq_left (by rw [ht2, hu4, hu2]), ite_eq_left (by decide)]
      rw [he, proj_union3_eq_iff]; simp only [Prod.mk.injEq, blkRV, compressFin_eq_iff]
    · refine (blkRV_eq_iff_bit T U _ (fun j _ ↦ ?_) ω₁ ω₂).symm
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht2, hu4]; omega),
        ite_eq_right (by rw [ht2, hu4, hu2]; omega),
        ite_eq_left (by rw [ht2, hu4, hu2])]
      rfl
  have hcmi : condMutualInfoBits T.pmf (blkRV T G₁) (blkRV T G₂) (blkRV T F) = 0 := by
    rw [← hPrems (t2 + 1) (by rw [hfl, ht2]; omega)]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · exact (blkRV_eq_iff_bit T G₁ _ (fun j _ ↦ by
        rw [flipPredHas_def]; dsimp only
        rw [ite_eq_right (by rw [ht2, hu4]; omega),
          ite_eq_right (by rw [ht2, hu4, hu2]; omega),
          ite_eq_right (by rw [ht2, hu4, hu2]; omega),
          ite_eq_left (by rw [ht2, hu4, hu2])]; rfl) ω₁ ω₂).symm
    · exact (blkRV_eq_iff_bit T G₂ _ (fun j _ ↦ by
        rw [flipPredHas_def]; dsimp only
        rw [ite_eq_right (by rw [ht2, hu4]; omega),
          ite_eq_right (by rw [ht2, hu4, hu2]; omega),
          ite_eq_right (by rw [ht2, hu4, hu2]; omega),
          ite_eq_left (by rw [ht2, hu4, hu2])]; rfl) ω₁ ω₂).symm
    · exact (blkRV_eq_iff_bit T F _ (fun j _ ↦ by
        rw [flipPredHas_def]; dsimp only
        rw [ite_eq_right (by rw [ht2, hu4]; omega),
          ite_eq_right (by rw [ht2, hu4, hu2]; omega),
          ite_eq_right (by rw [ht2, hu4, hu2]; omega),
          ite_eq_left (by rw [ht2, hu4, hu2])]; rfl) ω₁ ω₂).symm
  have hZ1 : predUnifK T.pmf (blkRV T B) 3 unifRat3 unifRat4 (blkRV T Z₁) :=
    unifKPredHas_sound T isConst 3 unifRat3 unifRat4 B Z₁ o2 hBc fun t ht ↦ by
      rw [h3p, h3q, h4p, h4q, hu3] at ht
      rw [← hPrems (t3 + t) (by rw [hfl, ht3]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub : t3 + t - (unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2) = t := by
        dsimp only [t3, t2, t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht3, hu4]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2]; omega),
        ite_eq_left (by rw [ht3, hu4, hu2, hu3]; omega),
        hsub, ite_eq_left (by rw [hu3]; exact ht), h3p, h3q, h4p, h4q]
  have hi1 : mutualInfoBits T.pmf (blkRV T Z₁) (blkRV T G₁) = 0 :=
    cmi_eq_zero_of_mi_Pair T (blkMem Z₁) (blkMem G₁) (by
      rw [← hPrems (t3 + unifKPrems 3 2 5 3) (by rw [hfl, ht3, hu3]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      symm
      have hsub : t3 + unifKPrems 3 2 5 3 - (unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2) =
          unifKPrems 3 2 5 3 := by
        dsimp only [t3, t2, t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht3, hu4, hu3]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2, hu3]; omega),
        ite_eq_left (by rw [ht3, hu4, hu2, hu3]; omega),
        hsub, ite_eq_right (by omega), ite_eq_left rfl])
  have hU1 : condEntropyBits T.pmf (blkRV T U) (fun ω ↦ (blkRV T G₁ ω, blkRV T Z₁ ω)) = 0 :=
    cmi_eq_zero_of_ce_Triple T (blkMem U) (blkMem G₁) (blkMem Z₁) (by
      rw [← hPrems (t3 + unifKPrems 3 2 5 3 + 1) (by rw [hfl, ht3, hu3]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      symm
      have hsub : t3 + unifKPrems 3 2 5 3 + 1 - (unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2) =
          unifKPrems 3 2 5 3 + 1 := by
        dsimp only [t3, t2, t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht3, hu4, hu3]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht3, hu4, hu2, hu3]; omega),
        ite_eq_left (by rw [ht3, hu4, hu2, hu3]; omega),
        hsub, ite_eq_right (by omega), ite_eq_right (by omega)])
  have hZ2 : predUnifK T.pmf (blkRV T B) 3 unifRat3 unifRat4 (blkRV T Z₂) :=
    unifKPredHas_sound T isConst 3 unifRat3 unifRat4 B Z₂ o3 hBc fun t ht ↦ by
      rw [h3p, h3q, h4p, h4q, hu3] at ht
      rw [← hPrems (t4 + t) (by rw [hfl, ht4]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      have hsub :
          t4 + t - (unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2 + unifKPrems 3 2 5 3 + 2) = t := by
        dsimp only [t4, t3, t2, t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht4, hu4]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        hsub, ite_eq_left (by rw [hu3]; exact ht), h3p, h3q, h4p, h4q]
  have hi2 : mutualInfoBits T.pmf (blkRV T Z₂) (blkRV T G₂) = 0 :=
    cmi_eq_zero_of_mi_Pair T (blkMem Z₂) (blkMem G₂) (by
      rw [← hPrems (t4 + unifKPrems 3 2 5 3) (by rw [hfl, ht4, hu3]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      symm
      have hsub : t4 + unifKPrems 3 2 5 3 -
          (unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2 + unifKPrems 3 2 5 3 + 2) =
          unifKPrems 3 2 5 3 := by
        dsimp only [t4, t3, t2, t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht4, hu4, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        hsub, ite_eq_right (by omega), ite_eq_left rfl])
  have hU2 : condEntropyBits T.pmf (blkRV T U) (fun ω ↦ (blkRV T G₂ ω, blkRV T Z₂ ω)) = 0 :=
    cmi_eq_zero_of_ce_Triple T (blkMem U) (blkMem G₂) (blkMem Z₂) (by
      rw [← hPrems (t4 + unifKPrems 3 2 5 3 + 1) (by rw [hfl, ht4, hu3]; omega)]
      refine cmiBit_congr T fun s _ j _ ↦ ?_
      symm
      have hsub : t4 + unifKPrems 3 2 5 3 + 1 -
          (unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2 + unifKPrems 3 2 5 3 + 2) =
          unifKPrems 3 2 5 3 + 1 := by
        dsimp only [t4, t3, t2, t1]; omega
      rw [flipPredHas_def]; dsimp only
      rw [ite_eq_right (by rw [ht4, hu4, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        ite_eq_right (by rw [ht4, hu4, hu2, hu3]; omega),
        hsub, ite_eq_right (by omega), ite_eq_right (by omega)])
  exact ⟨blkRV T U, blkRV T Z₁, blkRV T Z₂,
    le_of_eq (predUnifK_sound hBc hU).2,
    le_of_eq (predUnifK_sound hBc hZ1).2,
    le_of_eq (predUnifK_sound hBc hZ2).2,
    hU, hF, hFGG_U, hcmi, hZ1, hi1, hU1, hZ2, hi2, hU2⟩

lemma satBasePredHas_sound {nv k : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (kU : ℕ) (rk : UnifRatParams kU) (rk1 : UnifRatParams (kU + 1))
    (B F : Blk) (eHas sHas sbHas : ℕ → Bool) (off : ℕ)
    {αE αV αVb : Type*} [Fintype αE] [Fintype αV] [Fintype αVb]
    {S Sbar : Finset (Fin k)} {E : Fin T.cardΩ → αE}
    {V : Fin T.cardΩ → Fin k → αV} {Vb : Fin T.cardΩ → Fin k → αVb}
    (hBc : supportCardRV T.pmf (blkRV T B) = 2)
    (hE_iff : ∀ ω₁ ω₂, T.proj (boolSet nv eHas) ω₁ = T.proj (boolSet nv eHas) ω₂ ↔ E ω₁ = E ω₂)
    (hS_iff : ∀ ω₁ ω₂, T.proj (boolSet nv sHas) ω₁ = T.proj (boolSet nv sHas) ω₂ ↔
      maskRV V S ω₁ = maskRV V S ω₂)
    (hSb_iff : ∀ ω₁ ω₂, T.proj (boolSet nv sbHas) ω₁ = T.proj (boolSet nv sbHas) ω₂ ↔
      maskRV Vb Sbar ω₁ = maskRV Vb Sbar ω₂)
    (hPrems : ∀ t < satBasePrems rk.p rk.q rk1.p rk1.q,
      cmiBit T (satBasePredHas isConst kU rk.p rk.q rk1.p rk1.q B F eHas sHas sbHas off t) = 0) :
    predSatBase T.pmf (blkRV T B) kU rk rk1 S Sbar E V Vb (blkRV T F) := by
  rw [predSatBase_def]
  let wU := constWidth isConst kU
  let U : Blk := (off, wU)
  let o0 := off + wU
  let t1 := unifKPrems rk.p rk.q rk1.p rk1.q
  have hUK : predUnifK T.pmf (blkRV T B) kU rk rk1 (blkRV T U) :=
    unifKPredHas_sound T isConst kU rk rk1 B U o0 hBc fun t ht ↦ by
      rw [← hPrems t (by rw [satBasePrems_eq]; omega)]
      exact cmiBit_congr T fun s _ j _ ↦ by
        rw [satBasePredHas_def]; dsimp only; rw [ite_eq_left ht]
  have hMI : mutualInfoBits T.pmf (blkRV T U)
      (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) = 0 := by
    rw [mutualInfoBits_def, ← hPrems t1 (by rw [satBasePrems_eq]; omega)]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · exact (blkRV_eq_iff_bit T U _ (fun j _ ↦ by
        rw [satBasePredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left rfl]; rfl) ω₁ ω₂).symm
    · have he : boolSet nv (satBasePredHas isConst kU rk.p rk.q rk1.p rk1.q
          B F eHas sHas sbHas off t1 1) = boolSet nv (fun j ↦ eHas j || sHas j || sbHas j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [satBasePredHas_def]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_left rfl]; rfl
      rw [he, proj_union3_eq_iff]
      simp only [Prod.mk.injEq, ← hE_iff ω₁ ω₂, ← hS_iff ω₁ ω₂, ← hSb_iff ω₁ ω₂]
    · have he : boolSet nv (satBasePredHas isConst kU rk.p rk.q rk1.p rk1.q
          B F eHas sHas sbHas off t1 2) = ∅ := by
        rw [← boolSet_false nv]
        exact boolSet_eq_of_forall fun j _ ↦ by
          rw [satBasePredHas_def]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_left rfl]; rfl
      rw [he]; exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hCE : condEntropyBits T.pmf (blkRV T F)
      (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, blkRV T U ω)) = 0 := by
    rw [← hPrems (t1 + 1) (by rw [satBasePrems_eq]; omega),
      condEntropyBits_eq_condMutualInfoBits_self]
    refine cmi_congr_of_eq_iff (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_) (fun ω₁ ω₂ ↦ ?_)
    · exact (blkRV_eq_iff_bit T F _ (fun j _ ↦ by
        rw [satBasePredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl) ω₁ ω₂).symm
    · exact (blkRV_eq_iff_bit T F _ (fun j _ ↦ by
        rw [satBasePredHas_def]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl) ω₁ ω₂).symm
    · have he : boolSet nv (satBasePredHas isConst kU rk.p rk.q rk1.p rk1.q
          B F eHas sHas sbHas off (t1 + 1) 2) =
          boolSet nv (fun j ↦ sHas j || sbHas j || eHas j || blkMem U j) :=
        boolSet_eq_of_forall fun j _ ↦ by
          rw [satBasePredHas_def]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      rw [he, proj_union4_eq_iff]
      simp only [Prod.mk.injEq, blkRV, compressFin_eq_iff, ← hS_iff ω₁ ω₂, ← hSb_iff ω₁ ω₂,
        ← hE_iff ω₁ ω₂]
  exact ⟨blkRV T U, le_of_eq (predUnifK_sound hBc hUK).2, hUK, hMI, hCE⟩

end GadgetSound

end Papers.arxiv_2408_02550
