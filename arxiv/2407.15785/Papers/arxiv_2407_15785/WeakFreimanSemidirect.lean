module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15785.SemidirectRectification
public import PaperLib.GroupTheory.Sequenceable.ProductInt

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Weak Freiman Isomorphisms and Sequenceability for Direct Products and Cyclic Groups

Formalization of the tightened rectification theorems and cyclic subset-sequenceability improvement:
- `exists_areFullWeakMulFreimanIso_prod_int`, `exists_areFullWeakAddFreimanIso_prod_int`, and
  `exists_areFullWeakAddFreimanIso_zmod_int`: tightened `|S|! / 2` prime-factor bound for direct
  products and cyclic groups `ZMod m`.
- `seqZ_finset` and `isAddSubsetSequenceable_zmod_of_primeFactors_gt`: unconditional subset
  sequenceability in `ℤ` and in `ZMod m` when every prime factor of `m` exceeds `|S|! / 2`.
-/

public section

namespace Papers.arxiv_2407_15785

section DirectProductAndCyclic

open Multiplicative (toAdd ofAdd)

private lemma toAdd_list_prod {A : Type*} [AddMonoid A] (l : List (Multiplicative A)) :
    toAdd l.prod = (l.map toAdd).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private def semidirectOneMulEquivProd (N H : Type*) [Group N] [Group H] :
    N ⋊[(1 : H →* MulAut N)] H ≃* N × H where
  toFun x := (x.left, x.right)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def semidirectSignLiftOneMulEquivProd (m : ℕ) (H : Type*) [Group H] :
    (Multiplicative ℤ) ⋊[signLift (1 : H →* MulAut (Multiplicative (ZMod m)))
      hasSignAction_one] H ≃* (Multiplicative ℤ) × H where
  toFun x := (x.left, x.right)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      signLift_apply_of_eq_one]

/-- Tightened rectification for direct products `(Multiplicative (ZMod m)) × H`: if all prime
factors of `m` exceed `S.card! / 2`, then `S` is full weakly Freiman isomorphic to a `1`-free
subset of `(Multiplicative ℤ) × H`. -/
theorem exists_areFullWeakMulFreimanIso_prod_int {m : ℕ} {H : Type*} [Group H]
    (S : Finset ((Multiplicative (ZMod m)) × H)) (h1 : (1 : _) ∉ S)
    (hm : ∀ p ∈ m.primeFactors, S.card.factorial / 2 < p) :
    ∃ S' : Finset ((Multiplicative ℤ) × H),
      (1 : _) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakMulFreimanIso (S : Set ((Multiplicative (ZMod m)) × H))
          (S' : Set ((Multiplicative ℤ) × H)) := by
  classical
  let e₁ : (Multiplicative (ZMod m)) ⋊[(1 : H →* MulAut (Multiplicative (ZMod m)))] H ≃*
      (Multiplicative (ZMod m)) × H := semidirectOneMulEquivProd _ _
  let S₁ := S.image e₁.symm
  have hS₁_card : S₁.card = S.card := Finset.card_image_of_injective S e₁.symm.injective
  have h1₁ : (1 : _) ∉ S₁ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
    exact h1 ((e₁.symm.injective (hw1.trans (map_one e₁.symm).symm)) ▸ hwS)
  have hbound : ∀ (n : ℕ), n ≤ S₁.card → ∀ (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, ∃ h : H, A i j = 0 ∨ A i j =
        signCoeff (1 : H →* MulAut (Multiplicative (ZMod m))) h) →
      A.det ≠ 0 → A.det.natAbs ≤ 1 ∨ A.det.natAbs ≤ S₁.card.factorial / 2 := by
    intro n hn A hA hne
    have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := by
      intro i j
      rcases hA i j with ⟨h, h0 | h1⟩
      · exact Or.inl h0
      · exact Or.inr (by simpa [signCoeff_of_eq_one] using h1)
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · left
        rw [Matrix.det_isEmpty]
        decide
      · left
        rw [Matrix.det_fin_one] at hne ⊢
        rcases h01 0 0 with h0 | h1
        · exact absurd h0 hne
        · simp [h1]
    · right
      have habs := abs_det_le_factorial_div_two hn2 A h01
      have hnat : A.det.natAbs ≤ n.factorial / 2 := by
        rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
        refine habs.trans ?_
        have hdvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) hn2
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Nat.mul_div_right q (by omega)]
        push_cast
        omega
      exact hnat.trans (Nat.div_le_div_right (Nat.factorial_le hn))
  obtain ⟨S₂, h1₂, hcard₂, hiso₂⟩ :=
    exists_areFullWeakMulFreimanIso_semidirect_int_aux
      (1 : H →* MulAut (Multiplicative (ZMod m))) hasSignAction_one S₁ h1₁
      (S₁.card.factorial / 2) (hS₁_card ▸ hm) hbound
  let e₂ := semidirectSignLiftOneMulEquivProd m H
  let S' := S₂.image e₂
  refine ⟨S', ?_, (Finset.card_image_of_injective S₂ e₂.injective).trans
    (hcard₂.trans hS₁_card), ?_⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
    exact h1₂ ((e₂.injective (hw1.trans (map_one e₂).symm)) ▸ hwS)
  · have himg₁ : (e₁.symm '' (S : Set ((Multiplicative (ZMod m)) × H))) =
        (S₁ : Set ((Multiplicative (ZMod m)) ⋊[(1 : H →*
          MulAut (Multiplicative (ZMod m)))] H)) := by
      ext
      simp [S₁]
    have himg₂ : (e₂ '' (S₂ : Set ((Multiplicative ℤ) ⋊[signLift
        (1 : H →* MulAut (Multiplicative (ZMod m))) hasSignAction_one] H))) =
        (S' : Set ((Multiplicative ℤ) × H)) := by ext; simp [S']
    have h₁ : AreFullWeakMulFreimanIso (S : Set ((Multiplicative (ZMod m)) × H))
        (S₁ : Set ((Multiplicative (ZMod m)) ⋊[(1 : H →*
          MulAut (Multiplicative (ZMod m)))] H)) := by
      rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
      exact ⟨e₁.symm, himg₁ ▸ MulEquiv.isWeakMulFreimanIso S.card e₁.symm _⟩
    have h₂ : AreFullWeakMulFreimanIso
        (S₂ : Set ((Multiplicative ℤ) ⋊[signLift (1 : H →* MulAut (Multiplicative (ZMod m)))
          hasSignAction_one] H))
        (S' : Set ((Multiplicative ℤ) × H)) := by
      rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
      exact ⟨e₂, himg₂ ▸ MulEquiv.isWeakMulFreimanIso S₂.card e₂ _⟩
    exact h₁.trans (hiso₂.trans h₂)

private lemma areFullWeakAddFreimanIso_of_multiplicative {A B : Type*} [AddMonoid A] [AddMonoid B]
    {S : Set A} {S' : Set B}
    (h : AreFullWeakMulFreimanIso (ofAdd '' S) (ofAdd '' S')) :
    AreFullWeakAddFreimanIso S S' := by
  rw [areFullWeakMulFreimanIso_iff, areWeakMulFreimanIso_iff] at h
  obtain ⟨φ, hφ⟩ := h
  rw [areFullWeakAddFreimanIso_iff, areWeakAddFreimanIso_iff]
  refine ⟨toAdd ∘ φ ∘ ofAdd, isWeakAddFreimanIso_iff _ _ _ _ |>.mpr ⟨?_, ?_⟩⟩
  · have hbij := hφ.bijOn
    refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem : φ (ofAdd a) ∈ ofAdd '' S' := hbij.mapsTo ⟨a, ha, rfl⟩
      rcases hmem with ⟨b, hb, hbe⟩
      simpa [← hbe] using hb
    · exact ofAdd.injective (hbij.injOn ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩ (congrArg ofAdd heq))
    · obtain ⟨y, ⟨a, ha, rfl⟩, hy⟩ := hbij.surjOn ⟨b, hb, rfl⟩
      exact ⟨a, ha, congrArg toAdd hy⟩
  · intro ℓ hℓ a hinj ha
    have hℓ' : ℓ ≤ (ofAdd '' S).ncard := by
      simpa [Set.ncard_image_of_injective _ ofAdd.injective] using hℓ
    have hinj' : Function.Injective (ofAdd ∘ a) := ofAdd.injective.comp hinj
    have ha' : ∀ i, (ofAdd ∘ a) i ∈ ofAdd '' S := fun i ↦ ⟨a i, ha i, rfl⟩
    have hiff := hφ.map_prod_eq_one_iff hℓ' hinj' ha'
    have hL : (List.ofFn (φ ∘ (ofAdd ∘ a))).prod = 1 ↔
        (List.ofFn ((toAdd ∘ φ ∘ ofAdd) ∘ a)).sum = 0 := by
      rw [← toAdd.injective.eq_iff, toAdd_one, toAdd_list_prod, List.map_ofFn]
      rfl
    have hR : (List.ofFn (ofAdd ∘ a)).prod = 1 ↔ (List.ofFn a).sum = 0 := by
      rw [← toAdd.injective.eq_iff, toAdd_one, toAdd_list_prod, List.map_ofFn]
      rfl
    rw [← hL, ← hR]
    exact hiff

/-- Additive weak Freiman rectification for direct products `ZMod m × H`: if all prime factors
of `m` exceed `S.card! / 2`, then `S` is additively full weakly Freiman isomorphic to a `0`-free
subset of `ℤ × H`. -/
theorem exists_areFullWeakAddFreimanIso_prod_int {m : ℕ} {H : Type*} [AddGroup H]
    (S : Finset (ZMod m × H)) (h0 : (0 : ZMod m × H) ∉ S)
    (hm : ∀ p ∈ m.primeFactors, S.card.factorial / 2 < p) :
    ∃ S' : Finset (ℤ × H),
      (0 : ℤ × H) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakAddFreimanIso (S : Set (ZMod m × H)) (S' : Set (ℤ × H)) := by
  classical
  let f₁ : ZMod m × H → Multiplicative (ZMod m) × Multiplicative H :=
    fun p ↦ (ofAdd p.1, ofAdd p.2)
  have hf₁_inj : Function.Injective f₁ := fun a b h ↦ by
    ext
    · exact ofAdd.injective (congrArg Prod.fst h)
    · exact ofAdd.injective (congrArg Prod.snd h)
  let S₁ := S.image f₁
  have hS₁_card : S₁.card = S.card := Finset.card_image_of_injective S hf₁_inj
  have h1₁ : (1 : _) ∉ S₁ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw1⟩
    have hw0 : w = 0 := by
      ext
      · exact ofAdd.injective (congrArg Prod.fst hw1)
      · exact ofAdd.injective (congrArg Prod.snd hw1)
    exact h0 (hw0 ▸ hwS)
  obtain ⟨S₂, h1₂, hcard₂, hiso₂⟩ :=
    exists_areFullWeakMulFreimanIso_prod_int S₁ h1₁ (hS₁_card ▸ hm)
  let f₂ : Multiplicative ℤ × Multiplicative H → ℤ × H := fun p ↦ (toAdd p.1, toAdd p.2)
  have hf₂_inj : Function.Injective f₂ := fun a b h ↦ by
    ext
    · exact toAdd.injective (congrArg Prod.fst h)
    · exact toAdd.injective (congrArg Prod.snd h)
  let S' := S₂.image f₂
  refine ⟨S', ?_, (Finset.card_image_of_injective S₂ hf₂_inj).trans (hcard₂.trans hS₁_card), ?_⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw0⟩
    have hw1 : w = 1 := by
      ext
      · exact toAdd.injective (congrArg Prod.fst hw0)
      · exact toAdd.injective (congrArg Prod.snd hw0)
    exact h1₂ (hw1 ▸ hwS)
  · let e₁ : Multiplicative (ZMod m × H) ≃* Multiplicative (ZMod m) × Multiplicative H :=
      { toFun := fun x ↦ f₁ (toAdd x)
        invFun := fun y ↦ ofAdd (toAdd y.1, toAdd y.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let e₂ : Multiplicative ℤ × Multiplicative H ≃* Multiplicative (ℤ × H) :=
      { toFun := fun y ↦ ofAdd (f₂ y)
        invFun := fun x ↦ (ofAdd (toAdd x).1, ofAdd (toAdd x).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have himg₁ : (e₁ '' (ofAdd '' (S : Set (ZMod m × H)))) =
        (S₁ : Set (Multiplicative (ZMod m) × Multiplicative H)) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_image, S₁, f₁]
      constructor
      · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, h⟩
        exact ⟨(a, b), hab, h⟩
      · rintro ⟨⟨a, b⟩, hab, h⟩
        exact ⟨ofAdd (a, b), ⟨(a, b), hab, rfl⟩, h⟩
    have himg₂ : (e₂ '' (S₂ : Set (Multiplicative ℤ × Multiplicative H))) =
        (ofAdd '' (S' : Set (ℤ × H))) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_image, S', f₂]
      constructor
      · rintro ⟨⟨y₁, y₂⟩, hy, rfl⟩
        exact ⟨(toAdd y₁, toAdd y₂), ⟨(y₁, y₂), hy, rfl⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨y₁, y₂⟩, hy, hy_eq⟩, h⟩
        exact ⟨(y₁, y₂), hy, (congrArg ofAdd hy_eq).trans h⟩
    have h₁ : AreFullWeakMulFreimanIso (ofAdd '' (S : Set (ZMod m × H)))
        (S₁ : Set (Multiplicative (ZMod m) × Multiplicative H)) := by
      rw [areFullWeakMulFreimanIso_iff, Set.ncard_image_of_injective _ ofAdd.injective,
        Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
      exact ⟨e₁, himg₁ ▸ MulEquiv.isWeakMulFreimanIso S.card e₁ _⟩
    have h₂ : AreFullWeakMulFreimanIso (S₂ : Set (Multiplicative ℤ × Multiplicative H))
        (ofAdd '' (S' : Set (ℤ × H))) := by
      rw [areFullWeakMulFreimanIso_iff, Set.ncard_coe_finset, areWeakMulFreimanIso_iff]
      exact ⟨e₂, himg₂ ▸ MulEquiv.isWeakMulFreimanIso S₂.card e₂ _⟩
    exact areFullWeakAddFreimanIso_of_multiplicative (h₁.trans (hiso₂.trans h₂))

/-- Additive weak Freiman rectification for cyclic groups `ZMod m`: if all prime factors of `m`
exceed `S.card! / 2`, then `S` is additively full weakly Freiman isomorphic to a `0`-free subset
of `ℤ`. -/
theorem exists_areFullWeakAddFreimanIso_zmod_int {m : ℕ} (S : Finset (ZMod m))
    (h0 : (0 : ZMod m) ∉ S) (hm : ∀ p ∈ m.primeFactors, S.card.factorial / 2 < p) :
    ∃ S' : Finset ℤ,
      (0 : ℤ) ∉ S' ∧ S'.card = S.card ∧
        AreFullWeakAddFreimanIso (S : Set (ZMod m)) (S' : Set ℤ) := by
  let eZ : ZMod m ≃+ ZMod m × PUnit.{1} :=
    { toFun := fun x ↦ (x, PUnit.unit)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eInt : ℤ × PUnit.{1} ≃+ ℤ :=
    { toFun := fun p ↦ p.1
      invFun := fun z ↦ (z, PUnit.unit)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let S₁ := S.image eZ
  have hS₁_card : S₁.card = S.card := Finset.card_image_of_injective S eZ.injective
  have h0₁ : (0 : ZMod m × PUnit.{1}) ∉ S₁ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw0⟩
    exact h0 ((eZ.injective (hw0.trans (map_zero eZ).symm)) ▸ hwS)
  obtain ⟨S₂, h0₂, hcard₂, hiso₂⟩ :=
    exists_areFullWeakAddFreimanIso_prod_int S₁ h0₁ (hS₁_card ▸ hm)
  let S' := S₂.image eInt
  refine ⟨S', ?_, (Finset.card_image_of_injective S₂ eInt.injective).trans
    (hcard₂.trans hS₁_card), ?_⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw0⟩
    exact h0₂ ((eInt.injective (hw0.trans (map_zero eInt).symm)) ▸ hwS)
  · have himg₁ : (eZ '' (S : Set (ZMod m))) = (S₁ : Set (ZMod m × PUnit.{1})) := by
      ext; simp [S₁]
    have himg₂ : (eInt '' (S₂ : Set (ℤ × PUnit.{1}))) = (S' : Set ℤ) := by
      ext; simp [S']
    have h₁ : AreFullWeakAddFreimanIso (S : Set (ZMod m)) (S₁ : Set (ZMod m × PUnit.{1})) := by
      rw [areFullWeakAddFreimanIso_iff, Set.ncard_coe_finset, areWeakAddFreimanIso_iff]
      exact ⟨eZ, himg₁ ▸ AddEquiv.isWeakAddFreimanIso S.card eZ (S : Set (ZMod m))⟩
    have h₂ : AreFullWeakAddFreimanIso (S₂ : Set (ℤ × PUnit.{1})) (S' : Set ℤ) := by
      rw [areFullWeakAddFreimanIso_iff, Set.ncard_coe_finset, areWeakAddFreimanIso_iff]
      exact ⟨eInt, himg₂ ▸ AddEquiv.isWeakAddFreimanIso S₂.card eInt (S₂ : Set (ℤ × PUnit.{1}))⟩
    exact h₁.trans (hiso₂.trans h₂)

end DirectProductAndCyclic

section Sequenceability

/-- Every finite subset of `ℤ \ {0}` is additively subset-sequenceable. -/
theorem seqZ_finset (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S) : IsAddSubsetSequenceable (S : Set ℤ) :=
  Finset.isAddSubsetSequenceable_int S h0

/-- Any `0`-free finite subset `S ⊆ ZMod m` is additively subset-sequenceable whenever every prime
factor of `m` exceeds `S.card! / 2`. -/
theorem isAddSubsetSequenceable_zmod_of_primeFactors_gt (m : ℕ) (S : Finset (ZMod m))
    (h0 : (0 : ZMod m) ∉ S) (hm : ∀ p ∈ m.primeFactors, S.card.factorial / 2 < p) :
    IsAddSubsetSequenceable (S : Set (ZMod m)) := by
  obtain ⟨S', h0', _, hiso⟩ := exists_areFullWeakAddFreimanIso_zmod_int S h0 hm
  exact hiso.isAddSubsetSequenceable_iff.mpr (seqZ_finset S' h0')

end Sequenceability

end Papers.arxiv_2407_15785
