module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Variance reduction in
   Texas hold'em and in video poker", arXiv:2409.03607, https://arxiv.org/abs/2409.03607.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_03607.PokerHands

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Dedup

/-!
# Suit-Permutation Orbit Counting for Card Subsets

This module formalizes Burnside's lemma orbit counting on `k`-element subsets of `Suit × α`
under `Equiv.Perm Suit`, reducing the group sum to a 24-term sum over `allDistinct4TuplesList`.

## Main declarations

- `KSubset`, `permSuitOn`, `instMulActionKSubset`: action of `Equiv.Perm Suit` on `k`-element
  subsets of `Suit × α`.
- `allDistinct4TuplesList`, `perm4Tuple`, `perm4TupleEquiv`: explicit 24-element equivalence with
  `Equiv.Perm Suit`.
- `tupleOrbitCount`, `card_orbitRel_KSubset_mul_24`: Burnside orbit-counting formula expressing
  `Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset α k))) * 24` as a direct
  24-term sum over `allDistinct4Tuples`.

## Axioms and verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `sorry`, extra axioms, or `native_decide`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_03607

open Finset

section OrbitCounting

/-- A `k`-element subset of `Suit × α`. -/
abbrev KSubset (α : Type*) (k : ℕ) : Type _ :=
  {S : Finset (Suit × α) // S.card = k}

/-- Permutation of suits lifted to `Suit × α`. -/
@[expose] def permSuitOn {α : Type*} (σ : Equiv.Perm Suit) : Equiv.Perm (Suit × α) where
  toFun c := (σ c.1, c.2)
  invFun c := (σ.symm c.1, c.2)
  left_inv c := by simp
  right_inv c := by simp

@[simp]
lemma permSuitOn_apply {α : Type*} (σ : Equiv.Perm Suit) (c : Suit × α) :
    permSuitOn σ c = (σ c.1, c.2) :=
  rfl

/-- Action of `Equiv.Perm Suit` on `KSubset α k`. -/
@[expose] def smulKSubset {α : Type*} {k : ℕ}
    (σ : Equiv.Perm Suit) (S : KSubset α k) : KSubset α k :=
  ⟨S.1.map (permSuitOn σ).toEmbedding, by rw [Finset.card_map, S.2]⟩

@[simp]
lemma smulKSubset_val {α : Type*} {k : ℕ}
    (σ : Equiv.Perm Suit) (S : KSubset α k) :
    (smulKSubset σ S).1 = S.1.map (permSuitOn σ).toEmbedding :=
  rfl

/-- `MulAction` instance of `Equiv.Perm Suit` on `KSubset α k`. -/
instance instMulActionKSubset (α : Type*) (k : ℕ) :
    MulAction (Equiv.Perm Suit) (KSubset α k) where
  smul := smulKSubset
  one_smul S := by
    apply Subtype.ext
    ext ⟨s, r⟩
    simp only [HSMul.hSMul, SMul.smul, smulKSubset, Finset.mem_map, Equiv.coe_toEmbedding,
      permSuitOn_apply, Equiv.Perm.coe_one, id_eq]
    exact ⟨fun ⟨c, hc, hEq⟩ ↦ hEq ▸ hc, fun hsr ↦ ⟨(s, r), hsr, rfl⟩⟩
  mul_smul σ₁ σ₂ S := by
    apply Subtype.ext
    ext ⟨s, r⟩
    simp only [HSMul.hSMul, SMul.smul, smulKSubset, Finset.mem_map, Equiv.coe_toEmbedding,
      permSuitOn_apply, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨c, hc, hEq⟩
      have hs : σ₁ (σ₂ c.1) = s := congrArg Prod.fst hEq
      have hr : c.2 = r := congrArg Prod.snd hEq
      subst hs hr
      exact ⟨(σ₂ c.1, c.2), ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨c, ⟨c₀, hc₀, hEq1⟩, hEq2⟩
      have h1 : (σ₂ c₀.1, c₀.2) = c := hEq1
      subst h1
      exact ⟨c₀, hc₀, hEq2⟩

@[simp]
lemma smul_KSubset_val {α : Type*} {k : ℕ}
    (σ : Equiv.Perm Suit) (S : KSubset α k) :
    (σ • S).1 = S.1.map (permSuitOn σ).toEmbedding :=
  rfl

/-- Image of a suit permutation as a 4-tuple on `(clubs, diamonds, hearts, spades)`. -/
def perm4Tuple (σ : Equiv.Perm Suit) : Suit × Suit × Suit × Suit :=
  (σ .clubs, σ .diamonds, σ .hearts, σ .spades)

/-- Explicit 24-element list of all 4-tuples of pairwise distinct suits. -/
def allDistinct4TuplesList : List (Suit × Suit × Suit × Suit) :=
  let suits := [Suit.clubs, .diamonds, .hearts, .spades]
  suits.flatMap fun a ↦
    (suits.filter (· ≠ a)).flatMap fun b ↦
      (suits.filter (fun c ↦ c ≠ a ∧ c ≠ b)).flatMap fun c ↦
        (suits.filter (fun d ↦ d ≠ a ∧ d ≠ b ∧ d ≠ c)).map fun d ↦
          (a, b, c, d)

/-- Explicit 24-element `Finset` of all 4-tuples of pairwise distinct suits. -/
def allDistinct4Tuples : Finset (Suit × Suit × Suit × Suit) :=
  allDistinct4TuplesList.toFinset

lemma allDistinct4Tuples_card : allDistinct4Tuples.card = 24 := by
  decide

private def tupleStep (t : Suit × Suit × Suit × Suit) : Suit → Suit
  | .clubs => t.1
  | .diamonds => t.2.1
  | .hearts => t.2.2.1
  | .spades => t.2.2.2

private def tupleStepInv (t : Suit × Suit × Suit × Suit) (s : Suit) : Suit :=
  if t.1 = s then .clubs
  else if t.2.1 = s then .diamonds
  else if t.2.2.1 = s then .hearts
  else .spades

private lemma tupleStep_leftInv :
    allDistinct4TuplesList.all (fun t ↦
      [Suit.clubs, .diamonds, .hearts, .spades].all fun s ↦
        decide (tupleStepInv t (tupleStep t s) = s)) = true := by
  decide

private lemma tupleStep_rightInv :
    allDistinct4TuplesList.all (fun t ↦
      [Suit.clubs, .diamonds, .hearts, .spades].all fun s ↦
        decide (tupleStep t (tupleStepInv t s) = s)) = true := by
  decide

private lemma perm4Tuple_mem_list (σ : Equiv.Perm Suit) :
    perm4Tuple σ ∈ allDistinct4TuplesList := by
  have hmem : ∀ s : Suit, s ∈ [Suit.clubs, .diamonds, .hearts, .spades] := by
    intro s; cases s <;> simp
  have hne : ∀ {x y : Suit}, x ≠ y → σ x ≠ σ y := fun h ↦ σ.injective.ne h
  simp only [allDistinct4TuplesList, List.mem_flatMap, List.mem_filter, List.mem_map,
    decide_eq_true_eq]
  refine ⟨σ .clubs, hmem _, σ .diamonds, ⟨hmem _, hne (by decide)⟩, σ .hearts,
    ⟨hmem _, ⟨hne (by decide), hne (by decide)⟩⟩, σ .spades,
    ⟨hmem _, ⟨hne (by decide), hne (by decide), hne (by decide)⟩⟩, rfl⟩

/-- Explicit bijection between `Equiv.Perm Suit` and `allDistinct4Tuples`. -/
def perm4TupleEquiv : Equiv.Perm Suit ≃ ↥allDistinct4Tuples where
  toFun σ := ⟨perm4Tuple σ, List.mem_toFinset.mpr (perm4Tuple_mem_list σ)⟩
  invFun t :=
    { toFun := tupleStep t.1
      invFun := tupleStepInv t.1
      left_inv := fun s ↦ by
        have h := List.all_eq_true.mp tupleStep_leftInv t.1 (List.mem_toFinset.mp t.2)
        have hs := List.all_eq_true.mp h s (by cases s <;> simp)
        exact decide_eq_true_eq.mp hs
      right_inv := fun s ↦ by
        have h := List.all_eq_true.mp tupleStep_rightInv t.1 (List.mem_toFinset.mp t.2)
        have hs := List.all_eq_true.mp h s (by cases s <;> simp)
        exact decide_eq_true_eq.mp hs }
  left_inv σ := by ext s; cases s <;> rfl
  right_inv t := by apply Subtype.ext; rcases t with ⟨⟨a, b, c, d⟩, _⟩; rfl

theorem card_perm_suit : Nat.card (Equiv.Perm Suit) = 24 := by
  rw [Nat.card_congr perm4TupleEquiv, Nat.card_eq_finsetCard, allDistinct4Tuples_card]

private def suitBit (s : Suit) : Nat :=
  match s with
  | .clubs => 1
  | .diamonds => 2
  | .hearts => 4
  | .spades => 8

private def tupleOrbitMask (t : Suit × Suit × Suit × Suit) (s : Suit) : Nat :=
  let s1 := tupleStep t s
  let s2 := tupleStep t s1
  let s3 := tupleStep t s2
  suitBit s ||| suitBit s1 ||| suitBit s2 ||| suitBit s3

private def tupleOrbitMasks (t : Suit × Suit × Suit × Suit) : List Nat :=
  ([Suit.clubs, .diamonds, .hearts, .spades].map (tupleOrbitMask t)).dedup

private def maskSize (m : Nat) : Nat :=
  ([Suit.clubs, .diamonds, .hearts, .spades].filter fun s ↦ (m &&& suitBit s) != 0).length

private def tupleOrbitShape (t : Suit × Suit × Suit × Suit) : Nat × Nat × Nat × Nat :=
  let ms := (tupleOrbitMasks t).map maskSize
  (ms.count 1, ms.count 2, ms.count 3, ms.count 4)

private def tupleOrbitPred (t : Suit × Suit × Suit × Suit) : Bool :=
  let ms := tupleOrbitMasks t
  let suits := [Suit.clubs, .diamonds, .hearts, .spades]
  let okNonempty := ms.all fun m ↦ m != 0
  let okDisjoint := ms.all fun m₁ ↦ ms.all fun m₂ ↦
    m₁ == m₂ || ((m₁ &&& m₂) == 0)
  let okCover := suits.all fun s ↦ ms.any fun m ↦ (m &&& suitBit s) != 0
  let okStep := ms.all fun m ↦ suits.all fun s ↦
    ((m &&& suitBit s) == 0) || ((m &&& suitBit (tupleStep t s)) != 0)
  let okTrans := ms.all fun m ↦ suits.all fun s₁ ↦ suits.all fun s₂ ↦
    ((m &&& suitBit s₁) == 0) || ((m &&& suitBit s₂) == 0) ||
      (s₁ == s₂) || (tupleStep t s₁ == s₂) ||
      (tupleStep t (tupleStep t s₁) == s₂) ||
      (tupleStep t (tupleStep t (tupleStep t s₁)) == s₂)
  let okShape := tupleOrbitShape t ∈ [(4, 0, 0, 0), (2, 1, 0, 0), (1, 0, 1, 0),
    (0, 2, 0, 0), (0, 0, 0, 1)]
  let okCards := ms.all fun m ↦ maskSize m ∈ [1, 2, 3, 4]
  let okSum := (ms.map maskSize).sum == 4
  okNonempty && okDisjoint && okCover && okStep && okTrans && okShape && okCards && okSum

private lemma tupleOrbitPred_all :
    allDistinct4TuplesList.all tupleOrbitPred = true := by
  decide

private lemma tupleOrbitPred_perm (σ : Equiv.Perm Suit) :
    tupleOrbitPred (perm4Tuple σ) = true :=
  List.all_eq_true.mp tupleOrbitPred_all _ (perm4Tuple_mem_list σ)

private lemma tupleOrbitMasks_le15 :
    allDistinct4TuplesList.all (fun t' ↦
      (tupleOrbitMasks t').all fun m ↦ decide (m ≤ 15)) = true := by
  decide

private lemma mask_le15_of_mem (σ : Equiv.Perm Suit) {m : Nat}
    (hm : m ∈ tupleOrbitMasks (perm4Tuple σ)) : m ≤ 15 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tupleOrbitMasks_le15
    (perm4Tuple σ) (perm4Tuple_mem_list σ)) m hm)

private def maskToFinset (m : Nat) : Finset Suit :=
  ([Suit.clubs, .diamonds, .hearts, .spades].filter fun s ↦ (m &&& suitBit s) != 0).toFinset

private def suitOrbits (σ : Equiv.Perm Suit) : Finset (Finset Suit) :=
  ((tupleOrbitMasks (perm4Tuple σ)).map maskToFinset).toFinset

private lemma mem_maskToFinset {m : Nat} {s : Suit} :
    s ∈ maskToFinset m ↔ (m &&& suitBit s) != 0 := by
  simp only [maskToFinset, List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by cases s <;> simp, h⟩⟩

private lemma maskToFinset_card {m : Nat} :
    (maskToFinset m).card = maskSize m := by
  rw [maskToFinset, List.toFinset_card_of_nodup]
  · rfl
  · exact List.Nodup.filter _ (by decide)

private lemma maskToFinset_injOn (σ : Equiv.Perm Suit) :
    Set.InjOn maskToFinset (tupleOrbitMasks (perm4Tuple σ)).toFinset := by
  intro m₁ hm₁ m₂ hm₂ heq
  have h1 : ∀ s ∈ [Suit.clubs, .diamonds, .hearts, .spades],
      ((m₁ &&& suitBit s) != 0) = ((m₂ &&& suitBit s) != 0) := fun s _ ↦ by
    have hs : s ∈ maskToFinset m₁ ↔ s ∈ maskToFinset m₂ := by rw [heq]
    simp only [mem_maskToFinset, bne_iff_ne, ne_eq] at hs
    exact Bool.eq_iff_iff.mpr (by simpa [bne_iff_ne] using hs)
  have hb1 : m₁ ≤ 15 := mask_le15_of_mem σ (List.mem_toFinset.mp hm₁)
  have hb2 : m₂ ≤ 15 := mask_le15_of_mem σ (List.mem_toFinset.mp hm₂)
  have hcheck : ∀ a < 16, ∀ b < 16,
      ([Suit.clubs, .diamonds, .hearts, .spades].all fun s ↦
        ((a &&& suitBit s) != 0) == ((b &&& suitBit s) != 0)) → a = b := by decide
  exact hcheck m₁ (by omega) m₂ (by omega)
    (List.all_eq_true.mpr fun s hs ↦ beq_iff_eq.mpr (h1 s hs))

private lemma suitOrbits_nonempty (σ : Equiv.Perm Suit) :
    ∀ O ∈ suitOrbits σ, O.Nonempty := by
  intro O hO
  simp only [suitOrbits, List.mem_toFinset, List.mem_map] at hO
  rcases hO with ⟨m, hm, rfl⟩
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  have hne := hp.1.1.1.1.1.1.1
  have hmne : (m != 0) = true := List.all_eq_true.mp hne m hm
  have hle : m ≤ 15 := mask_le15_of_mem σ hm
  have hnz : ∀ x < 16, (x != 0) = true →
      ([Suit.clubs, .diamonds, .hearts, .spades].any fun s ↦ (x &&& suitBit s) != 0) = true := by
    decide
  rcases List.any_eq_true.mp (hnz m (by omega) hmne) with ⟨s, _, hs⟩
  exact ⟨s, mem_maskToFinset.mpr hs⟩

private lemma suitOrbits_disjoint (σ : Equiv.Perm Suit) :
    ∀ O₁ ∈ suitOrbits σ, ∀ O₂ ∈ suitOrbits σ, O₁ ≠ O₂ → Disjoint O₁ O₂ := by
  intro O₁ hO₁ O₂ hO₂ hne
  simp only [suitOrbits, List.mem_toFinset, List.mem_map] at hO₁ hO₂
  rcases hO₁ with ⟨m₁, hm₁, rfl⟩
  rcases hO₂ with ⟨m₂, hm₂, rfl⟩
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (congrArg maskToFinset h)
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  have hdj := List.all_eq_true.mp (List.all_eq_true.mp hp.1.1.1.1.1.1.2 m₁ hm₁) m₂ hm₂
  simp only [Bool.or_eq_true, beq_iff_eq, hm_ne, false_or] at hdj
  refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
  rw [mem_maskToFinset] at hs₁ hs₂
  have hzero : ∀ a < 16, ∀ b < 16, (a &&& b == 0) = true →
      ∀ x : Suit, !(((a &&& suitBit x) != 0) && ((b &&& suitBit x) != 0)) := by decide
  have ha1 : m₁ ≤ 15 := mask_le15_of_mem σ hm₁
  have ha2 : m₂ ≤ 15 := mask_le15_of_mem σ hm₂
  have hf := hzero m₁ (by omega) m₂ (by omega) (beq_iff_eq.mpr hdj) s
  simp [hs₁, hs₂] at hf

private lemma suitOrbits_cover (σ : Equiv.Perm Suit) (s : Suit) :
    ∃ O ∈ suitOrbits σ, s ∈ O := by
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  have hc := List.all_eq_true.mp hp.1.1.1.1.1.2 s (by cases s <;> simp)
  rcases List.any_eq_true.mp hc with ⟨m, hm, hs⟩
  exact ⟨maskToFinset m, List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩),
    mem_maskToFinset.mpr hs⟩

private lemma suitOrbits_step (σ : Equiv.Perm Suit) :
    ∀ O ∈ suitOrbits σ, ∀ s ∈ O, σ s ∈ O := by
  intro O hO s hs
  simp only [suitOrbits, List.mem_toFinset, List.mem_map] at hO
  rcases hO with ⟨m, hm, rfl⟩
  rw [mem_maskToFinset] at hs ⊢
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  have hst := List.all_eq_true.mp (List.all_eq_true.mp hp.1.1.1.1.2 m hm) s (by cases s <;> simp)
  simp only [Bool.or_eq_true, beq_iff_eq] at hst
  have hstep : tupleStep (perm4Tuple σ) s = σ s := by cases s <;> rfl
  rw [← hstep]
  rcases hst with h0 | h1
  · exact absurd h0 (bne_iff_ne.mp hs)
  · exact h1

private lemma suitOrbits_trans (σ : Equiv.Perm Suit) :
    ∀ O ∈ suitOrbits σ, ∀ s₁ ∈ O, ∀ s₂ ∈ O, ∃ m < 4, (σ ^ m) s₁ = s₂ := by
  intro O hO s₁ hs₁ s₂ hs₂
  simp only [suitOrbits, List.mem_toFinset, List.mem_map] at hO
  rcases hO with ⟨m, hm, rfl⟩
  rw [mem_maskToFinset] at hs₁ hs₂
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    hp.1.1.1.2 m hm) s₁ (by cases s₁ <;> simp)) s₂ (by cases s₂ <;> simp)
  simp only [Bool.or_eq_true, beq_iff_eq] at htr
  have hstep : ∀ x, tupleStep (perm4Tuple σ) x = σ x := fun x ↦ by cases x <;> rfl
  rcases htr with (((((h0 | h0') | hEq) | h1) | h2) | h3)
  · exact absurd h0 (bne_iff_ne.mp hs₁)
  · exact absurd h0' (bne_iff_ne.mp hs₂)
  · exact ⟨0, by omega, by simpa using hEq⟩
  · exact ⟨1, by omega, by simpa [hstep] using h1⟩
  · exact ⟨2, by omega, by simpa [pow_two, hstep] using h2⟩
  · exact ⟨3, by omega, by simpa [pow_succ, hstep] using h3⟩

private lemma suitOrbits_shape_eq (σ : Equiv.Perm Suit) :
    tupleOrbitShape (perm4Tuple σ) =
      (((suitOrbits σ).filter (fun O ↦ O.card = 1)).card,
       ((suitOrbits σ).filter (fun O ↦ O.card = 2)).card,
       ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card,
       ((suitOrbits σ).filter (fun O ↦ O.card = 4)).card) := by
  have hnodup : (tupleOrbitMasks (perm4Tuple σ)).Nodup := by
    simp only [tupleOrbitMasks]
    exact List.nodup_dedup _
  have hinj : Set.InjOn maskToFinset (tupleOrbitMasks (perm4Tuple σ)).toFinset :=
    maskToFinset_injOn σ
  have hmap : ((tupleOrbitMasks (perm4Tuple σ)).toFinset).image maskToFinset = suitOrbits σ := by
    ext O
    simp [suitOrbits, List.mem_toFinset]
  have hcount : ∀ k : ℕ, ((suitOrbits σ).filter (fun O ↦ O.card = k)).card =
      ((tupleOrbitMasks (perm4Tuple σ)).map maskSize).count k := by
    intro k
    rw [← hmap, Finset.filter_image, Finset.card_image_of_injOn (fun a ha b hb ↦
      hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1),
      Finset.filter_congr (fun _ _ ↦ by rw [maskToFinset_card])]
    have hfilt : ((tupleOrbitMasks (perm4Tuple σ)).toFinset.filter (fun x ↦ maskSize x = k)) =
        ((tupleOrbitMasks (perm4Tuple σ)).filter (fun x ↦ maskSize x == k)).toFinset := by
      ext x; simp [List.mem_toFinset]
    rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _),
      List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  rw [hcount 1, hcount 2, hcount 3, hcount 4]
  rfl

private lemma suitOrbits_shape_cases (σ : Equiv.Perm Suit) :
    (((suitOrbits σ).filter (fun O ↦ O.card = 1)).card,
     ((suitOrbits σ).filter (fun O ↦ O.card = 2)).card,
     ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card,
     ((suitOrbits σ).filter (fun O ↦ O.card = 4)).card) ∈
    ([(4, 0, 0, 0), (2, 1, 0, 0), (1, 0, 1, 0), (0, 2, 0, 0), (0, 0, 0, 1)] :
      List (ℕ × ℕ × ℕ × ℕ)) := by
  rw [← suitOrbits_shape_eq σ]
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  exact decide_eq_true_eq.mp hp.1.1.2

private lemma suitOrbits_card_cases (σ : Equiv.Perm Suit) :
    ∀ O ∈ suitOrbits σ, O.card = 1 ∨ O.card = 2 ∨ O.card = 3 ∨ O.card = 4 := by
  intro O hO
  simp only [suitOrbits, List.mem_toFinset, List.mem_map] at hO
  rcases hO with ⟨m, hm, rfl⟩
  rw [maskToFinset_card]
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  simpa using decide_eq_true_eq.mp (List.all_eq_true.mp hp.1.2 m hm)

private lemma suitOrbits_sum_card (σ : Equiv.Perm Suit) :
    (∑ O ∈ suitOrbits σ, O.card) = 4 := by
  have hnodup : (tupleOrbitMasks (perm4Tuple σ)).Nodup := by
    simp only [tupleOrbitMasks]; exact List.nodup_dedup _
  have hinj : Set.InjOn maskToFinset (tupleOrbitMasks (perm4Tuple σ)).toFinset :=
    maskToFinset_injOn σ
  have hmap : ((tupleOrbitMasks (perm4Tuple σ)).toFinset).image maskToFinset = suitOrbits σ := by
    ext O; simp [suitOrbits, List.mem_toFinset]
  rw [← hmap, Finset.sum_image (fun a ha b hb ↦ hinj ha hb),
    Finset.sum_congr rfl (fun _ _ ↦ maskToFinset_card), List.sum_toFinset _ hnodup]
  have hp := tupleOrbitPred_perm σ
  simp only [tupleOrbitPred, Bool.and_eq_true] at hp
  change ((tupleOrbitMasks (perm4Tuple σ)).map maskSize).sum = 4
  exact beq_iff_eq.mp hp.2

private lemma mem_fixedBy_KSubset_iff {α : Type*} {k : ℕ}
    {σ : Equiv.Perm Suit} {S : KSubset α k} :
    S ∈ MulAction.fixedBy (KSubset α k) σ ↔ ∀ s r, (s, r) ∈ S.1 ↔ (σ s, r) ∈ S.1 := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h s r
    have hm : (σ s, r) ∈ (σ • S).1 ↔ (σ s, r) ∈ S.1 := by rw [h]
    simp only [smul_KSubset_val, Finset.mem_map, Equiv.coe_toEmbedding,
      permSuitOn_apply, Prod.mk.injEq] at hm
    refine ⟨fun hsr ↦ hm.mp ⟨(s, r), hsr, rfl, rfl⟩, fun hσsr ↦ ?_⟩
    rcases hm.mpr hσsr with ⟨⟨s', r'⟩, hsr', hs', hr'⟩
    have hss' : s' = s := σ.injective hs'
    subst hss' hr'
    exact hsr'
  · intro h
    apply Subtype.ext
    ext ⟨s, r⟩
    simp only [smul_KSubset_val, Finset.mem_map, Equiv.coe_toEmbedding,
      permSuitOn_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s', r'⟩, hsr', rfl, rfl⟩
      exact (h s' r').mp hsr'
    · intro hsr
      refine ⟨(σ.symm s, r), (h (σ.symm s) r).mpr ?_, by simp, rfl⟩
      simpa using hsr

private lemma mem_fixedBy_KSubset_pow {α : Type*} {k : ℕ}
    {σ : Equiv.Perm Suit} {S : KSubset α k} (hS : S ∈ MulAction.fixedBy (KSubset α k) σ) :
    ∀ (m : ℕ) (s : Suit) (r : α), (s, r) ∈ S.1 ↔ ((σ ^ m) s, r) ∈ S.1 := by
  intro m
  induction m with
  | zero => intro s r; simp
  | succ m ih =>
    intro s r
    rw [ih s r, (mem_fixedBy_KSubset_iff.mp hS) ((σ ^ m) s) r, pow_succ']
    rfl

private abbrev OrbitSubsets (α : Type*) (σ : Equiv.Perm Suit) :=
  ∀ O ∈ suitOrbits σ, Finset α

private abbrev validOrbitSubsets (α : Type*) (σ : Equiv.Perm Suit) (k : ℕ) : Type _ :=
  {f : OrbitSubsets α σ // (∑ O ∈ (suitOrbits σ).attach, O.1.card * (f O.1 O.2).card) = k}

private noncomputable def fixedSubsetEquiv {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm Suit) (k : ℕ) :
    MulAction.fixedBy (KSubset α k) σ ≃ validOrbitSubsets α σ k where
  toFun S :=
    ⟨fun O _ ↦ (S.1.1.filter (fun c ↦ c.1 ∈ O)).image Prod.snd, by
      have hpart : S.1.1 =
          (suitOrbits σ).attach.biUnion
            (fun O ↦ O.1 ×ˢ (S.1.1.filter (fun c ↦ c.1 ∈ O.1)).image Prod.snd) := by
        ext ⟨s, r⟩
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_product,
          Finset.mem_image, Finset.mem_filter, Prod.exists, exists_eq_right]
        constructor
        · intro hsr
          obtain ⟨O, hO, hsO⟩ := suitOrbits_cover σ s
          exact ⟨⟨O, hO⟩, hsO, s, hsr, hsO⟩
        · rintro ⟨⟨O, hO⟩, hsO, s', hs'r, hs'O⟩
          obtain ⟨m, _, hm⟩ := suitOrbits_trans σ O hO s' hs'O s hsO
          rw [← hm]
          exact (mem_fixedBy_KSubset_pow S.2 m s' r).mp hs'r
      have hdisj : Set.PairwiseDisjoint (↑(suitOrbits σ).attach : Set {O // O ∈ suitOrbits σ})
          (fun O ↦ O.1 ×ˢ (S.1.1.filter (fun c ↦ c.1 ∈ O.1)).image Prod.snd) := by
        intro O₁ _ O₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨s, r⟩ h₁ h₂ ↦ ?_
        rw [Finset.mem_product] at h₁ h₂
        have hne' : O₁.1 ≠ O₂.1 := fun h ↦ hne (Subtype.ext h)
        exact Finset.disjoint_left.mp (suitOrbits_disjoint σ O₁.1 O₁.2 O₂.1 O₂.2 hne') h₁.1 h₂.1
      have hcard := congrArg Finset.card hpart
      rw [S.1.2, Finset.card_biUnion hdisj] at hcard
      simpa only [Finset.card_product] using hcard.symm⟩
  invFun f :=
    ⟨⟨(suitOrbits σ).attach.biUnion (fun O ↦ O.1 ×ˢ f.1 O.1 O.2), by
      have hdisj : Set.PairwiseDisjoint (↑(suitOrbits σ).attach : Set {O // O ∈ suitOrbits σ})
          (fun O ↦ O.1 ×ˢ f.1 O.1 O.2) := by
        intro O₁ _ O₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨s, r⟩ h₁ h₂ ↦ ?_
        rw [Finset.mem_product] at h₁ h₂
        have hne' : O₁.1 ≠ O₂.1 := fun h ↦ hne (Subtype.ext h)
        exact Finset.disjoint_left.mp (suitOrbits_disjoint σ O₁.1 O₁.2 O₂.1 O₂.2 hne') h₁.1 h₂.1
      rw [Finset.card_biUnion hdisj]
      simpa only [Finset.card_product] using f.2⟩, by
      rw [mem_fixedBy_KSubset_iff]
      intro s r
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_product]
      constructor
      · rintro ⟨⟨O, hO⟩, hsO, hr⟩
        exact ⟨⟨O, hO⟩, suitOrbits_step σ O hO s hsO, hr⟩
      · rintro ⟨⟨O, hO⟩, hσsO, hr⟩
        obtain ⟨O', hO', hsO'⟩ := suitOrbits_cover σ s
        have hσsO' := suitOrbits_step σ O' hO' s hsO'
        have hOeq : O = O' := by
          by_contra hne
          exact Finset.disjoint_left.mp (suitOrbits_disjoint σ O hO O' hO' hne) hσsO hσsO'
        subst hOeq
        exact ⟨⟨O, hO⟩, hsO', hr⟩⟩
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    ext ⟨s, r⟩
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_product,
      Finset.mem_image, Finset.mem_filter, Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨⟨O, hO⟩, hsO, s', hs'r, hs'O⟩
      obtain ⟨m, _, hm⟩ := suitOrbits_trans σ O hO s' hs'O s hsO
      rw [← hm]
      exact (mem_fixedBy_KSubset_pow S.2 m s' r).mp hs'r
    · intro hsr
      obtain ⟨O, hO, hsO⟩ := suitOrbits_cover σ s
      exact ⟨⟨O, hO⟩, hsO, s, hsr, hsO⟩
  right_inv f := by
    apply Subtype.ext
    funext O hO
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_product, Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨s, ⟨⟨O', hO'⟩, hsO', hr⟩, hsO⟩
      have hOeq : O = O' := by
        by_contra hne
        exact Finset.disjoint_left.mp (suitOrbits_disjoint σ O hO O' hO' hne) hsO hsO'
      subst hOeq
      exact hr
    · intro hr
      obtain ⟨s, hsO⟩ := suitOrbits_nonempty σ O hO
      exact ⟨s, ⟨⟨O, hO⟩, hsO, hr⟩, hsO⟩

/-- Number of `k`-subsets of `Suit × [m]` fixed by the suit permutation tuple `t`. -/
def tupleOrbitCount (m k : ℕ) (t : Suit × Suit × Suit × Suit) : ℕ :=
  match tupleOrbitShape t with
  | (4, 0, 0, 0) => Nat.choose (4 * m) k
  | (2, 1, 0, 0) =>
    ∑ a ∈ Finset.range (k / 2 + 1), Nat.choose m a * Nat.choose (2 * m) (k - 2 * a)
  | (1, 0, 1, 0) =>
    ∑ a ∈ Finset.range (k / 3 + 1), Nat.choose m a * Nat.choose m (k - 3 * a)
  | (0, 2, 0, 0) =>
    if k % 2 = 0 then Nat.choose (2 * m) (k / 2) else 0
  | (0, 0, 0, 1) =>
    if k % 4 = 0 then Nat.choose m (k / 4) else 0
  | _ => 0

private def fixedCountByOrbits (m k : ℕ) (σ : Equiv.Perm Suit) : ℕ :=
  tupleOrbitCount m k (perm4Tuple σ)

private lemma orbit_subset_bij {α : Type*} [Fintype α] (k : ℕ) :
    Nat.card {p : Finset α × Finset α // p.1.card + p.2.card = k} =
      Nat.choose (2 * Fintype.card α) k := by
  classical
  let e : {p : Finset α × Finset α // p.1.card + p.2.card = k} ≃
      {T : Finset (Bool × α) // T.card = k} :=
    { toFun := fun p ↦ ⟨p.1.1.image (false, ·) ∪ p.1.2.image (true, ·), by
        have hd : Disjoint (p.1.1.image (false, ·)) (p.1.2.image (true, ·)) := by
          refine Finset.disjoint_left.mpr fun ⟨b, a⟩ ha hb ↦ ?_
          rcases Finset.mem_image.mp ha with ⟨a₁, _, h1⟩
          rcases Finset.mem_image.mp hb with ⟨a₂, _, h2⟩
          have hf1 : false = b := congrArg Prod.fst h1
          have hf2 : true = b := congrArg Prod.fst h2
          exact Bool.false_ne_true (hf1.trans hf2.symm)
        rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (fun _ _ h ↦
          congrArg Prod.snd h), Finset.card_image_of_injective _ (fun _ _ h ↦
          congrArg Prod.snd h), p.2]⟩
      invFun := fun T ↦
        ⟨((T.1.filter (fun x : Bool × α ↦ x.1 = false)).image Prod.snd,
          (T.1.filter (fun x : Bool × α ↦ x.1 = true)).image Prod.snd), by
          have hi1 : Set.InjOn Prod.snd (T.1.filter (fun x : Bool × α ↦ x.1 = false) :
              Set (Bool × α)) := by
            rintro ⟨b₁, a₁⟩ ha ⟨b₂, a₂⟩ hb h
            have h1 : b₁ = false := (Finset.mem_filter.mp ha).2
            have h2 : b₂ = false := (Finset.mem_filter.mp hb).2
            exact Prod.ext (h1.trans h2.symm) h
          have hi2 : Set.InjOn Prod.snd (T.1.filter (fun x : Bool × α ↦ x.1 = true) :
              Set (Bool × α)) := by
            rintro ⟨b₁, a₁⟩ ha ⟨b₂, a₂⟩ hb h
            have h1 : b₁ = true := (Finset.mem_filter.mp ha).2
            have h2 : b₂ = true := (Finset.mem_filter.mp hb).2
            exact Prod.ext (h1.trans h2.symm) h
          rw [Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2]
          have hdisj : Disjoint (T.1.filter (fun x : Bool × α ↦ x.1 = false))
              (T.1.filter (fun x : Bool × α ↦ x.1 = true)) := by
            refine Finset.disjoint_left.mpr fun ⟨b, a⟩ h1 h2 ↦ ?_
            have hb1 : b = false := (Finset.mem_filter.mp h1).2
            have hb2 : b = true := (Finset.mem_filter.mp h2).2
            exact Bool.false_ne_true (hb1.symm.trans hb2)
          have hun : T.1.filter (fun x : Bool × α ↦ x.1 = false) ∪
              T.1.filter (fun x : Bool × α ↦ x.1 = true) = T.1 := by
            ext ⟨b, a⟩
            cases b <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hun, T.2]⟩
      left_inv := fun ⟨⟨A, B⟩, _⟩ ↦ by
        apply Subtype.ext; ext1 <;> ext a <;> simp
      right_inv := fun ⟨T, _⟩ ↦ by
        apply Subtype.ext; ext ⟨b, a⟩
        cases b <;> simp }
  rw [Nat.card_congr e, Nat.subtype_card ((Finset.univ : Finset (Bool × α)).powersetCard k)
    (fun T ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool]

private lemma card_validOrbitSubsets_two_eq {α : Type*} [Fintype α]
    (σ : Equiv.Perm Suit) (h22 : ((suitOrbits σ).filter (fun O ↦ O.card = 2)).card = 2)
    (h10 : ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card = 0)
    (h30 : ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card = 0)
    (h40 : ((suitOrbits σ).filter (fun O ↦ O.card = 4)).card = 0)
    (k : ℕ) :
    Nat.card (validOrbitSubsets α σ k) =
      if k % 2 = 0 then Nat.choose (2 * Fintype.card α) (k / 2) else 0 := by
  classical
  have hall : ∀ O ∈ suitOrbits σ, O.card = 2 := by
    intro O hO
    rcases suitOrbits_card_cases σ O hO with hc | hc | hc | hc
    · exfalso
      have hpos : 0 < ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr ⟨hO, hc⟩⟩
      omega
    · exact hc
    · exfalso
      have hpos : 0 < ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr ⟨hO, hc⟩⟩
      omega
    · exfalso
      have hpos : 0 < ((suitOrbits σ).filter (fun O ↦ O.card = 4)).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr ⟨hO, hc⟩⟩
      omega
  have hcard2 : (suitOrbits σ).card = 2 := by
    have heq : (suitOrbits σ).filter (fun O ↦ O.card = 2) = suitOrbits σ := by
      ext O; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall O
    rwa [heq] at h22
  obtain ⟨O₁, O₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hO₁ : O₁ ∈ suitOrbits σ := hpair ▸ Finset.mem_insert_self O₁ {O₂}
  have hO₂ : O₂ ∈ suitOrbits σ := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self O₂)
  by_cases hmod : k % 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
    have hsum_eq : ∀ f : OrbitSubsets α σ,
        (∑ O ∈ (suitOrbits σ).attach, O.1.card * (f O.1 O.2).card) =
          2 * (f O₁ hO₁).card + 2 * (f O₂ hO₂).card := fun f ↦ by
      have hpair_att : (suitOrbits σ).attach = {⟨O₁, hO₁⟩, ⟨O₂, hO₂⟩} := by
        ext ⟨O, hO⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        have hm : O ∈ ({O₁, O₂} : Finset (Finset Suit)) := hpair ▸ hO
        simpa using hm
      rw [hpair_att, Finset.sum_pair (by intro h; exact hne (congrArg Subtype.val h)),
        hall O₁ hO₁, hall O₂ hO₂]
    let eqv : validOrbitSubsets α σ k ≃
        {p : Finset α × Finset α // p.1.card + p.2.card = k / 2} :=
      { toFun := fun f ↦ ⟨(f.1 O₁ hO₁, f.1 O₂ hO₂), by
          have hsum := (hsum_eq f.1).symm.trans f.2
          dsimp only
          omega⟩
        invFun := fun p ↦ ⟨fun O _ ↦ if O = O₁ then p.1.1 else p.1.2, by
          have h1 := hsum_eq (fun O _ ↦ if O = O₁ then p.1.1 else p.1.2)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)] at h1
          have hp := p.2
          rw [h1]
          omega⟩
        left_inv := fun ⟨f, _⟩ ↦ by
          apply Subtype.ext; funext O hO
          have hm : O ∈ ({O₁, O₂} : Finset (Finset Suit)) := hpair ▸ hO
          rcases Finset.mem_insert.mp hm with rfl | hO2
          · simp
          · obtain rfl := Finset.mem_singleton.mp hO2
            simp [hne.symm]
        right_inv := fun ⟨⟨A, B⟩, _⟩ ↦ by
          apply Subtype.ext; ext1 <;> simp [hne.symm] }
    rw [Nat.card_congr eqv]
    exact orbit_subset_bij (k / 2)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
    have hempty : IsEmpty (validOrbitSubsets α σ k) := ⟨fun f ↦ by
      have hsum := f.2
      have hdvd : 2 ∣ ∑ O ∈ (suitOrbits σ).attach, O.1.card * (f.1 O.1 O.2).card := by
        refine Finset.dvd_sum fun O _ ↦ ?_
        rw [hall O.1 O.2]
        exact dvd_mul_right 2 _
      rw [hsum] at hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩
    exact Nat.card_of_isEmpty

private lemma card_validOrbitSubsets_four_eq {α : Type*} [Fintype α]
    (σ : Equiv.Perm Suit) (h41 : ((suitOrbits σ).filter (fun O ↦ O.card = 4)).card = 1)
    (h10 : ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card = 0)
    (h20 : ((suitOrbits σ).filter (fun O ↦ O.card = 2)).card = 0)
    (h30 : ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card = 0)
    (k : ℕ) :
    Nat.card (validOrbitSubsets α σ k) =
      if k % 4 = 0 then Nat.choose (Fintype.card α) (k / 4) else 0 := by
  classical
  have hall : ∀ O ∈ suitOrbits σ, O.card = 4 := by
    intro O hO
    rcases suitOrbits_card_cases σ O hO with hc | hc | hc | hc
    · exfalso
      have hpos : 0 < ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr ⟨hO, hc⟩⟩
      omega
    · exfalso
      have hpos : 0 < ((suitOrbits σ).filter (fun O ↦ O.card = 2)).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr ⟨hO, hc⟩⟩
      omega
    · exfalso
      have hpos : 0 < ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card :=
        Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr ⟨hO, hc⟩⟩
      omega
    · exact hc
  have hcard1 : (suitOrbits σ).card = 1 := by
    have heq : (suitOrbits σ).filter (fun O ↦ O.card = 4) = suitOrbits σ := by
      ext O; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall O
    rwa [heq] at h41
  obtain ⟨O₀, hO₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hO₀ : O₀ ∈ suitOrbits σ := hO₀_eq ▸ Finset.mem_singleton_self O₀
  by_cases hmod : k % 4 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
    have hsum_eq : ∀ f : OrbitSubsets α σ,
        (∑ O ∈ (suitOrbits σ).attach, O.1.card * (f O.1 O.2).card) = 4 * (f O₀ hO₀).card :=
      fun f ↦ by
        have hatt : (suitOrbits σ).attach = {⟨O₀, hO₀⟩} := by
          ext ⟨O, hO⟩
          simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          exact Finset.mem_singleton.mp (hO₀_eq ▸ hO)
        rw [hatt, Finset.sum_singleton, hall O₀ hO₀]
    let eqv : validOrbitSubsets α σ k ≃ {A : Finset α // A.card = k / 4} :=
      { toFun := fun f ↦ ⟨f.1 O₀ hO₀, by
          have hsum := (hsum_eq f.1).symm.trans f.2
          omega⟩
        invFun := fun A ↦ ⟨fun _ _ ↦ A.1, by
          have h1 := hsum_eq (fun _ _ ↦ A.1)
          rw [h1, A.2]
          omega⟩
        left_inv := fun ⟨f, _⟩ ↦ by
          apply Subtype.ext; funext O hO
          have hO' : O = O₀ := Finset.mem_singleton.mp (hO₀_eq ▸ hO)
          subst hO'; rfl
        right_inv := fun ⟨A, _⟩ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.subtype_card ((Finset.univ : Finset α).powersetCard (k / 4))
      (fun A ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard, Finset.card_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
    have hempty : IsEmpty (validOrbitSubsets α σ k) := ⟨fun f ↦ by
      have hsum := f.2
      have hdvd : 4 ∣ ∑ O ∈ (suitOrbits σ).attach, O.1.card * (f.1 O.1 O.2).card := by
        refine Finset.dvd_sum fun O _ ↦ ?_
        rw [hall O.1 O.2]
        exact dvd_mul_right 4 _
      rw [hsum] at hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩
    exact Nat.card_of_isEmpty

private lemma card_validOrbitSubsets_id_eq {α : Type*} [Fintype α]
    (σ : Equiv.Perm Suit) (h14 : ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card = 4) (k : ℕ) :
    Nat.card (validOrbitSubsets α σ k) = Nat.choose (4 * Fintype.card α) k := by
  classical
  have hσ1 : σ = 1 := by
    have hsub : (suitOrbits σ).filter (fun O ↦ O.card = 1) ⊆ suitOrbits σ :=
      Finset.filter_subset _ _
    have h4 : (suitOrbits σ).card ≤ 4 := by
      have hsum := suitOrbits_sum_card σ
      have hpos : ∀ O ∈ suitOrbits σ, 1 ≤ O.card := fun O hO ↦
        (suitOrbits_nonempty σ O hO).card_pos
      calc (suitOrbits σ).card = ∑ _O ∈ suitOrbits σ, 1 := by simp
        _ ≤ ∑ O ∈ suitOrbits σ, O.card := Finset.sum_le_sum fun O hO ↦ hpos O hO
        _ = 4 := hsum
    have hcard_eq : ((suitOrbits σ).filter (fun O ↦ O.card = 1)) = suitOrbits σ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hall1 : ∀ s : Suit, σ s = s := fun s ↦ by
      obtain ⟨O, hO, hsO⟩ := suitOrbits_cover σ s
      have hc1 : O.card = 1 := by
        have hm : O ∈ (suitOrbits σ).filter (fun O ↦ O.card = 1) := by rw [hcard_eq]; exact hO
        exact (Finset.mem_filter.mp hm).2
      obtain ⟨s₀, rfl⟩ := Finset.card_eq_one.mp hc1
      have hs_eq : s = s₀ := Finset.mem_singleton.mp hsO
      have hσs : σ s ∈ ({s₀} : Finset Suit) := suitOrbits_step σ {s₀} hO s hsO
      exact (Finset.mem_singleton.mp hσs).trans hs_eq.symm
    ext s; exact hall1 s
  subst hσ1
  have hfixed : ∀ S : KSubset α k, S ∈ MulAction.fixedBy (KSubset α k) (1 : Equiv.Perm Suit) :=
    fun S ↦ MulAction.mem_fixedBy.mpr (one_smul _ S)
  let eqv : MulAction.fixedBy (KSubset α k) (1 : Equiv.Perm Suit) ≃
      {S : Finset (Suit × α) // S.card = k} :=
    { toFun := fun S ↦ S.1
      invFun := fun S ↦ ⟨S, hfixed S⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Nat.card_congr (fixedSubsetEquiv (α := α) 1 k), Nat.card_congr eqv,
    Nat.subtype_card ((Finset.univ : Finset (Suit × α)).powersetCard k)
      (fun S ↦ by simp [Finset.mem_powersetCard]),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, card_suit]

private lemma subtype_heq {α : Type*} {P : α → ℕ → Prop}
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) {a₁ a₂ : α} (ha : a₁ = a₂)
    {h₁ : P a₁ n₁} {h₂ : P a₂ n₂} :
    HEq (⟨a₁, h₁⟩ : {a : α // P a n₁}) (⟨a₂, h₂⟩ : {a : α // P a n₂}) := by
  subst hn ha; rfl

private lemma heq_prod.{u, v} {α₁ α₂ : Type u} {β₁ β₂ : Type v}
    {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hα hβ; cases ha; cases hb; rfl

private lemma card_validOrbitSubsets_two_one_eq {α : Type*} [Fintype α]
    (σ : Equiv.Perm Suit) (h12 : ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card = 2)
    (h21 : ((suitOrbits σ).filter (fun O ↦ O.card = 2)).card = 1)
    (k : ℕ) :
    Nat.card (validOrbitSubsets α σ k) =
      ∑ a ∈ Finset.range (k / 2 + 1),
        Nat.choose (Fintype.card α) a * Nat.choose (2 * Fintype.card α) (k - 2 * a) := by
  classical
  obtain ⟨O₂, hO₂_eq⟩ := Finset.card_eq_one.mp h21
  have hO₂_filt : O₂ ∈ (suitOrbits σ).filter (fun O ↦ O.card = 2) := by
    rw [hO₂_eq]; exact Finset.mem_singleton_self O₂
  have hO₂_mem : O₂ ∈ suitOrbits σ := (Finset.mem_filter.mp hO₂_filt).1
  have hO₂_card : O₂.card = 2 := (Finset.mem_filter.mp hO₂_filt).2
  obtain ⟨O₁a, O₁b, hne, h1_eq⟩ := Finset.card_eq_two.mp h12
  have hO₁a_filt : O₁a ∈ (suitOrbits σ).filter (fun O ↦ O.card = 1) := by
    rw [h1_eq]; exact Finset.mem_insert_self O₁a {O₁b}
  have hO₁a_mem : O₁a ∈ suitOrbits σ := (Finset.mem_filter.mp hO₁a_filt).1
  have hO₁a_card : O₁a.card = 1 := (Finset.mem_filter.mp hO₁a_filt).2
  have hO₁b_filt : O₁b ∈ (suitOrbits σ).filter (fun O ↦ O.card = 1) := by
    rw [h1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self O₁b)
  have hO₁b_mem : O₁b ∈ suitOrbits σ := (Finset.mem_filter.mp hO₁b_filt).1
  have hO₁b_card : O₁b.card = 1 := (Finset.mem_filter.mp hO₁b_filt).2
  have hdisj12 : O₁a ≠ O₂ ∧ O₁b ≠ O₂ :=
    ⟨fun h ↦ by have : O₁a.card = O₂.card := congrArg Finset.card h; omega,
     fun h ↦ by have : O₁b.card = O₂.card := congrArg Finset.card h; omega⟩
  have hsu : suitOrbits σ = {O₂, O₁a, O₁b} := by
    have htot := suitOrbits_sum_card σ
    have hnon : ∀ O' ∈ suitOrbits σ, 0 < O'.card := fun O' hO' ↦
      (suitOrbits_nonempty σ O' hO').card_pos
    have hsub : ({O₂, O₁a, O₁b} : Finset (Finset Suit)) ⊆ suitOrbits σ := by
      intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hO₂_mem
      · rcases Finset.mem_insert.mp hX with rfl | hX
        · exact hO₁a_mem
        · rw [Finset.mem_singleton.mp hX]; exact hO₁b_mem
    ext O; constructor
    · intro hO
      by_contra hn
      have hsub2 : ({O₂, O₁a, O₁b} : Finset (Finset Suit)) ⊆ (suitOrbits σ).erase O := fun X hX ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hn (heq ▸ hX), hsub hX⟩
      have hsum_er : (∑ O' ∈ ({O₂, O₁a, O₁b} : Finset (Finset Suit)), O'.card) ≤
          ∑ O' ∈ (suitOrbits σ).erase O, O'.card :=
        Finset.sum_le_sum_of_subset hsub2
      have h3 : (∑ O' ∈ ({O₂, O₁a, O₁b} : Finset (Finset Suit)), O'.card) = 4 := by
        rw [Finset.sum_insert (by simp [hdisj12.1.symm, hdisj12.2.symm]),
          Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; omega
      have hsplit := Finset.add_sum_erase (suitOrbits σ) Finset.card hO
      have hpos := hnon O hO
      omega
    · intro hO; exact hsub hO
  have hsum_eq : ∀ f : OrbitSubsets α σ,
      (∑ O ∈ (suitOrbits σ).attach, O.1.card * (f O.1 O.2).card) =
        2 * (f O₂ hO₂_mem).card + (f O₁a hO₁a_mem).card + (f O₁b hO₁b_mem).card := fun f ↦ by
    have hatt : (suitOrbits σ).attach = {⟨O₂, hO₂_mem⟩, ⟨O₁a, hO₁a_mem⟩, ⟨O₁b, hO₁b_mem⟩} := by
      ext ⟨O, hO⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      have hm : O ∈ ({O₂, O₁a, O₁b} : Finset (Finset Suit)) := hsu ▸ hO
      simpa using hm
    rw [hatt, Finset.sum_insert (by simp [hdisj12.1.symm, hdisj12.2.symm]),
      Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hO₂_card, hO₁a_card, hO₁b_card]
    dsimp only
    omega
  let eqv : validOrbitSubsets α σ k ≃
      Σ a : {a : ℕ // a ∈ Finset.range (k / 2 + 1)},
        {A : Finset α // A.card = a.1} ×
          {p : Finset α × Finset α // p.1.card + p.2.card = k - 2 * a.1} :=
    { toFun := fun f ↦
        have hsum' := (hsum_eq f.1).symm.trans f.2
        ⟨⟨(f.1 O₂ hO₂_mem).card, Finset.mem_range.mpr (by omega)⟩,
          ⟨f.1 O₂ hO₂_mem, rfl⟩,
          ⟨(f.1 O₁a hO₁a_mem, f.1 O₁b hO₁b_mem), by dsimp only; omega⟩⟩
      invFun := fun ⟨a, A, p⟩ ↦
        ⟨fun O _ ↦ if O = O₂ then A.1 else if O = O₁a then p.1.1 else p.1.2, by
          have h1 := hsum_eq (fun O _ ↦ if O = O₂ then A.1 else if O = O₁a then p.1.1 else p.1.2)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hdisj12.1),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hdisj12.2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), A.2] at h1
          have hp := p.2
          have ha := Finset.mem_range.mp a.2
          rw [h1]
          omega⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        apply Subtype.ext; funext O hO
        have hm : O ∈ ({O₂, O₁a, O₁b} : Finset (Finset Suit)) := hsu ▸ hO
        rcases Finset.mem_insert.mp hm with rfl | hm
        · simp
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · simp [hdisj12.1]
          · obtain rfl := Finset.mem_singleton.mp hm
            simp [hdisj12.2, hne.symm]
      right_inv := fun ⟨⟨a, ha⟩, ⟨A, hA⟩, ⟨⟨B, C⟩, hBC⟩⟩ ↦ by
        dsimp only at hA hBC
        subst hA
        have heq1 : (if O₂ = O₂ then A else if O₂ = O₁a then B else C) = A := by simp
        have heq2 : (if O₁a = O₂ then A else if O₁a = O₁a then B else C) = B := by
          simp [hdisj12.1]
        have heq3 : (if O₁b = O₂ then A else if O₁b = O₁a then B else C) = C := by
          simp [hdisj12.2, hne.symm]
        have hcard1 : (if O₂ = O₂ then A else if O₂ = O₁a then B else C).card = A.card :=
          congrArg Finset.card heq1
        refine Sigma.ext (Subtype.ext (by dsimp only; exact hcard1)) ?_
        exact heq_prod (by dsimp only; rw [hcard1]) (by dsimp only; rw [hcard1])
          (subtype_heq (P := fun (X : Finset α) n ↦ X.card = n) hcard1 heq1)
          (subtype_heq (P := fun (p : Finset α × Finset α) n ↦ p.1.card + p.2.card = n)
            (congrArg (k - 2 * ·) hcard1) (Prod.ext heq2 heq3)) }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.univ_eq_attach]
  change (∑ i ∈ (Finset.range (k / 2 + 1)).attach,
      Fintype.card ({A : Finset α // A.card = i.1} ×
        {p : Finset α × Finset α // p.1.card + p.2.card = k - 2 * i.1})) = _
  rw [← Finset.sum_attach (Finset.range (k / 2 + 1))
      (fun a ↦ Nat.choose (Fintype.card α) a * Nat.choose (2 * Fintype.card α) (k - 2 * a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.card_prod]
  congr 1
  · rw [Fintype.card_eq_nat_card,
      Nat.subtype_card ((Finset.univ : Finset α).powersetCard a.1)
        (fun A ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard, Finset.card_univ]
  · rw [Fintype.card_eq_nat_card]
    exact orbit_subset_bij (k - 2 * a.1)

private lemma card_validOrbitSubsets_three_one_eq {α : Type*} [Fintype α]
    (σ : Equiv.Perm Suit) (h11 : ((suitOrbits σ).filter (fun O ↦ O.card = 1)).card = 1)
    (h31 : ((suitOrbits σ).filter (fun O ↦ O.card = 3)).card = 1)
    (k : ℕ) :
    Nat.card (validOrbitSubsets α σ k) =
      ∑ a ∈ Finset.range (k / 3 + 1),
        Nat.choose (Fintype.card α) a * Nat.choose (Fintype.card α) (k - 3 * a) := by
  classical
  obtain ⟨O₁, hO₁_eq⟩ := Finset.card_eq_one.mp h11
  obtain ⟨O₃, hO₃_eq⟩ := Finset.card_eq_one.mp h31
  have hO₁_filt : O₁ ∈ (suitOrbits σ).filter (fun O ↦ O.card = 1) := by
    rw [hO₁_eq]; exact Finset.mem_singleton_self O₁
  have hO₁_mem : O₁ ∈ suitOrbits σ := (Finset.mem_filter.mp hO₁_filt).1
  have hO₁_card : O₁.card = 1 := (Finset.mem_filter.mp hO₁_filt).2
  have hO₃_filt : O₃ ∈ (suitOrbits σ).filter (fun O ↦ O.card = 3) := by
    rw [hO₃_eq]; exact Finset.mem_singleton_self O₃
  have hO₃_mem : O₃ ∈ suitOrbits σ := (Finset.mem_filter.mp hO₃_filt).1
  have hO₃_card : O₃.card = 3 := (Finset.mem_filter.mp hO₃_filt).2
  have hne : O₃ ≠ O₁ := fun h ↦ by
    have : O₃.card = O₁.card := congrArg Finset.card h
    omega
  have hsu : suitOrbits σ = {O₃, O₁} := by
    have htot := suitOrbits_sum_card σ
    have hsub : {O₃, O₁} ⊆ suitOrbits σ := by
      intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hO₃_mem
      · rw [Finset.mem_singleton.mp hX]; exact hO₁_mem
    have hnon : ∀ O' ∈ suitOrbits σ, 0 < O'.card := fun O' hO' ↦
      (suitOrbits_nonempty σ O' hO').card_pos
    ext O; constructor
    · intro hO
      by_contra hn
      have hsub2 : {O₃, O₁} ⊆ (suitOrbits σ).erase O := by
        intro X hX; exact Finset.mem_erase.mpr ⟨fun heq ↦ hn (heq ▸ hX), hsub hX⟩
      have hsum_er : (∑ O' ∈ ({O₃, O₁} : Finset (Finset Suit)), O'.card) ≤
          ∑ O' ∈ (suitOrbits σ).erase O, O'.card :=
        Finset.sum_le_sum_of_subset hsub2
      have h2sum : (∑ O' ∈ ({O₃, O₁} : Finset (Finset Suit)), O'.card) = 4 := by
        rw [Finset.sum_pair hne]; omega
      have hsplit := Finset.add_sum_erase (suitOrbits σ) Finset.card hO
      have hpos := hnon O hO
      omega
    · intro hO; exact hsub hO
  have hsum_eq : ∀ f : OrbitSubsets α σ,
      (∑ O ∈ (suitOrbits σ).attach, O.1.card * (f O.1 O.2).card) =
        3 * (f O₃ hO₃_mem).card + (f O₁ hO₁_mem).card := fun f ↦ by
    have hatt : (suitOrbits σ).attach = {⟨O₃, hO₃_mem⟩, ⟨O₁, hO₁_mem⟩} := by
      ext ⟨O, hO⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      have hm : O ∈ ({O₃, O₁} : Finset (Finset Suit)) := hsu ▸ hO
      simpa using hm
    rw [hatt, Finset.sum_pair (fun h ↦ hne (congrArg Subtype.val h)), hO₃_card, hO₁_card]
    dsimp only
    omega
  let eqv : validOrbitSubsets α σ k ≃
      Σ a : {a : ℕ // a ∈ Finset.range (k / 3 + 1)},
        {A : Finset α // A.card = a.1} × {B : Finset α // B.card = k - 3 * a.1} :=
    { toFun := fun f ↦
        have hsum' := (hsum_eq f.1).symm.trans f.2
        ⟨⟨(f.1 O₃ hO₃_mem).card, Finset.mem_range.mpr (by omega)⟩,
          ⟨f.1 O₃ hO₃_mem, rfl⟩,
          ⟨f.1 O₁ hO₁_mem, by dsimp only; omega⟩⟩
      invFun := fun ⟨a, A, B⟩ ↦
        ⟨fun O _ ↦ if O = O₃ then A.1 else B.1, by
          have h1 := hsum_eq (fun O _ ↦ if O = O₃ then A.1 else B.1)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), A.2, B.2] at h1
          have ha := Finset.mem_range.mp a.2
          rw [h1]
          omega⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        apply Subtype.ext; funext O hO
        have hm : O ∈ ({O₃, O₁} : Finset (Finset Suit)) := hsu ▸ hO
        rcases Finset.mem_insert.mp hm with rfl | hO'
        · simp
        · obtain rfl := Finset.mem_singleton.mp hO'
          simp [hne.symm]
      right_inv := fun ⟨⟨a, ha⟩, ⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ by
        dsimp only at hA hB
        subst hA
        have heq1 : (if O₃ = O₃ then A else B) = A := by simp
        have heq2 : (if O₁ = O₃ then A else B) = B := by simp [hne.symm]
        have hcard1 : (if O₃ = O₃ then A else B).card = A.card := congrArg Finset.card heq1
        refine Sigma.ext (Subtype.ext (by dsimp only; exact hcard1)) ?_
        exact heq_prod (by dsimp only; rw [hcard1]) (by dsimp only; rw [hcard1])
          (subtype_heq (P := fun (X : Finset α) n ↦ X.card = n) hcard1 heq1)
          (subtype_heq (P := fun (X : Finset α) n ↦ X.card = n)
            (congrArg (k - 3 * ·) hcard1) heq2) }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.univ_eq_attach]
  change (∑ i ∈ (Finset.range (k / 3 + 1)).attach,
      Fintype.card ({A : Finset α // A.card = i.1} ×
        {B : Finset α // B.card = k - 3 * i.1})) = _
  rw [← Finset.sum_attach (Finset.range (k / 3 + 1))
      (fun a ↦ Nat.choose (Fintype.card α) a * Nat.choose (Fintype.card α) (k - 3 * a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.card_prod]
  congr 1
  · rw [Fintype.card_eq_nat_card,
      Nat.subtype_card ((Finset.univ : Finset α).powersetCard a.1)
        (fun A ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard, Finset.card_univ]
  · rw [Fintype.card_eq_nat_card,
      Nat.subtype_card ((Finset.univ : Finset α).powersetCard (k - 3 * a.1))
        (fun B ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard, Finset.card_univ]

private lemma card_validOrbitSubsets {α : Type*} [Fintype α]
    (σ : Equiv.Perm Suit) (k : ℕ) :
    Nat.card (validOrbitSubsets α σ k) = fixedCountByOrbits (Fintype.card α) k σ := by
  have hsh := suitOrbits_shape_cases σ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsh
  have hs := suitOrbits_shape_eq σ
  rcases hsh with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [fixedCountByOrbits, tupleOrbitCount, hs, h1, h2, h3, h4]
    exact card_validOrbitSubsets_id_eq σ h1 k
  · rw [fixedCountByOrbits, tupleOrbitCount, hs, h1, h2, h3, h4]
    exact card_validOrbitSubsets_two_one_eq σ h1 h2 k
  · rw [fixedCountByOrbits, tupleOrbitCount, hs, h1, h2, h3, h4]
    exact card_validOrbitSubsets_three_one_eq σ h1 h3 k
  · rw [fixedCountByOrbits, tupleOrbitCount, hs, h1, h2, h3, h4]
    exact card_validOrbitSubsets_two_eq σ h2 h1 h3 h4 k
  · rw [fixedCountByOrbits, tupleOrbitCount, hs, h1, h2, h3, h4]
    exact card_validOrbitSubsets_four_eq σ h4 h1 h2 h3 k

/-- Burnside orbit-counting identity for `Equiv.Perm Suit` acting on `k`-subsets of `Suit × α`. -/
theorem card_orbitRel_KSubset_mul_24 (α : Type*) [Fintype α] (k : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset α k))) * 24 =
      ∑ t ∈ allDistinct4Tuples, tupleOrbitCount (Fintype.card α) k t := by
  classical
  let : Fintype (Equiv.Perm Suit) := Fintype.ofEquiv _ perm4TupleEquiv.symm
  have : Finite (Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset α k))) :=
    Quotient.finite _
  let : Fintype (Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset α k))) :=
    Fintype.ofFinite _
  rw [← card_perm_suit, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  have hsum : (∑ σ : Equiv.Perm Suit, Fintype.card (MulAction.fixedBy (KSubset α k) σ)) =
      ∑ σ : Equiv.Perm Suit, fixedCountByOrbits (Fintype.card α) k σ := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedSubsetEquiv (α := α) σ k),
      card_validOrbitSubsets]
  rw [hsum]
  have hfin : (∑ σ : Equiv.Perm Suit, fixedCountByOrbits (Fintype.card α) k σ) =
      ∑ t : ↥allDistinct4Tuples, tupleOrbitCount (Fintype.card α) k t.1 :=
    Fintype.sum_equiv perm4TupleEquiv _
      (fun t : ↥allDistinct4Tuples ↦ tupleOrbitCount (Fintype.card α) k t.1) (fun _ ↦ rfl)
  rw [hfin]
  exact Finset.sum_coe_sort allDistinct4Tuples (tupleOrbitCount (Fintype.card α) k)

/-- Explicit 24-term Burnside sum for `m = 13` ranks and `k = 5` cards (`24 * 134,459`). -/
theorem sum_tupleOrbitCount_13_5 :
    (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 13 5 t) = 3227016 := by
  decide

/-- Explicit 24-term Burnside sums for `m = 12` non-deuce ranks and `k ∈ {1,2,3,4,5}`. -/
theorem sum_tupleOrbitCount_12 :
    (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 1 t) = 288 ∧
    (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 2 t) = 3456 ∧
    (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 3 t) = 33024 ∧
    (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 4 t) = 284616 ∧
    (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 5 t) = 2135232 := by
  decide

end OrbitCounting

end Papers.arxiv_2409_03607
