module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2412_07873.BorderAndSpots

import PaperLib.Combinatorics.ParkingFunction.Excess
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Spot-`m` Reduction for Parking Functions

Auxiliary binomial identities, prefix-restriction predicates (`prefCountOK`, `hasLuckyLastSpot`,
`validSpotWords`), and the general fiber decomposition `luckySpotCount_eq_sum_validSpotWords`
reducing the column sum `∑ i, q_n(i, j)` (for `j = m + 1`) to enumerating valid prefix words
on spots `{0, ..., m}` (cf. Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and
Marshall Moats, *Lucky cars and lucky spots in parking functions*, `lucky.tex`,
`arXiv:2412.07873v1`, Section 3, lines 304–311).

## Main declarations

- `Papers.arxiv_2412_07873.binom_sum_rat`,
  `Papers.arxiv_2412_07873.card_compl_fin`,
  `Papers.arxiv_2412_07873.binom_weighted_sum_rat`,
  `Papers.arxiv_2412_07873.binom_choose_weighted_cancel_rat`: helper binomial and
  complement-cardinality lemmas.
- `Papers.arxiv_2412_07873.prefCountOK`,
  `Papers.arxiv_2412_07873.hasLuckyLastSpot`,
  `Papers.arxiv_2412_07873.validSpotWords`: prefix-adequacy and lucky-last-spot predicates on
  restricted preference words `Fin ℓ → Fin (m + 1)`.
- `Papers.arxiv_2412_07873.luckySpotCount_eq_sum_validSpotWords`: fiber decomposition expressing
  `luckySpotCount n ⟨m, _⟩` in terms of `(validSpotWords m ℓ).card` and partial parking
  functions.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 3, lines 304–311).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics

/-! ### Helper binomial identities and subset-splitting equivalence -/

section Helpers

private theorem succ_mul_choose_succ (r k : ℕ) :
    (k + 1) * (r + 1).choose (k + 1) = (r + 1) * r.choose k := by
  induction r generalizing k with
  | zero => cases k <;> simp [Nat.choose_eq_zero_of_lt]
  | succ r ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * (r.choose k + r.choose (k + 1)) = (r + 1) * r.choose k := by
        simpa [Nat.choose_succ_succ] using ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (r + 1) (k + 1), Nat.choose_succ_succ r k]; linarith

theorem binom_sum_rat (m : ℕ) (x y : ℚ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * x ^ k * y ^ (m - k) = (x + y) ^ m := by
  rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem binom_weighted_sum_rat {m : ℕ} (hm : 1 ≤ m) (x y : ℚ) :
    ∑ k ∈ Finset.range (m + 1), (k : ℚ) * (m.choose k : ℚ) * x ^ k * y ^ (m - k) =
      (m : ℚ) * x * (x + y) ^ (m - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      ((k + 1 : ℕ) : ℚ) * ((r + 1).choose (k + 1) : ℚ) * x ^ (k + 1) * y ^ (r + 1 - (k + 1)) =
        ((r + 1 : ℕ) : ℚ) * x * ((r.choose k : ℚ) * x ^ k * y ^ (r - k)) := by
    intro k _
    have hch : ((k + 1 : ℕ) : ℚ) * ((r + 1).choose (k + 1) : ℚ) =
        ((r + 1 : ℕ) : ℚ) * (r.choose k : ℚ) := by exact_mod_cast succ_mul_choose_succ r k
    calc ((k + 1 : ℕ) : ℚ) * ((r + 1).choose (k + 1) : ℚ) * x ^ (k + 1) *
            y ^ (r + 1 - (k + 1))
        = ((k + 1 : ℕ) : ℚ) * ((r + 1).choose (k + 1) : ℚ) * x * x ^ k * y ^ (r - k) := by
            rw [Nat.add_sub_add_right, pow_succ']; ring
      _ = ((r + 1 : ℕ) : ℚ) * x * ((r.choose k : ℚ) * x ^ k * y ^ (r - k)) := by
            rw [hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_sum_rat]

theorem binom_choose_weighted_cancel_rat {n m k : ℕ} (hkm : k < m) (hmn : m + 1 ≤ n) :
    ∑ ℓ ∈ Finset.range (n + 1),
      (n.choose ℓ : ℚ) * (ℓ.choose k : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
        ((m : ℚ) - (k : ℚ)) ^ (ℓ - k) * ((n : ℚ) - (m : ℚ)) ^ (n - ℓ) = 0 := by
  have hlt_zero : ∀ ℓ ∈ Finset.range k,
      (n.choose ℓ : ℚ) * (ℓ.choose k : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
        ((m : ℚ) - (k : ℚ)) ^ (ℓ - k) * ((n : ℚ) - (m : ℚ)) ^ (n - ℓ) = 0 := fun ℓ hℓ ↦ by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hℓ)]; simp
  have hk_le : k ≤ n + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hk_le,
    Finset.sum_eq_zero hlt_zero, zero_add]
  have hIco :
      ∑ ℓ ∈ Finset.Ico k (n + 1),
        (n.choose ℓ : ℚ) * (ℓ.choose k : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
          ((m : ℚ) - (k : ℚ)) ^ (ℓ - k) * ((n : ℚ) - (m : ℚ)) ^ (n - ℓ) =
      (n.choose k : ℚ) *
        ∑ u ∈ Finset.range (n - k + 1),
          ((n - k).choose u : ℚ) * ((u : ℚ) - ((m : ℚ) - (k : ℚ))) *
            ((m : ℚ) - (k : ℚ)) ^ u * ((n : ℚ) - (m : ℚ)) ^ ((n - k) - u) := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    have hrng : n + 1 - k = n - k + 1 := by omega
    rw [hrng]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : k + u ≤ n := by have := Finset.mem_range.mp hu; omega
    have hcm : (n.choose (k + u) * (k + u).choose k : ℚ) =
        (n.choose k : ℚ) * ((n - k).choose u : ℚ) := by
      have hnat := Nat.choose_mul (n := n) (k := k + u) (s := k) (by omega)
      rw [show k + u - k = u by omega] at hnat
      exact_mod_cast hnat
    rw [show k + u - k = u by omega, show n - (k + u) = n - k - u by omega]
    push_cast
    calc (n.choose (k + u) : ℚ) * ((k + u).choose k : ℚ) * ((k : ℚ) + u - m) *
          ((m : ℚ) - k) ^ u * ((n : ℚ) - m) ^ (n - k - u)
        = (n.choose (k + u) * (k + u).choose k : ℚ) *
            ((u : ℚ) - ((m : ℚ) - k)) * ((m : ℚ) - k) ^ u * ((n : ℚ) - m) ^ (n - k - u) := by
            ring
      _ = ((n.choose k : ℚ) * ((n - k).choose u : ℚ)) *
            ((u : ℚ) - ((m : ℚ) - k)) * ((m : ℚ) - k) ^ u * ((n : ℚ) - m) ^ (n - k - u) := by
            rw [hcm]
      _ = (n.choose k : ℚ) * (((n - k).choose u : ℚ) *
            ((u : ℚ) - ((m : ℚ) - k)) * ((m : ℚ) - k) ^ u * ((n : ℚ) - m) ^ (n - k - u)) := by ring
  rw [hIco]
  set x : ℚ := (m : ℚ) - (k : ℚ)
  set y : ℚ := (n : ℚ) - (m : ℚ)
  have hsplit :
      (∑ u ∈ Finset.range (n - k + 1),
        ((n - k).choose u : ℚ) * ((u : ℚ) - x) * x ^ u * y ^ (n - k - u)) =
      (∑ u ∈ Finset.range (n - k + 1),
        (u : ℚ) * ((n - k).choose u : ℚ) * x ^ u * y ^ (n - k - u)) -
      x * ∑ u ∈ Finset.range (n - k + 1),
        ((n - k).choose u : ℚ) * x ^ u * y ^ (n - k - u) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsplit, binom_weighted_sum_rat (by omega : 1 ≤ n - k), binom_sum_rat]
  have hxy : x + y = ((n - k : ℕ) : ℚ) := by
    dsimp [x, y]; rw [Nat.cast_sub (by omega : k ≤ n)]; ring
  have hpow : (x + y) ^ (n - k) = (x + y) * (x + y) ^ (n - k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
  rw [hpow, hxy]
  ring

theorem card_compl_fin {n s : ℕ} (S : Finset (Fin n)) (hs : S.card = s) :
    (Finset.univ \ S).card = n - s := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hs]

private noncomputable def finFunSplitEquiv {n s : ℕ} (S : Finset (Fin n)) (hs : S.card = s)
    (α : Type*) : (Fin n → α) ≃ (Fin s → α) × (Fin (n - s) → α) where
  toFun x :=
    (fun a ↦ x (S.orderIsoOfFin hs a).1,
     fun b ↦ x ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs) b).1)
  invFun yz i :=
    if hi : i ∈ S then yz.1 ((S.orderIsoOfFin hs).symm ⟨i, hi⟩)
    else yz.2 (((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs)).symm
      ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  left_inv x := by funext i; dsimp only; split_ifs <;> simp
  right_inv yz := by
    rcases yz with ⟨y, z⟩; ext a
    · dsimp only; split_ifs with h
      · exact congrArg y ((S.orderIsoOfFin hs).symm_apply_apply a)
      · exact absurd (S.orderIsoOfFin hs a).2 h
    · dsimp only; split_ifs with h
      · exact absurd h
          (Finset.mem_sdiff.mp ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs) a).2).2
      · exact congrArg z
          (((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs)).symm_apply_apply a)

private theorem isPartialParkingFunction_of_shift_compl {n s t : ℕ} (S : Finset (Fin n))
    (hs : S.card = s) (ht1 : 1 ≤ t) (htn : t ≤ n) (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (hC : ∀ r ∈ Finset.univ \ S, n - t ≤ (x r).1) :
    IsPartialParkingFunction (fun u : Fin (n - s) ↦
      (⟨(x ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs) u).1).1 - (n - t), by
        have hlt := (x ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs) u).1).isLt
        omega⟩ : Fin t)) := by
  let eC := (Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs)
  rw [isPartialParkingFunction_iff_card_ge_le]; intro m; have hm := m.isLt
  let j : Fin n := ⟨m.1 + (n - t), by omega⟩
  have hxj := (isPartialParkingFunction_iff_card_ge_le x).mp
    ((isPartialParkingFunction_iff_isParkingFunction x).mpr hx) j
  have hle : (Finset.univ.filter fun u : Fin (n - s) ↦
      m ≤ (⟨(x (eC u).1).1 - (n - t), by
        have hlt := (x (eC u).1).isLt; omega⟩ : Fin t)).card ≤
      (Finset.univ.filter fun r : Fin n ↦ j ≤ x r).card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ (eC u).1) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ eC.injective (Subtype.ext h))
    have hmu : m.1 ≤ (x (eC u).1).1 - (n - t) := (Finset.mem_filter.mp hu).2
    have hge := hC _ (eC u).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change m.1 + (n - t) ≤ (x (eC u).1).1; omega
  have hj1 : j.1 = m.1 + (n - t) := rfl
  rw [hj1] at hxj; dsimp only [eC] at hle; omega

private theorem isParkingFunction_of_compl_partial {n s t : ℕ} (S : Finset (Fin n))
    (hs : S.card = s) (htn : t ≤ n) (x : Fin n → Fin n)
    (hS_low : ∀ j : Fin n, j.1 ≤ n - t → j.1 ≤ (S.filter fun r ↦ x r < j).card)
    (hS_bound : ∀ k : Fin n, n - t ≤ k.1 → S.card ≤ (S.filter fun r ↦ x r ≤ k).card)
    (y : Fin (n - s) → Fin t) (hy : IsPartialParkingFunction y)
    (hC_eq : ∀ u : Fin (n - s),
      (x ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs) u).1).1 = (y u).1 + (n - t)) :
    IsParkingFunction x := by
  rw [← isPartialParkingFunction_iff_isParkingFunction, isPartialParkingFunction_iff_card_ge_le]
  intro j
  by_cases hj : j.1 ≤ n - t
  · have hdisj0 : Disjoint (S.filter fun r ↦ x r < j)
        (Finset.univ.filter fun r : Fin n ↦ j ≤ x r) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        have h1 : (x r).1 < j.1 := (Finset.mem_filter.mp hr1).2
        have h2 : j.1 ≤ (x r).1 := (Finset.mem_filter.mp hr2).2; omega
    have hle0 := Finset.card_le_univ ((S.filter fun r ↦ x r < j) ∪
      (Finset.univ.filter fun r : Fin n ↦ j ≤ x r))
    rw [Finset.card_union_of_disjoint hdisj0, Fintype.card_fin] at hle0
    have hlow := hS_low j hj
    change (Finset.univ.filter fun r : Fin n ↦ j ≤ x r).card ≤ n - j.1; omega
  · have hjgt : n - t < j.1 := not_le.mp hj
    let eC := (Finset.univ \ S).orderIsoOfFin (card_compl_fin S hs)
    let m : Fin t := ⟨j.1 - (n - t), by omega⟩
    have hym := (isPartialParkingFunction_iff_card_ge_le y).mp hy m
    let k : Fin n := ⟨j.1 - 1, by omega⟩
    have hk_bound := hS_bound k (by change n - t ≤ j.1 - 1; omega)
    have hsub : (Finset.univ.filter fun r : Fin n ↦ j ≤ x r) ⊆
        (S \ S.filter fun r ↦ x r ≤ k) ∪
          ((Finset.univ.filter fun u : Fin (n - s) ↦ m ≤ y u).image fun u ↦ (eC u).1) := by
      intro r hr; have hrj : j.1 ≤ (x r).1 := (Finset.mem_filter.mp hr).2
      by_cases hrS : r ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrS, fun hle ↦ by
          have := (Finset.mem_filter.mp hle).2; change (x r).1 ≤ j.1 - 1 at this; omega⟩)
      · have hrC : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨eC.symm ⟨r, hrC⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩)
        have hce := hC_eq (eC.symm ⟨r, hrC⟩)
        have heq : (eC (eC.symm ⟨r, hrC⟩)).1 = r := congrArg Subtype.val (eC.apply_symm_apply _)
        rw [heq] at hce; change j.1 - (n - t) ≤ (y _).1; omega
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ S),
      Finset.card_image_of_injective _ fun _ _ h ↦ eC.injective (Subtype.ext h)] at hcard_le
    have hm1 : m.1 = j.1 - (n - t) := rfl
    rw [hm1] at hym
    change (Finset.univ.filter fun r : Fin n ↦ j ≤ x r).card ≤ n - j.1; omega

end Helpers

/-! ### General spot-`m` reduction -/

section SpotReduction

/-- Prefix count adequacy: for every `k ≤ m`, at least `k + 1` cars prefer spots `≤ k`. -/
@[expose, nolint defsWithUnderscore] def prefCountOK (m ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)) : Prop :=
  ∀ k : Fin (m + 1), k.1 + 1 ≤ (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card

/-- Decidability of `prefCountOK`. -/
@[nolint defsWithUnderscore]
instance instDecidablePrefCountOK (m ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)) :
    Decidable (prefCountOK m ℓ w) :=
  inferInstanceAs (Decidable (∀ k : Fin (m + 1),
    k.1 + 1 ≤ (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card))

/-- A preference word `w : Fin ℓ → Fin (m + 1)` has a lucky spot `m` if some car prefers spot `m`
and finds it unoccupied upon arrival. -/
@[expose, nolint defsWithUnderscore]
def hasLuckyLastSpot (m ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)) : Prop :=
  ∃ r : Fin ℓ, (w r).1 = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ parkPrefixOccupied w r.1

/-- Decidability of `hasLuckyLastSpot`. -/
@[nolint defsWithUnderscore]
instance instDecidableHasLuckyLastSpot (m ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)) :
    Decidable (hasLuckyLastSpot m ℓ w) :=
  inferInstanceAs (Decidable (∃ r : Fin ℓ,
    (w r).1 = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ parkPrefixOccupied w r.1))

/-- Preference words of length `ℓ` on `{0, ..., m}` that satisfy prefix adequacy and make spot
`m` lucky. -/
@[expose, nolint defsWithUnderscore] def validSpotWords (m ℓ : ℕ) : Finset (Fin ℓ → Fin (m + 1)) :=
  Finset.univ.filter fun w ↦ hasLuckyLastSpot m ℓ w ∧ prefCountOK m ℓ w

/-- Characterization of `Papers.arxiv_2412_07873.prefCountOK`. -/
theorem prefCountOK_iff (m ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)) :
    prefCountOK m ℓ w ↔
      ∀ k : Fin (m + 1), k.1 + 1 ≤ (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2412_07873.hasLuckyLastSpot`. -/
theorem hasLuckyLastSpot_iff (m ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)) :
    hasLuckyLastSpot m ℓ w ↔
      ∃ r : Fin ℓ, (w r).1 = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ parkPrefixOccupied w r.1 :=
  Iff.rfl

/-- Membership characterization of `Papers.arxiv_2412_07873.validSpotWords`. -/
theorem mem_validSpotWords {m ℓ : ℕ} {w : Fin ℓ → Fin (m + 1)} :
    w ∈ validSpotWords m ℓ ↔ hasLuckyLastSpot m ℓ w ∧ prefCountOK m ℓ w := by
  simp [validSpotWords]

theorem card_filter_lt_orderIso_self {n k : ℕ} (L : Finset (Fin n)) (hk : L.card = k)
    {idx : Fin n} (hidx : idx ∈ L) :
    (Finset.univ.filter fun r : Fin k ↦ (L.orderIsoOfFin hk r).1.1 < idx.1).card =
      ((L.orderIsoOfFin hk).symm ⟨idx, hidx⟩).1 := by
  let eL := L.orderIsoOfFin hk
  let r₀ := eL.symm ⟨idx, hidx⟩
  have hset : (Finset.univ.filter fun r : Fin k ↦ (eL r).1.1 < idx.1) =
      Finset.univ.filter fun r : Fin k ↦ r < r₀ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : idx = (eL r₀).1 := (congrArg Subtype.val (eL.apply_symm_apply ⟨idx, hidx⟩)).symm
    calc (eL r).1.1 < idx.1
        ↔ (eL r) < eL r₀ := by rw [heq]; rfl
      _ ↔ r < r₀ := eL.lt_iff_lt
  rw [hset]
  have hfin : (Finset.univ.filter fun r : Fin k ↦ r < r₀) = Finset.Iio r₀ := by
    ext r; simp
  rw [hfin, Fin.card_Iio]

private theorem parkPrefixOccupied_restrict_lt {n m : ℕ} (hm : m + 1 ≤ n)
    (L : Finset (Fin n)) (x : Fin n → Fin n)
    (hL : (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m) = L) :
    let eL := L.orderIsoOfFin rfl
    let w : Fin L.card → Fin (m + 1) := fun r ↦
      ⟨(x (eL r).1).1, by
        have hrF : (eL r).1 ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m := hL ▸ (eL r).2
        have := (Finset.mem_filter.mp hrF).2
        omega⟩
    ∀ (i : ℕ) (hi : i ≤ n) (p : Fin (m + 1)),
      ⟨p.1, by omega⟩ ∈ parkPrefixOccupied x i ↔
        p ∈ parkPrefixOccupied w (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i).card := by
  intro eL w i
  induction i with
  | zero =>
    intro _ p
    have h0 : (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < 0).card = 0 := by
      simp
    rw [h0, parkPrefixOccupied_zero, parkPrefixOccupied_zero]
    simp
  | succ i ih =>
    intro hi p
    have hi_lt : i < n := by omega
    let idx : Fin n := ⟨i, hi_lt⟩
    simp only [parkPrefixOccupied_succ x i, hi_lt, ↓reduceDIte]
    by_cases hidx : idx ∈ L
    · let r₀ := eL.symm ⟨idx, hidx⟩
      have hr₀_eq : (eL r₀).1 = idx := congrArg Subtype.val (eL.apply_symm_apply ⟨idx, hidx⟩)
      have hcnt_old :
          (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i).card = r₀.1 :=
        card_filter_lt_orderIso_self L rfl hidx
      have hset_succ :
          (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i + 1) =
            insert r₀ (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr h
          · refine Or.inl (eL.injective (Subtype.ext (Fin.ext ?_)))
            have hidx1 : (eL r₀).1.1 = i := congrArg Fin.val hr₀_eq
            omega
        · rintro (rfl | h)
          · rw [hr₀_eq]; exact Nat.lt_succ_self i
          · exact Nat.lt_succ_of_lt h
      have hr₀_not : r₀ ∉ Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        rw [hr₀_eq]
      have hcnt_new :
          (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i + 1).card = r₀.1 + 1 := by
        rw [hset_succ, Finset.card_insert_of_notMem hr₀_not, hcnt_old]
      simp only [hcnt_new, parkPrefixOccupied_succ w r₀.1, r₀.isLt, ↓reduceDIte]
      have hw_eq : (w r₀).1 = (x idx).1 := by dsimp [w]; rw [hr₀_eq]
      have hih_p : ∀ q : Fin (m + 1),
          ⟨q.1, by omega⟩ ∈ parkPrefixOccupied x i ↔ q ∈ parkPrefixOccupied w r₀.1 := by
        intro q; simpa [hcnt_old] using ih (by omega) q
      cases hpo_w : parkOutcome w r₀ with
      | none =>
        have hnone_le : ∀ q : Fin (m + 1), w r₀ ≤ q → q ∈ parkPrefixOccupied w r₀.1 := by
          intro q hle
          by_contra hqnot
          let avail := Finset.univ.filter fun j : Fin (m + 1) ↦
            w r₀ ≤ j ∧ j ∉ parkPrefixOccupied w r₀.1
          have hne : avail.Nonempty :=
            ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hqnot⟩⟩
          let k := avail.min' hne
          have hk_mem := Finset.mem_filter.mp (Finset.min'_mem avail hne)
          have hsome : parkOutcome w r₀ = some k :=
            (parkOutcome_eq_some_iff w r₀ k).mpr ⟨hk_mem.2.2, hk_mem.2.1, fun j hle_j hlt_j ↦ by
              by_contra hj_not
              exact not_lt.mpr (avail.min'_le j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_j, hj_not⟩)) hlt_j⟩
          rw [hpo_w] at hsome
          cases hsome
        have hpo_x_ge : ∀ k : Fin n, parkOutcome x idx = some k → m + 1 ≤ k.1 := by
          intro k hk
          have hspec := (parkOutcome_eq_some_iff x idx k).mp hk
          by_contra hk_le
          have hkm : k.1 ≤ m := by omega
          let q : Fin (m + 1) := ⟨k.1, by omega⟩
          have hq_occ := hnone_le q (by change (w r₀).1 ≤ k.1; rw [hw_eq]; exact hspec.2.1)
          exact hspec.1 ((hih_p q).mpr hq_occ)
        cases hpo_x : parkOutcome x idx with
        | none => simpa [hcnt_old] using ih (by omega) p
        | some k =>
          have hkm := hpo_x_ge k hpo_x
          rw [Finset.mem_insert]
          have hne : (⟨p.1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [hne, false_or]
          simpa [hcnt_old] using ih (by omega) p
      | some q₀ =>
        have hspec_w := (parkOutcome_eq_some_iff w r₀ q₀).mp hpo_w
        have hpo_x : parkOutcome x idx = some ⟨q₀.1, by omega⟩ := by
          rw [parkOutcome_eq_some_iff]
          refine ⟨fun hmem ↦ hspec_w.1 ((hih_p q₀).mp hmem), ?_, fun j hxij hjq ↦ ?_⟩
          · change (x idx).1 ≤ q₀.1; rw [← hw_eq]; exact hspec_w.2.1
          · have hjm : j.1 ≤ m := by
              have hlt : j.1 < q₀.1 := hjq
              have hqlt := q₀.isLt
              omega
            let qj : Fin (m + 1) := ⟨j.1, by omega⟩
            exact (hih_p qj).mpr (hspec_w.2.2 qj (by
              change (w r₀).1 ≤ j.1; rw [hw_eq]; exact hxij) hjq)
        rw [hpo_x, Finset.mem_insert, Finset.mem_insert]
        have hpeq : (⟨p.1, by omega⟩ : Fin n) = ⟨q₀.1, by omega⟩ ↔ p = q₀ := by
          constructor <;> intro h <;> exact Fin.ext (by
            have := congrArg Fin.val h; simpa using this)
        rw [hpeq]
        exact or_congr_right (hih_p p)
    · have hnot_le : m < (x idx).1 := by
        by_contra hle
        have hmem : idx ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
        rw [hL] at hmem
        exact hidx hmem
      have hset_same :
          (Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i + 1) =
            Finset.univ.filter fun r : Fin L.card ↦ (eL r).1.1 < i := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
          · exact h
          · exfalso
            have hreq : (eL r).1 = idx := Fin.ext heq
            exact hidx (hreq ▸ (eL r).2)
        · exact Nat.lt_succ_of_lt
      rw [hset_same]
      cases hpo_x : parkOutcome x idx with
      | none => exact ih (by omega) p
      | some k =>
        have hk_ge : m + 1 ≤ k.1 := by
          have := (parkOutcome_eq_some_iff x idx k).mp hpo_x
          have hle := this.2.1
          change (x idx).1 ≤ k.1 at hle; omega
        rw [Finset.mem_insert]
        have hne : (⟨p.1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [hne, false_or]
        exact ih (by omega) p

private theorem isLuckySpot_iff_hasLuckyLastSpot {n m : ℕ} (hm : m + 1 ≤ n)
    (L : Finset (Fin n)) (x : Fin n → Fin n)
    (hL : (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m) = L) :
    let eL := L.orderIsoOfFin rfl
    let w : Fin L.card → Fin (m + 1) := fun r ↦
      ⟨(x (eL r).1).1, by
        have hrF : (eL r).1 ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m := hL ▸ (eL r).2
        have := (Finset.mem_filter.mp hrF).2; omega⟩
    IsLuckySpot x ⟨m, by omega⟩ ↔ hasLuckyLastSpot m L.card w := by
  intro eL w
  have hocc := parkPrefixOccupied_restrict_lt hm L x hL
  rw [isLuckySpot_iff]
  constructor
  · rintro ⟨i, hpo, hxi⟩
    have hiL : i ∈ L := hL ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxi]⟩
    let r := eL.symm ⟨i, hiL⟩
    have hr_eq : (eL r).1 = i := congrArg Subtype.val (eL.apply_symm_apply ⟨i, hiL⟩)
    refine ⟨r, ?_, ?_⟩
    · dsimp [w]; rw [hr_eq, hxi]
    · intro hmem
      have hspec := (parkOutcome_eq_some_iff x i ⟨m, by omega⟩).mp hpo
      have hmem' := (hocc i.1 (le_of_lt i.2) ⟨m, Nat.lt_succ_self m⟩).mpr
        (by rwa [card_filter_lt_orderIso_self L rfl hiL])
      exact hspec.1 hmem'
  · rintro ⟨r, hwr, hnot⟩
    refine ⟨(eL r).1, ?_, Fin.ext hwr⟩
    rw [parkOutcome_eq_some_iff]
    refine ⟨fun hmem ↦ hnot ?_, le_of_eq (Fin.ext hwr), fun j hxij hjm ↦ ?_⟩
    · have hmem' := (hocc (eL r).1.1 (le_of_lt (eL r).1.2) ⟨m, Nat.lt_succ_self m⟩).mp hmem
      have hcnt : (Finset.univ.filter fun u : Fin L.card ↦ (eL u).1.1 < (eL r).1.1).card = r.1 :=
        (card_filter_lt_orderIso_self L rfl (eL r).2).trans
          (congrArg Fin.val (eL.symm_apply_apply r))
      rwa [hcnt] at hmem'
    · have h1 : (x (eL r).1).1 ≤ j.1 := hxij
      have h2 : j.1 < m := hjm
      have hwr' : (x (eL r).1).1 = m := hwr
      omega

private theorem card_spot_fiber {n m : ℕ} (hm : m + 1 ≤ n)
    (L : Finset (Fin n)) (hL : m + 1 ≤ L.card) :
    ((parkingFunctions n).filter fun x ↦
        IsLuckySpot x ⟨m, by omega⟩ ∧
          (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m) = L).card =
      (validSpotWords m L.card).card *
        (partialParkingFunctions (n - L.card) (n - (m + 1))).card := by
  classical
  let ℓ : ℕ := L.card
  let C : Finset (Fin n) := Finset.univ \ L
  let eL : Fin ℓ ≃o L := L.orderIsoOfFin rfl
  let eC : Fin (n - ℓ) ≃o C := C.orderIsoOfFin (card_compl_fin L rfl)
  let W' : Finset (Fin ℓ → Fin n) := (validSpotWords m ℓ).image
    fun w r ↦ ⟨(w r).1, by have := (w r).isLt; omega⟩
  let Y' : Finset (Fin (n - ℓ) → Fin n) := (partialParkingFunctions (n - ℓ) (n - (m + 1))).image
    fun (y : Fin (n - ℓ) → Fin (n - (m + 1))) u ↦
      ⟨(y u).1 + (m + 1), by have := (y u).isLt; omega⟩
  have hW'card : W'.card = (validSpotWords m ℓ).card :=
    Finset.card_image_of_injective _ fun w₁ w₂ h ↦ funext fun r ↦
      Fin.ext (by have := congrArg Fin.val (congrFun h r); simpa using this)
  have hY'card : Y'.card = (partialParkingFunctions (n - ℓ) (n - (m + 1))).card :=
    Finset.card_image_of_injective _ fun y₁ y₂ h ↦ funext fun u ↦
      Fin.ext (by have := congrArg Fin.val (congrFun h u); dsimp only at this; omega)
  rw [← hW'card, ← hY'card, ← Finset.card_product W' Y']
  refine Finset.card_equiv (finFunSplitEquiv L rfl (Fin n)) fun x ↦ ?_
  simp only [Finset.mem_filter, mem_parkingFunctions, Finset.mem_product,
    finFunSplitEquiv, Equiv.coe_fn_mk]
  change (IsParkingFunction x ∧ IsLuckySpot x ⟨m, by omega⟩ ∧
      (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m) = L) ↔
    (fun r ↦ x (eL r).1) ∈ W' ∧ (fun u ↦ x (eC u).1) ∈ Y'
  constructor
  · rintro ⟨hxpf, hlucky, hLeq⟩
    have hL_le : ∀ r : Fin ℓ, (x (eL r).1).1 ≤ m := fun r ↦ by
      have hrF : (eL r).1 ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m := by
        rw [hLeq]; exact (eL r).2
      exact (Finset.mem_filter.mp hrF).2
    let w : Fin ℓ → Fin (m + 1) := fun r ↦ ⟨(x (eL r).1).1, by have := hL_le r; omega⟩
    have hw_lucky : hasLuckyLastSpot m ℓ w :=
      (isLuckySpot_iff_hasLuckyLastSpot hm L x hLeq).mp hlucky
    have hw_pref : prefCountOK m ℓ w := fun k ↦ by
      have hge := (isParkingFunction_iff_card_lt_ge x).mp hxpf (k.1 + 1) (by omega)
      have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ (x i).1 < k.1 + 1).card =
          (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card := by
        refine Finset.card_bij (fun i hi ↦ eL.symm ⟨i, hLeq ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hi).2; omega⟩⟩)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [w]
            have heq : (eL (eL.symm ⟨i, hLeq ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩⟩)).1 = i :=
              congrArg Subtype.val (eL.apply_symm_apply _)
            rw [heq]
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun i₁ _ i₂ _ h ↦ by
            have := congrArg (fun r ↦ (eL r).1) h
            simpa using this)
          (fun r hr ↦ ⟨(eL r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hr).2; dsimp [w] at this; omega⟩,
            by simp⟩)
      omega
    have hw_mem : w ∈ validSpotWords m ℓ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw_lucky, hw_pref⟩
    have hw_eq : (fun r ↦ (⟨(w r).1, by have := (w r).isLt; omega⟩ : Fin n)) =
        fun r ↦ x (eL r).1 := funext fun r ↦ Fin.ext rfl
    have hgt_C : ∀ r ∈ C, m + 1 ≤ (x r).1 := fun r hr ↦ by
      have : r ∉ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m :=
        hLeq ▸ (Finset.mem_sdiff.mp hr).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    let y : Fin (n - ℓ) → Fin (n - (m + 1)) := fun u ↦
      ⟨(x (eC u).1).1 - (m + 1), by
        have hge := hgt_C _ (eC u).2; have hlt := (x (eC u).1).isLt; omega⟩
    refine ⟨Finset.mem_image.mpr ⟨w, hw_mem, hw_eq⟩, Finset.mem_image.mpr ⟨y, ?_,
      funext fun u ↦ Fin.ext
        (by have hge := hgt_C _ (eC u).2
            change (x (eC u).1).1 - (m + 1) + (m + 1) = (x (eC u).1).1; omega)⟩⟩
    rcases Nat.eq_zero_or_pos (n - ℓ) with h0 | hpos
    · exact mem_partialParkingFunctions.mpr (isPartialParkingFunction_iff.mpr
        fun u ↦ Fin.elim0 (h0 ▸ u))
    · have ht1 : 1 ≤ n - (m + 1) := by
        have hℓn : ℓ ≤ n := by simpa [ℓ] using L.card_le_univ
        omega
      have hshift := isPartialParkingFunction_of_shift_compl L rfl
        ht1 (Nat.sub_le n (m + 1)) x hxpf
        (fun r hr ↦ by have := hgt_C r hr; omega)
      convert mem_partialParkingFunctions.mpr hshift using 2
      apply Fin.ext; dsimp [y, C, eC]; omega
  · rintro ⟨hwW', hyY'⟩
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hwW'
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.mem_image.mp hyY'
    have hy_pf : IsPartialParkingFunction y := mem_partialParkingFunctions.mp hy_mem
    obtain ⟨_, hw_lucky, hw_pref⟩ := Finset.mem_filter.mp hw
    have hxL : ∀ i (hiL : i ∈ L), x i = ⟨(w (eL.symm ⟨i, hiL⟩)).1, by
        have := (w (eL.symm ⟨i, hiL⟩)).isLt; omega⟩ := fun i hiL ↦ by
      simpa using (congrFun hw_eq (eL.symm ⟨i, hiL⟩)).symm
    have hxC : ∀ i (hiC : i ∈ C), x i = ⟨(y (eC.symm ⟨i, hiC⟩)).1 + (m + 1), by
        have := (y (eC.symm ⟨i, hiC⟩)).isLt; omega⟩ := fun i hiC ↦ by
      simpa using (congrFun hy_eq (eC.symm ⟨i, hiC⟩)).symm
    have hLeq : (Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m) = L := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hiL : i ∈ L
      · rw [hxL i hiL]; refine ⟨fun _ ↦ hiL, fun _ ↦ ?_⟩
        have hlt := (w (eL.symm ⟨i, hiL⟩)).isLt
        exact Nat.le_of_lt_succ hlt
      · rw [hxC i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiL⟩)]
        exact ⟨fun h ↦ by change _ + (m + 1) ≤ m at h; omega, fun h ↦ absurd h hiL⟩
    have hxpf : IsParkingFunction x :=
      isParkingFunction_of_compl_partial L rfl (Nat.sub_le n (m + 1)) x
        (fun j hj ↦ by
          have hj_le : j.1 ≤ m + 1 := by omega
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · simp [hj0]
          · rcases eq_or_lt_of_le hj_le with hjeq | hjlt
            · have hsub : L ⊆ L.filter fun i ↦ x i < j := fun i hiL ↦ Finset.mem_filter.mpr ⟨hiL, by
                have hiF : i ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m := by
                  rw [hLeq]; exact hiL
                have hle1 : (x i).1 ≤ m := (Finset.mem_filter.mp hiF).2
                have hj1 : j.1 = m + 1 := by omega
                exact Fin.lt_def.mpr (by omega)⟩
              have hle := Finset.card_le_card hsub
              change j.1 ≤ (L.filter fun i ↦ x i < j).card; omega
            · let k : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
              have hk_pref := hw_pref k
              have hsub : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card ≤
                  (L.filter fun i ↦ x i < j).card := by
                refine Finset.card_le_card_of_injOn (fun r ↦ (eL r).1) (fun r hr ↦ ?_)
                  (fun _ _ _ _ h ↦ eL.injective (Subtype.ext h))
                refine Finset.mem_filter.mpr ⟨(eL r).2, Fin.lt_def.mpr ?_⟩
                simp only [hxL (eL r).1 (eL r).2, Fin.val_mk]
                have heq : eL.symm ⟨(eL r).1, (eL r).2⟩ = r := eL.symm_apply_apply r
                rw [heq]
                have := (Finset.mem_filter.mp hr).2
                have hk1 : k.1 = j.1 - 1 := rfl
                omega
              have hm1 : n - (n - (m + 1)) = m + 1 := by omega
              have hk1 : k.1 = j.1 - 1 := rfl
              omega)
        (fun k hk ↦ Finset.card_le_card fun i hiL ↦ Finset.mem_filter.mpr ⟨hiL, by
          have hiF : i ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m := by
            rw [hLeq]; exact hiL
          have hle1 : (x i).1 ≤ m := (Finset.mem_filter.mp hiF).2
          have hm1 : n - (n - (m + 1)) = m + 1 := by omega
          have hk' : m + 1 ≤ k.1 := by omega
          exact Fin.le_def.mpr (by omega)⟩)
        y hy_pf (fun u ↦ by
          have h := congrArg Fin.val (congrFun hy_eq u)
          simpa [eC, Nat.sub_sub_self hm] using h.symm)
    refine ⟨hxpf, ?_, hLeq⟩
    have hw_fun : (fun r : Fin ℓ ↦ ⟨(x (eL r).1).1, by
        have hrF : (eL r).1 ∈ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m := by
          rw [hLeq]; exact (eL r).2
        have := (Finset.mem_filter.mp hrF).2; omega⟩) = w := funext fun r ↦ Fin.ext (by
      have := congrArg Fin.val (congrFun hw_eq r); simpa using this.symm)
    have hl := (isLuckySpot_iff_hasLuckyLastSpot hm L x hLeq).mpr
    exact hl (by convert hw_lucky)

theorem luckySpotCount_eq_sum_validSpotWords {n m : ℕ} (hm : m + 1 ≤ n) :
    luckySpotCount n ⟨m, by omega⟩ =
      ∑ ℓ ∈ Finset.Icc (m + 1) n,
        n.choose ℓ * (validSpotWords m ℓ).card *
          (partialParkingFunctions (n - ℓ) (n - (m + 1))).card := by
  classical
  rw [luckySpotCount_def]
  let T := (parkingFunctions n).filter fun x ↦ IsLuckySpot x ⟨m, by omega⟩
  let projL : (Fin n → Fin n) → Finset (Fin n) :=
    fun x ↦ Finset.univ.filter fun i : Fin n ↦ (x i).1 ≤ m
  have hsum_pow : T.card = ∑ L ∈ (Finset.univ : Finset (Fin n)).powerset,
      (T.filter fun x ↦ projL x = L).card :=
    Finset.card_eq_sum_card_fiberwise (f := projL) (s := T)
      (t := (Finset.univ : Finset (Fin n)).powerset)
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
  have hfib :
      ∑ L ∈ (Finset.univ : Finset (Fin n)).powerset, (T.filter fun x ↦ projL x = L).card =
        ∑ ℓ ∈ Finset.range (n + 1),
          ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
            (T.filter fun x ↦ projL x = L).card := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n)).powerset) (t := Finset.range (n + 1))
      (g := Finset.card) (fun L _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using L.card_le_univ)))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext L; simp [Finset.mem_powersetCard]
  rw [hsum_pow, hfib]
  have hm_le : m + 1 ≤ n + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hm_le]
  have hsmall : ∑ ℓ ∈ Finset.range (m + 1),
      ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        (T.filter fun x ↦ projL x = L).card = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun L hL ↦ ?_
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx hLeq ↦ ?_)
    have hge := (isParkingFunction_iff_card_lt_ge x).mp
      (mem_parkingFunctions.mp (Finset.mem_filter.mp hx).1) (m + 1) hm
    have hfeq : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < m + 1) = projL x := by
      ext i; simp only [projL, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfeq, hLeq, (Finset.mem_powersetCard.mp hL).2] at hge
    have := Finset.mem_range.mp hℓ; omega
  rw [hsmall, zero_add, show Finset.Ico (m + 1) (n + 1) = Finset.Icc (m + 1) n by
    ext ℓ; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓm := (Finset.mem_Icc.mp hℓ).1
  have hconst : ∀ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
      (T.filter fun x ↦ projL x = L).card =
        (validSpotWords m ℓ).card *
          (partialParkingFunctions (n - ℓ) (n - (m + 1))).card := fun L hL ↦ by
    have hLc := (Finset.mem_powersetCard.mp hL).2
    rw [show T.filter (fun x ↦ projL x = L) = (parkingFunctions n).filter fun x ↦
          IsLuckySpot x ⟨m, by omega⟩ ∧ projL x = L by ext x; simp [T, and_assoc],
      card_spot_fiber hm L (hLc ▸ hℓm), hLc]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

end SpotReduction

end Papers.arxiv_2412_07873
