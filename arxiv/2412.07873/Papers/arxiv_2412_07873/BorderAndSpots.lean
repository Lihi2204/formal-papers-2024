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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2412_07873.PollakEnumeration

import PaperLib.Combinatorics.ParkingFunction.Excess
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Border Joint Counts, Row Sums, Lucky Spot 2 Formula, and Asymptotics

Formalization of the four border formulas for `q_n(i, j)`, the lucky-car row sums, the exact
counts for lucky spots `1`, `2`, and `n` (in 0-indexed coordinates, spots `0`, `1`, and `n - 1`),
the asymptotic probabilities for spots `1` and `2`, and the column-sum polynomial conjecture from
Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars
and lucky spots in parking functions* (`lucky.tex`,
`arXiv:2412.07873v1`, Section 3).

## Main declarations

- **Border joint counts**: `luckyCarSpotCount_last_car` (Bottom),
  `luckyCarSpotCount_zero_car` (Top), `luckyCarSpotCount_last_spot` (Right),
  `luckyCarSpotCount_zero_spot_rat` / `luckyCarSpotCount_zero_spot` (Left).
- **Lucky-car row sums**: `luckyCarCount_eq_rat`, `luckyCarCount_eq`.
- **Lucky-spot column sums (Theorem 3.1, Observations 3.1–3.2)**:
  `luckySpotCount_zero`, `sum_luckyCarSpotCount_zero`, `four_mul_luckySpotCount_one`,
  `luckySpotCount_one_rat`, `luckySpotCount_last`, `sum_luckyCarSpotCount_last`.
- **Table 2 asymptotics and Conjecture 3.1**: `tendsto_luckySpotProb_zero`,
  `tendsto_luckySpotProb_one`, `LuckySpotColumnConjecture`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 3, lines 174–345): Lemma 3.1
(lines 174–199), Corollary 3.1 (lines 204–209), Observation 3.1 (lines 238–243), Theorem 3.1
(lines 247–300), Table 2 asymptotics (lines 313–329), Conjecture 3.1 (lines 333–335), and
Observation 3.2 (lines 339–344).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics Filter Topology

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

private theorem binom_sum_rat (m : ℕ) (x y : ℚ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * x ^ k * y ^ (m - k) = (x + y) ^ m := by
  rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem binom_weighted_sum_rat {m : ℕ} (hm : 1 ≤ m) (x y : ℚ) :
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

private theorem card_compl_fin {n s : ℕ} (S : Finset (Fin n)) (hs : S.card = s) :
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
  have hjlt : j.1 < n := j.isLt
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

/-! ### Border formulas for `q_n(i, j)` (Lemma 3.1) -/

section BorderFormulas

private theorem isLuckyCar_last_iff_card_le_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → Fin n}
    (hx : IsParkingFunction x) {j : Fin n} (hlast : x ⟨n - 1, by omega⟩ = j) :
    IsLuckyCar x ⟨n - 1, by omega⟩ ↔
      (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card = j.1 + 1 := by
  let lastCar : Fin n := ⟨n - 1, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≤ j
  have hjlt : j.1 < n := j.isLt
  constructor
  · intro hlucky
    have hjnot : j ∉ parkPrefixOccupied x (n - 1) := by
      simpa [lastCar, hlast] using (isLuckyCar_iff_notMem_parkPrefixOccupied x lastCar).mp hlucky
    have hsub : (A.erase lastCar).image (parkedSpot x) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < j := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hne, hiA⟩ := Finset.mem_erase.mp hi
      have hxi : x i ≤ j := (Finset.mem_filter.mp hiA).2
      have hilt : i.1 < n - 1 := by
        have h1 : i.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        have h2 := i.isLt; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · exact hjnot ((mem_parkPrefixOccupied_iff x (n - 1) j).mpr
          ⟨i, hilt, heq ▸ parkOutcome_eq_some_parkedSpot hx i⟩)
      · have hjmem := ((parkOutcome_eq_some_iff x i (parkedSpot x i)).mp
          (parkOutcome_eq_some_parkedSpot hx i)).2.2 j hxi hgt
        exact hjnot (parkPrefixOccupied_mono x hilt.le hjmem)
    have hcard_lt : (Finset.univ.filter fun k : Fin n ↦ k < j).card = j.1 := by
      rw [← Finset.card_range j.1]
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans hjlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
    have herase_le : (A.erase lastCar).card ≤ j.1 := by
      rw [← Finset.card_image_of_injOn (parkedSpot_injective hx).injOn, ← hcard_lt]
      exact Finset.card_le_card hsub
    have hmem : lastCar ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hlast⟩
    have hadd := Finset.card_erase_add_one hmem
    have hge := (isParkingFunction_iff_card_lt_ge x).mp hx (j.1 + 1) hjlt
    have hfeq : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < j.1 + 1) = A := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hfeq] at hge; change j.1 + 1 ≤ A.card at hge; rw [← hadd] at hge ⊢; omega
  · intro hcard
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ parkedSpot x i ≤ j
    have hBA : B ⊆ A := fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (le_parkedSpot x i).trans (Finset.mem_filter.mp hi).2⟩
    have hBcard : B.card = j.1 + 1 := by
      rw [← Fin.card_Iic j]
      refine Finset.card_bij (fun i _ ↦ parkedSpot x i)
        (fun i hi ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ parkedSpot_injective hx h)
        (fun k hk ↦ ⟨(parkedEquiv hx).symm k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [parkedSpot_parkedEquiv_symm]; exact Finset.mem_Iic.mp hk⟩,
          parkedSpot_parkedEquiv_symm hx k⟩)
    change A.card = j.1 + 1 at hcard
    have hBeqA : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
    have hlastB : lastCar ∈ B :=
      hBeqA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hlast⟩
    have hle : parkedSpot x lastCar ≤ j := (Finset.mem_filter.mp hlastB).2
    have hge : j ≤ parkedSpot x lastCar := hlast ▸ le_parkedSpot x lastCar
    exact (isLuckyCar_iff_parkedSpot_eq hx lastCar).mpr ((le_antisymm hle hge).trans hlast.symm)

private theorem card_filter_le_succ {m : ℕ} (y : Fin (m + 1) → Fin (m + 1)) (j : Fin (m + 1)) :
    ((Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ j).erase 0).card =
      (Finset.univ.filter fun r : Fin m ↦ y r.succ ≤ j).card :=
  (Finset.card_bij (fun r _ ↦ r.succ)
    (fun r hr ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun i hi ↦ ⟨i.pred (Finset.mem_erase.mp hi).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [Fin.succ_pred] using (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2⟩,
      Fin.succ_pred i (Finset.mem_erase.mp hi).1⟩)).symm

private theorem card_tight_fiber_succ {m : ℕ} (j : Fin (m + 1)) (hj : j.1 < m)
    (S : Finset (Fin m)) (hScard : S.card = j.1) :
    ((parkingFunctions (m + 1)).filter fun x ↦
        x 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.1 + 1 ∧
          (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j) = S).card =
      (parkingFunctions j.1).card * (parkingFunctions (m - j.1)).card := by
  classical
  let C : Finset (Fin m) := Finset.univ \ S
  let eS : Fin j.1 ≃o S := S.orderIsoOfFin hScard
  let eC : Fin (m - j.1) ≃o C := C.orderIsoOfFin (card_compl_fin S hScard)
  let e := (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin (m + 1))).symm.trans
    ((Equiv.refl (Fin (m + 1))).prodCongr (finFunSplitEquiv S hScard (Fin (m + 1))))
  let U : Finset (Fin j.1 → Fin (m + 1)) := (parkingFunctions j.1).image
    fun y a ↦ ⟨(y a).1, (y a).2.trans j.2⟩
  let V : Finset (Fin (m - j.1) → Fin (m + 1)) := (parkingFunctions (m - j.1)).image
    fun z b ↦ ⟨j.1 + 1 + (z b).1, by have := (z b).2; omega⟩
  have hUcard : U.card = (parkingFunctions j.1).card := Finset.card_image_of_injective _
    fun _ _ h ↦ funext fun a ↦ Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (congrFun h a))
  have hVcard : V.card = (parkingFunctions (m - j.1)).card := Finset.card_image_of_injective _
    fun _ _ h ↦ funext fun b ↦
      Fin.ext (by have := congrArg (Fin.val : Fin (m + 1) → ℕ) (congrFun h b); dsimp at this; omega)
  have hprod : ({j} : Finset (Fin (m + 1))).card * (U.card * V.card) =
      (parkingFunctions j.1).card * (parkingFunctions (m - j.1)).card := by simp [hUcard, hVcard]
  rw [← hprod, ← Finset.card_product U V,
    ← Finset.card_product ({j} : Finset (Fin (m + 1))) (U ×ˢ V)]
  refine Finset.card_equiv e fun x ↦ ?_
  simp only [U, V, Finset.mem_filter, mem_parkingFunctions, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_image, e, Equiv.trans_apply, Fin.consEquiv_symm_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, finFunSplitEquiv, Equiv.coe_fn_mk]
  change (IsParkingFunction x ∧ x 0 = j ∧
      (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.1 + 1 ∧
      (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j) = S) ↔
    x 0 = j ∧
      (∃ y, IsParkingFunction y ∧ (fun a ↦ ⟨(y a).1, (y a).2.trans j.2⟩) =
        fun a ↦ x (eS a).1.succ) ∧
      (∃ z, IsParkingFunction z ∧ (fun b ↦ ⟨j.1 + 1 + (z b).1, by have := (z b).2; omega⟩) =
        fun b ↦ x (eC b).1.succ)
  constructor
  · rintro ⟨hxpf, hx0, hcard, hpx⟩
    have hgt_C : ∀ r ∈ C, j.1 + 1 ≤ (x r.succ).1 := fun r hr ↦ by
      have hrnot : r ∉ Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j :=
        hpx ▸ (Finset.mem_sdiff.mp hr).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrnot
      have : j.1 < (x r.succ).1 := hrnot; omega
    refine ⟨hx0, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · refine ⟨fun a ↦ Fin.elim0 (hj0 ▸ a), ?_, funext fun a ↦ Fin.elim0 (hj0 ▸ a)⟩
        rw [← isPartialParkingFunction_iff_isParkingFunction, isPartialParkingFunction_iff]
        exact fun a ↦ Fin.elim0 (hj0 ▸ a)
      · have hlt_S : ∀ r ∈ S, (x r.succ).1 < j.1 := fun r hr ↦ by
          let A := Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) < j.1
          have hAsub : A ⊆ S.image Fin.succ := fun i hi ↦ by
            have hile : (x i).1 < j.1 := (Finset.mem_filter.mp hi).2
            have hi0 : i ≠ 0 := fun h0 ↦ by subst h0; rw [hx0] at hile; omega
            refine Finset.mem_image.mpr ⟨i.pred hi0, ?_, Fin.succ_pred i hi0⟩
            rw [← hpx]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
            change (x i).1 ≤ j.1; omega
          have hAB : A = S.image Fin.succ := Finset.eq_of_subset_of_card_le hAsub
            (by rw [Finset.card_image_of_injective _ (Fin.succ_injective _), hScard]
                exact (isParkingFunction_iff_card_lt_ge x).mp hxpf j.1 j.2.le)
          have hmemA : r.succ ∈ A := hAB.symm ▸ Finset.mem_image_of_mem Fin.succ hr
          exact (Finset.mem_filter.mp hmemA).2
        let y : Fin j.1 → Fin j.1 := fun a ↦ ⟨(x (eS a).1.succ).1, hlt_S (eS a).1 (eS a).2⟩
        refine ⟨y, (isParkingFunction_iff_card_lt_ge y).mpr fun k hk ↦ ?_,
          funext fun a ↦ Fin.ext rfl⟩
        have hce : (Finset.univ.filter fun a : Fin j.1 ↦ (y a : ℕ) < k).card =
            (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) < k).card := by
          refine Finset.card_bij (fun a _ ↦ (eS a).1.succ)
            (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h ↦ eS.injective (Subtype.ext (Fin.succ_injective _ h))) (fun i hi ↦ ?_)
          have hile : (x i).1 < k := (Finset.mem_filter.mp hi).2
          have hi0 : i ≠ 0 := fun h0 ↦ by subst h0; rw [hx0] at hile; omega
          have hrS : i.pred hi0 ∈ S := by
            rw [← hpx]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
            change (x i).1 ≤ j.1; omega
          refine ⟨eS.symm ⟨i.pred hi0, hrS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [Fin.succ_pred]⟩
          simp only [y, OrderIso.apply_symm_apply, Fin.succ_pred]; exact hile
        rw [hce]; exact (isParkingFunction_iff_card_lt_ge x).mp hxpf k (hk.trans j.2.le)
    · let z : Fin (m - j.1) → Fin (m - j.1) := fun b ↦
        ⟨(x (eC b).1.succ).1 - (j.1 + 1), by have := (x (eC b).1.succ).2; omega⟩
      refine ⟨z, (isPartialParkingFunction_iff_isParkingFunction z).mp ?_,
        funext fun b ↦ Fin.ext (by have := hgt_C (eC b).1 (eC b).2; dsimp [z]; omega)⟩
      rw [isPartialParkingFunction_iff_card_ge_le]; intro k
      have hxk := (isPartialParkingFunction_iff_card_ge_le x).mp
        ((isPartialParkingFunction_iff_isParkingFunction x).mpr hxpf) ⟨j.1 + 1 + k.1, by omega⟩
      have hle : (Finset.univ.filter fun b : Fin (m - j.1) ↦ k ≤ z b).card ≤
          (Finset.univ.filter fun i : Fin (m + 1) ↦ ⟨j.1 + 1 + k.1, by omega⟩ ≤ x i).card := by
        refine Finset.card_le_card_of_injOn (fun b ↦ (eC b).1.succ) (fun b hb ↦ ?_)
          (fun _ _ _ _ h ↦ eC.injective (Subtype.ext (Fin.succ_injective _ h)))
        have hbk : k.1 ≤ (z b).1 := (Finset.mem_filter.mp hb).2
        have hge := hgt_C (eC b).1 (eC b).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change j.1 + 1 + k.1 ≤ (x (eC b).1.succ).1; dsimp [z] at hbk; omega
      dsimp only at hxk; omega
  · rintro ⟨hx0, ⟨y, hy, hy_eq⟩, ⟨z, hz, hz_eq⟩⟩
    have hxS : ∀ r (hrS : r ∈ S), x r.succ = ⟨(y (eS.symm ⟨r, hrS⟩)).1, (y _).2.trans j.2⟩ :=
      fun r hrS ↦ by simpa using (congrFun hy_eq (eS.symm ⟨r, hrS⟩)).symm
    have hxC : ∀ r (hrC : r ∈ C), x r.succ = ⟨j.1 + 1 + (z (eC.symm ⟨r, hrC⟩)).1,
        by have := (z (eC.symm ⟨r, hrC⟩)).2; omega⟩ :=
      fun r hrC ↦ by simpa using (congrFun hz_eq (eC.symm ⟨r, hrC⟩)).symm
    have hpx : (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j) = S := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrS : r ∈ S
      · rw [hxS r hrS]; exact ⟨fun _ ↦ hrS, fun _ ↦ le_of_lt (y _).2⟩
      · rw [hxC r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩)]
        exact ⟨fun h ↦ by change j.1 + 1 + _ ≤ j.1 at h; omega, fun h ↦ absurd h hrS⟩
    have hcard_j : (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.1 + 1 := by
      have hbi := card_filter_le_succ x j
      have hmem0 : (0 : Fin (m + 1)) ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j := by
        simp [hx0]
      rw [Finset.card_erase_of_mem hmem0, hpx, hScard] at hbi
      have hpos := Finset.card_pos.mpr ⟨0, hmem0⟩; omega
    refine ⟨(isParkingFunction_iff_card_lt_ge x).mpr fun k hk ↦ ?_, hx0, hcard_j, hpx⟩
    rcases le_or_gt k j.1 with hle | hgt
    · refine ((isParkingFunction_iff_card_lt_ge y).mp hy k hle).trans
        (Finset.card_le_card_of_injOn (fun a : Fin j.1 ↦ (eS a).1.succ) (fun a ha ↦ ?_)
          (fun _ _ _ _ h ↦ eS.injective (Subtype.ext (Fin.succ_injective _ h))))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hxS (eS a).1 (eS a).2]; change (y (eS.symm (eS a))).1 < k
      rw [OrderIso.symm_apply_apply]; exact ha
    · have hzm := (isParkingFunction_iff_card_lt_ge z).mp hz (k - (j.1 + 1)) (by omega)
      let L := Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j
      let R := (Finset.univ.filter fun b : Fin (m - j.1) ↦
          (z b : ℕ) < k - (j.1 + 1)).image (fun b ↦ (eC b).1.succ)
      have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun i hiL hiR ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hiR
        have hle : (x (eC b).1.succ).1 ≤ j.1 := (Finset.mem_filter.mp hiL).2
        rw [hxC (eC b).1 (eC b).2] at hle; dsimp only at hle; omega
      have hsub : L ∪ R ⊆ Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) < k := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hi with hiL | hiR
        · have hle : (x i).1 ≤ j.1 := (Finset.mem_filter.mp hiL).2; omega
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hiR
          rw [hxC (eC b).1 (eC b).2]
          have hble : (z b).1 < k - (j.1 + 1) := (Finset.mem_filter.mp hb).2
          change j.1 + 1 + (z (eC.symm (eC b))).1 < k; rw [OrderIso.symm_apply_apply]; omega
      have hRcard : R.card = (Finset.univ.filter fun b : Fin (m - j.1) ↦
          (z b : ℕ) < k - (j.1 + 1)).card := Finset.card_image_of_injective _
        fun _ _ h ↦ eC.injective (Subtype.ext (Fin.succ_injective _ h))
      have htot := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hRcard] at htot
      have hLcard : L.card = j.1 + 1 := hcard_j; omega

/-- **Lemma 3.1 (Bottom)**: the number of parking functions of length `n ≥ 1` in which the last car
`⟨n - 1, by omega⟩` prefers and parks in spot `j : Fin n` equals
`(n - 1).choose j.1 * (j.1 + 1) ^ (j.1 - 1) * (n - j.1) ^ (n - j.1 - 2)`. -/
theorem luckyCarSpotCount_last_car {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    luckyCarSpotCount n ⟨n - 1, by omega⟩ j =
      (n - 1).choose j.1 * (j.1 + 1) ^ (j.1 - 1) * (n - j.1) ^ (n - j.1 - 2) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [luckyCarSpotCount_def]
  have heq_set :
      ((parkingFunctions (m + 1)).filter fun x ↦
          x ⟨m + 1 - 1, by omega⟩ = j ∧ IsLuckyCar x ⟨m + 1 - 1, by omega⟩) =
        (parkingFunctions (m + 1)).filter fun x ↦
          x (Fin.last m) = j ∧
            (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.1 + 1 := by
    ext x; simp only [Finset.mem_filter, mem_parkingFunctions]
    refine and_congr_right fun hx ↦ ?_
    have hfin : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hsub
    rw [hfin]; exact and_congr_right fun hlast ↦ isLuckyCar_last_iff_card_le_eq hn hx hlast
  rw [heq_set]
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 (Fin.last m)
  have hswap_card :
      ((parkingFunctions (m + 1)).filter fun x ↦
          x (Fin.last m) = j ∧
            (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.1 + 1).card =
        ((parkingFunctions (m + 1)).filter fun y ↦
          y 0 = j ∧
            (Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ j).card = j.1 + 1).card := by
    refine Finset.card_bij (fun x _ ↦ x ∘ σ) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ funext fun k ↦ by simpa [Function.comp_apply, σ] using congrFun h (σ k))
      (fun y hy ↦ ⟨y ∘ σ, ?_, funext fun k ↦ by simp [Function.comp_apply, σ]⟩)
    · obtain ⟨hxpf, hxlast, hxcard⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨mem_parkingFunctions.mpr
        ((isParkingFunction_comp_equiv x σ).mpr (mem_parkingFunctions.mp hxpf)),
        by simp [σ, hxlast], by rw [← hxcard]; exact Finset.card_equiv σ fun i ↦ by simp⟩
    · obtain ⟨hypf, hy0, hycard⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨mem_parkingFunctions.mpr
        ((isParkingFunction_comp_equiv y σ).mpr (mem_parkingFunctions.mp hypf)),
        by simp [σ, hy0], by rw [← hycard]; exact Finset.card_equiv σ fun i ↦ by simp⟩
  rw [hswap_card, hsub]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj_eq | hj_lt
  · have hj_last : j = Fin.last m := Fin.ext hj_eq
    have hfilt_eq :
        ((parkingFunctions (m + 1)).filter fun y ↦
            y 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ j).card = j.1 + 1) =
          (parkingFunctions (m + 1)).filter fun y ↦ y ⟨0, by omega⟩ = Fin.last m := by
      ext y; simp only [Finset.mem_filter, hj_last, Fin.val_last]
      refine and_congr_right fun _ ↦ and_iff_left ?_
      have hall : (Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ Fin.last m) = Finset.univ := by
        ext i; simp [Fin.le_last]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    rw [hfilt_eq, ← parkingFirstCount_def, parkingFirstCount_last, card_parkingFunctions, hj_eq,
      show m + 1 - m = 1 by omega, Nat.choose_self, one_mul, one_pow, mul_one]
  · let T := (parkingFunctions (m + 1)).filter fun y ↦
      y 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ j).card = j.1 + 1
    let projS : (Fin (m + 1) → Fin (m + 1)) → Finset (Fin m) :=
      fun y ↦ Finset.univ.filter fun r : Fin m ↦ y r.succ ≤ j
    have hmaps : ∀ y ∈ T, projS y ∈ (Finset.univ : Finset (Fin m)).powersetCard j.1 := by
      intro y hy; obtain ⟨_, hy0, hcard⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
      have hbi := (card_filter_le_succ y j).symm
      rw [hbi, Finset.card_erase_of_mem (by simp [hy0]), hcard]; omega
    have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j.1,
        (T.filter fun y ↦ projS y = S).card =
          (parkingFunctions j.1).card * (parkingFunctions (m - j.1)).card := by
      intro S hS
      have hfeq : T.filter (fun y ↦ projS y = S) = (parkingFunctions (m + 1)).filter fun y ↦
          y 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ j).card = j.1 + 1 ∧
            projS y = S := by ext y; simp [T, and_assoc]
      rw [hfeq]; exact card_tight_fiber_succ j hj_lt S (Finset.mem_powersetCard.mp hS).2
    have hsum := Finset.card_eq_sum_card_fiberwise (f := projS) (s := T)
      (t := (Finset.univ : Finset (Fin m)).powersetCard j.1) hmaps
    change T.card = _
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc,
      card_parkingFunctions, card_parkingFunctions,
      show m - j.1 + 1 = m + 1 - j.1 by omega, show m - j.1 - 1 = m + 1 - j.1 - 2 by omega]

/-- **Lemma 3.1 (Top)**: the number of parking functions of length `n ≥ 1` in which the first car
`⟨0, hn⟩` prefers and parks in spot `j : Fin n` equals
`∑ k ∈ Finset.Icc j.1 (n - 1), (n - 1).choose k * (k + 1) ^ (k - 1) * (n - k) ^ (n - k - 2)`. -/
theorem luckyCarSpotCount_zero_car {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    luckyCarSpotCount n ⟨0, hn⟩ j =
      ∑ k ∈ Finset.Icc j.1 (n - 1),
        (n - 1).choose k * (k + 1) ^ (k - 1) * (n - k) ^ (n - k - 2) := by
  have hfirst : luckyCarSpotCount n ⟨0, hn⟩ j = parkingFirstCount n j := by
    rw [luckyCarSpotCount_def, parkingFirstCount_def]
    congr 1; ext x; simp [isLuckyCar_of_val_eq_zero x (i := ⟨0, hn⟩) rfl]
  rw [hfirst]
  let term : ℕ → ℕ := fun k ↦ (n - 1).choose k * (k + 1) ^ (k - 1) * (n - k) ^ (n - k - 2)
  suffices ∀ d a : ℕ, (ha : a < n) → a + d = n - 1 →
      parkingFirstCount n ⟨a, ha⟩ = ∑ k ∈ Finset.Icc a (n - 1), term k from
    this (n - 1 - j.1) j.1 j.isLt (by omega)
  intro d; induction d with
  | zero =>
    intro a ha hd; have ha_eq : a = n - 1 := by omega
    subst ha_eq; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [show (⟨m + 1 - 1, ha⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hsub,
      parkingFirstCount_last, card_parkingFunctions, hsub, Finset.Icc_self,
      Finset.sum_singleton]; simp [term, Nat.choose_self]
  | succ d ih =>
    intro a ha hd; have hasucc : a + 1 < n := by omega
    rw [parkingFirstCount_sub_succ ⟨a, ha⟩ hasucc, ih (a + 1) hasucc (by omega),
      card_parkingFunctions, card_parkingFunctions,
      show Finset.Icc a (n - 1) = insert a (Finset.Icc (a + 1) (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    dsimp only [term]
    rw [show n - 1 - a + 1 = n - a by omega, show n - 1 - a - 1 = n - a - 2 by omega]; ring

/-- **Lemma 3.1 (Right)**: the number of parking functions of length `n ≥ 1` in which car `i`
prefers and parks in the last spot `⟨n - 1, by omega⟩` equals `n ^ (n - 2)`. -/
theorem luckyCarSpotCount_last_spot {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    luckyCarSpotCount n i ⟨n - 1, by omega⟩ = n ^ (n - 2) := by
  rw [luckyCarSpotCount_def]
  have hfilt : ((parkingFunctions n).filter fun x ↦
        x i = ⟨n - 1, by omega⟩ ∧ IsLuckyCar x i) =
      (parkingFunctions n).filter fun x ↦ x i = ⟨n - 1, by omega⟩ := by
    ext x; simp only [Finset.mem_filter, mem_parkingFunctions]
    refine ⟨fun ⟨hx, hxi, _⟩ ↦ ⟨hx, hxi⟩, fun ⟨hx, hxi⟩ ↦ ⟨hx, hxi, ?_⟩⟩
    rw [isLuckyCar_iff_parkedSpot_eq hx i]; apply Fin.ext
    have hle1 : (x i).1 ≤ (parkedSpot x i).1 := le_parkedSpot x i
    have hle2 : (parkedSpot x i).1 ≤ n - 1 := Nat.le_pred_of_lt (parkedSpot x i).isLt
    rw [hxi] at hle1; exact (le_antisymm hle2 hle1).trans (congrArg Fin.val hxi).symm
  rw [hfilt, card_filter_parkingFunctions_apply_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from
    Fin.ext (Nat.add_sub_cancel m 1), parkingFirstCount_last, card_parkingFunctions]; simp

private theorem isLuckyCar_zero_iff_forall_lt_ne {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin n)
    (i : Fin n) (hxi : x i = ⟨0, hn⟩) :
    IsLuckyCar x i ↔ ∀ r : Fin n, r.1 < i.1 → x r ≠ ⟨0, hn⟩ := by
  rw [isLuckyCar_iff_notMem_parkPrefixOccupied, hxi]; constructor
  · intro hnot r hr hxr
    let B : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦ q.1 < i.1 ∧ x q = ⟨0, hn⟩
    have hBne : B.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hxr⟩⟩
    let r₀ : Fin n := B.min' hBne
    have hr₀_mem := Finset.mem_filter.mp (Finset.min'_mem B hBne)
    have h0_not : ⟨0, hn⟩ ∉ parkPrefixOccupied x r₀.1 := by
      intro hmem; obtain ⟨q, hqr₀, hpo⟩ := (mem_parkPrefixOccupied_iff x r₀.1 ⟨0, hn⟩).mp hmem
      have hxq : x q = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero
        (((parkOutcome_eq_some_iff x q ⟨0, hn⟩).mp hpo).2.1))
      have hle : r₀.1 ≤ q.1 := Finset.min'_le B q
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr₀.trans hr₀_mem.2.1, hxq⟩)
      omega
    exact hnot ((mem_parkPrefixOccupied_iff x i.1 ⟨0, hn⟩).mpr ⟨r₀, hr₀_mem.2.1,
      (parkOutcome_eq_some_iff x r₀ ⟨0, hn⟩).mpr ⟨h0_not, le_of_eq hr₀_mem.2.2,
        fun _ _ hlt ↦ absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)⟩⟩)
  · intro hall hmem; obtain ⟨r, hr, hpo⟩ := (mem_parkPrefixOccupied_iff x i.1 ⟨0, hn⟩).mp hmem
    exact hall r hr (Fin.ext (Nat.eq_zero_of_le_zero
      (((parkOutcome_eq_some_iff x r ⟨0, hn⟩).mp hpo).2.1)))

private theorem card_zero_spot_fiber {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (S : Finset (Fin n)) (hSsub : S ⊆ Finset.univ.filter fun r : Fin n ↦ i.1 < r.1) :
    ((parkingFunctions n).filter fun x ↦
        x i = ⟨0, hn⟩ ∧ (∀ r : Fin n, r.1 < i.1 → x r ≠ ⟨0, hn⟩) ∧
          (Finset.univ.filter fun r : Fin n ↦ i.1 < r.1 ∧ x r = ⟨0, hn⟩) = S).card =
      (partialParkingFunctions (n - 1 - S.card) (n - 1)).card := by
  classical
  let Z : Finset (Fin n) := insert i S
  have hi_not_S : i ∉ S := fun hiS ↦ by have := (Finset.mem_filter.mp (hSsub hiS)).2; omega
  have hZcard : Z.card = S.card + 1 := Finset.card_insert_of_notMem hi_not_S
  have hZle : Z.card ≤ n := by simpa using Z.card_le_univ
  let C : Finset (Fin n) := Finset.univ \ Z
  let eC : Fin (n - Z.card) ≃o C := C.orderIsoOfFin (card_compl_fin Z rfl)
  rw [show n - 1 - S.card = n - Z.card by omega]
  refine Finset.card_bij
    (fun x _ (u : Fin (n - Z.card)) ↦ (⟨(x (eC u).1).1 - 1, by
      have hu := u.isLt; have hlt := (x (eC u).1).isLt; omega⟩ : Fin (n - 1)))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨hxpf, hxi, hlt_ne, hS_eq⟩ := Finset.mem_filter.mp hx
    have hne_zero_C : ∀ r ∈ C, 1 ≤ (x r).1 := fun r hr ↦
      Nat.one_le_iff_ne_zero.mpr fun hxr0 ↦ by
        have hxr : x r = ⟨0, hn⟩ := Fin.ext hxr0
        have hr_not_Z : r ∉ Z := (Finset.mem_sdiff.mp hr).2
        rcases lt_trichotomy r.1 i.1 with hlt | heq | hgt
        · exact hlt_ne r hlt hxr
        · exact hr_not_Z (Finset.mem_insert.mpr (Or.inl (Fin.ext heq)))
        · exact hr_not_Z (Finset.mem_insert_of_mem
            (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hxr⟩))
    rcases Nat.eq_zero_or_pos (n - Z.card) with h0 | hpos
    · exact mem_partialParkingFunctions.mpr (isPartialParkingFunction_iff.mpr
        fun u ↦ Fin.elim0 (h0 ▸ u))
    · have hshift := isPartialParkingFunction_of_shift_compl Z rfl
        (by have : 1 ≤ Z.card := hZcard ▸ Nat.succ_pos _; omega : 1 ≤ n - 1)
        (Nat.sub_le n 1) x (mem_parkingFunctions.mp hxpf)
        (fun r hr ↦ by have := hne_zero_C r hr; omega)
      convert mem_partialParkingFunctions.mpr hshift using 2; apply Fin.ext; dsimp [C, eC]; omega
  · obtain ⟨_, hxi₁, _, hS_eq₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hxi₂, _, hS_eq₂⟩ := Finset.mem_filter.mp hx₂
    have hxZ : ∀ k : (Fin n → Fin n), k i = ⟨0, hn⟩ →
        (Finset.univ.filter fun r : Fin n ↦ i.1 < r.1 ∧ k r = ⟨0, hn⟩) = S →
        ∀ r ∈ Z, k r = ⟨0, hn⟩ := fun k hki hSk r hrZ ↦ by
      rcases Finset.mem_insert.mp hrZ with rfl | hrS
      · exact hki
      · exact (Finset.mem_filter.mp (hSk.symm ▸ hrS)).2.2
    funext r
    by_cases hrZ : r ∈ Z
    · exact (hxZ x₁ hxi₁ hS_eq₁ r hrZ).trans (hxZ x₂ hxi₂ hS_eq₂ r hrZ).symm
    · have hrC : r ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrZ⟩
      have hne_of : ∀ k : (Fin n → Fin n),
          (∀ q : Fin n, q.1 < i.1 → k q ≠ ⟨0, hn⟩) →
          (Finset.univ.filter fun q : Fin n ↦ i.1 < q.1 ∧ k q = ⟨0, hn⟩) = S →
          (k r).1 ≠ 0 := fun k hk_lt hk_S h0 ↦ hrZ (by
        rcases lt_trichotomy r.1 i.1 with hlt | heq | hgt
        · exact absurd (Fin.ext h0) (hk_lt r hlt)
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
        · exact Finset.mem_insert_of_mem
            (hk_S ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Fin.ext h0⟩))
      have hne1 := hne_of x₁ (Finset.mem_filter.mp hx₁).2.2.1 hS_eq₁
      have hne2 := hne_of x₂ (Finset.mem_filter.mp hx₂).2.2.1 hS_eq₂
      have hv := congrArg Fin.val (congrFun h (eC.symm ⟨r, hrC⟩))
      have heq : (eC (eC.symm ⟨r, hrC⟩)).1 = r := congrArg Subtype.val (eC.apply_symm_apply _)
      dsimp only at hv; rw [heq] at hv; exact Fin.ext (by omega)
  · have hy_pf : IsPartialParkingFunction y := mem_partialParkingFunctions.mp hy
    have hn_sub : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    let x : Fin n → Fin n := fun r ↦
      if hrZ : r ∈ Z then ⟨0, hn⟩
      else ⟨(y (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrZ⟩⟩)).1 + 1,
        Nat.succ_lt_of_lt_pred ((y _).isLt.trans_le (le_refl _))⟩
    have hxZ : ∀ r ∈ Z, x r = ⟨0, hn⟩ := fun r hrZ ↦ by simp [x, hrZ]
    have hxC : ∀ r (hrC : r ∈ C), x r = ⟨(y (eC.symm ⟨r, hrC⟩)).1 + 1,
        Nat.succ_lt_of_lt_pred ((y _).isLt.trans_le (le_refl _))⟩ := fun r hrC ↦ by
      have hrnotZ : r ∉ Z := (Finset.mem_sdiff.mp hrC).2
      simp [x, hrnotZ]
    have hxpf : IsParkingFunction x :=
      isParkingFunction_of_compl_partial Z rfl (Nat.sub_le n 1) x
        (fun j hj ↦ by
          by_cases hj0 : j.1 = 0
          · simp [hj0]
          · have hsub : Z ⊆ Z.filter fun r ↦ x r < j := fun r hr ↦
              Finset.mem_filter.mpr ⟨hr, by rw [hxZ r hr]; exact Fin.lt_def.mpr (by dsimp; omega)⟩
            have hle := Finset.card_le_card hsub; omega)
        (fun k _ ↦ Finset.card_le_card fun r hr ↦
          Finset.mem_filter.mpr ⟨hr, by rw [hxZ r hr]; exact Nat.zero_le _⟩)
        y hy_pf (fun u ↦ by
          rw [hxC (eC u).1 (eC u).2]; dsimp only [eC]; rw [OrderIso.symm_apply_apply]; omega)
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_parkingFunctions.mpr hxpf,
      hxZ i (Finset.mem_insert_self i S), fun r hr hxr ↦ ?_, ?_⟩, funext fun u ↦ Fin.ext ?_⟩
    · by_cases hrZ : r ∈ Z
      · rcases Finset.mem_insert.mp hrZ with rfl | hrS
        · omega
        · have := (Finset.mem_filter.mp (hSsub hrS)).2; omega
      · have hrC : r ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrZ⟩
        rw [hxC r hrC] at hxr; have := congrArg Fin.val hxr; dsimp only at this; omega
    · ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨hgt, hxr⟩; by_contra hrnotS
        have hrnotZ : r ∉ Z := by
          rw [Finset.mem_insert, not_or]; exact ⟨fun h ↦ by subst h; omega, hrnotS⟩
        have hrC : r ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrnotZ⟩
        rw [hxC r hrC] at hxr; have := congrArg Fin.val hxr; dsimp only at this; omega
      · intro hrS
        exact ⟨(Finset.mem_filter.mp (hSsub hrS)).2, hxZ r (Finset.mem_insert_of_mem hrS)⟩
    · dsimp only; rw [hxC (eC u).1 (eC u).2]; dsimp only [eC]
      rw [OrderIso.symm_apply_apply]; omega

/-- **Lemma 3.1 (Left), rational form**: for `1 ≤ n` and `i : Fin n`, the number of parking
functions in which car `i` prefers and parks in spot `0` equals
`(n + 1) ^ (n - i.1 - 2) * n ^ (i.1 - 1) * (2 * n - i.1)`. -/
theorem luckyCarSpotCount_zero_spot_rat {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (luckyCarSpotCount n i ⟨0, hn⟩ : ℚ) =
      (n + 1 : ℚ) ^ ((n : ℤ) - i.1 - 2) * (n : ℚ) ^ ((i.1 : ℤ) - 1) * (2 * (n : ℚ) - i.1) := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ i.1 < r.1
  have hRcard : R.card = n - 1 - i.1 := by
    rw [← Finset.card_range (n - 1 - i.1)]
    refine Finset.card_bij (fun r _ ↦ r.1 - (i.1 + 1))
      (fun r hr ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := (Finset.mem_filter.mp hr₁).2; have := (Finset.mem_filter.mp hr₂).2
        exact Fin.ext (by omega))
      (fun a ha ↦ ⟨⟨i.1 + 1 + a, by have := Finset.mem_range.mp ha; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
  let T := (parkingFunctions n).filter fun x ↦ x i = ⟨0, hn⟩ ∧ IsLuckyCar x i
  have hTeq : T = (parkingFunctions n).filter fun x ↦
      x i = ⟨0, hn⟩ ∧ ∀ r : Fin n, r.1 < i.1 → x r ≠ ⟨0, hn⟩ := by
    ext x; simp only [T, Finset.mem_filter, mem_parkingFunctions]
    exact and_congr_right fun _ ↦ and_congr_right (isLuckyCar_zero_iff_forall_lt_ne hn x i)
  let projS : (Fin n → Fin n) → Finset (Fin n) :=
    fun x ↦ Finset.univ.filter fun r : Fin n ↦ i.1 < r.1 ∧ x r = ⟨0, hn⟩
  have hmaps : ∀ x ∈ T, projS x ∈ R.powerset := fun x _ ↦
    Finset.mem_powerset.mpr fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1⟩
  have hsum_pow : T.card =
      ∑ S ∈ R.powerset, (partialParkingFunctions (n - 1 - S.card) (n - 1)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := projS) (s := T) (t := R.powerset) hmaps]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [show T.filter (fun x ↦ projS x = S) = (parkingFunctions n).filter fun x ↦
          x i = ⟨0, hn⟩ ∧ (∀ r : Fin n, r.1 < i.1 → x r ≠ ⟨0, hn⟩) ∧ projS x = S by
        ext x; simp [hTeq, and_assoc],
      card_zero_spot_fiber hn i S (Finset.mem_powerset.mp hS)]
  have hsum_k : T.card = ∑ k ∈ Finset.range (n - i.1),
      (n - 1 - i.1).choose k * (partialParkingFunctions (n - 1 - k) (n - 1)).card := by
    rw [hsum_pow, Finset.sum_powerset, show R.card + 1 = n - i.1 by omega]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
      Finset.sum_const, Finset.card_powersetCard, hRcard, smul_eq_mul]
  rw [luckyCarSpotCount_def]; change (T.card : ℚ) = _; rw [hsum_k, Nat.cast_sum]
  let m : ℕ := n - 1 - i.1
  have hm_range : n - i.1 = m + 1 := by omega
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hrewrite :
      ∑ k ∈ Finset.range (n - i.1),
          (((n - 1 - i.1).choose k * (partialParkingFunctions (n - 1 - k) (n - 1)).card : ℕ) : ℚ) =
        (n : ℚ) ^ ((i.1 : ℤ) - 1) *
          ∑ k ∈ Finset.range (m + 1),
            ((k : ℚ) * (m.choose k : ℚ) * (1 : ℚ) ^ k * (n : ℚ) ^ (m - k) +
              (m.choose k : ℚ) * (1 : ℚ) ^ k * (n : ℚ) ^ (m - k)) := by
    rw [hm_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Nat.cast_mul, card_partialParkingFunctions_rat (by omega : n - 1 - k ≤ n - 1)]
    have hsub1 : ((n - 1 + 1 - (n - 1 - k) : ℕ) : ℚ) = (k : ℚ) + 1 := by
      rw [show n - 1 + 1 - (n - 1 - k) = k + 1 by omega]; push_cast; ring
    have hsub2 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by rw [Nat.cast_sub hn]; push_cast; ring
    have hexp : (((n - 1 - k : ℕ) : ℤ) - 1) = ((i.1 : ℤ) - 1) + ((m - k : ℕ) : ℤ) := by omega
    rw [hsub1, hsub2, hexp, zpow_add₀ hn_ne, zpow_natCast]
    change (m.choose k : ℚ) * (((k : ℚ) + 1) * ((n : ℚ) ^ ((i.1 : ℤ) - 1) * (n : ℚ) ^ (m - k))) = _
    ring
  rw [hrewrite, Finset.sum_add_distrib, binom_sum_rat]
  have h1n : (1 : ℚ) + (n : ℚ) = (n : ℚ) + 1 := add_comm 1 (n : ℚ)
  have hnp1_ne : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hi_last : i.1 = n - 1 := by omega
    have hsum0 : ∑ k ∈ Finset.range (m + 1),
        (k : ℚ) * (m.choose k : ℚ) * (1 : ℚ) ^ k * (n : ℚ) ^ (m - k) = 0 := by simp [hm0]
    have hval : 2 * (n : ℚ) - i.1 = (n : ℚ) + 1 := by rw [hi_last, Nat.cast_sub hn]; push_cast; ring
    rw [hsum0, hm0, pow_zero, show (n : ℤ) - i.1 - 2 = -1 by omega, hval, zpow_neg_one]
    field_simp [hnp1_ne]; ring
  · rw [binom_weighted_sum_rat hmpos, h1n, mul_one,
      show ((n : ℚ) + 1) ^ m = ((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hmpos],
      show (n : ℤ) - i.1 - 2 = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast,
      show (m : ℚ) = (n : ℚ) - 1 - i.1 by
        dsimp only [m]; rw [Nat.cast_sub (by omega : i.1 ≤ n - 1), Nat.cast_sub hn]
        push_cast; ring]
    ring

/-- **Lemma 3.1 (Left), natural-number form**: for `1 ≤ i.1` and `i.1 + 2 ≤ n`, the number of
parking functions in which car `i` prefers and parks in spot `0` equals
`(n + 1) ^ (n - i.1 - 2) * n ^ (i.1 - 1) * (2 * n - i.1)`. -/
theorem luckyCarSpotCount_zero_spot {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (hi1 : 1 ≤ i.1) (hi2 : i.1 + 2 ≤ n) :
    luckyCarSpotCount n i ⟨0, hn⟩ =
      (n + 1) ^ (n - i.1 - 2) * n ^ (i.1 - 1) * (2 * n - i.1) := by
  apply Nat.cast_injective (R := ℚ); rw [luckyCarSpotCount_zero_spot_rat hn i,
    show ((n : ℤ) - i.1 - 2) = ((n - i.1 - 2 : ℕ) : ℤ) by omega,
    show ((i.1 : ℤ) - 1) = ((i.1 - 1 : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (by omega : i.1 ≤ 2 * n)]; push_cast; ring

end BorderFormulas

/-! ### Row sums for lucky cars (Corollary 3.1) -/

section LuckyCarRowSums

/-- **Corollary 3.1, rational form**: for `1 ≤ n` and `i : Fin n`, the `i`-th row sum of
`luckyCarSpotCount` equals `(1 - i.1 / (n + 1)) * (n + 1) ^ ((n : ℤ) - 1)`. -/
theorem luckyCarCount_eq_rat {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (∑ j : Fin n, (luckyCarSpotCount n i j : ℚ)) =
      (1 - (i.1 : ℚ) / ((n : ℚ) + 1)) * ((n : ℚ) + 1) ^ ((n : ℤ) - 1) := by
  rw [← Nat.cast_sum, sum_luckyCarSpotCount_right,
    show luckyCarCount n i = (pollakSubsetPF n {i} ∅).card by
      rw [luckyCarCount_def, pollakSubsetPF_def]; congr 1; ext x; simp,
    card_pollakSubsetPF_rat (Finset.disjoint_empty_right {i})]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Finset.card_singleton,
    Finset.card_empty, Nat.cast_one, Nat.cast_zero, sub_zero]
  have hnp1 : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show ((n : ℤ) - 1 - 1) = -1 + ((n : ℤ) - 1) by ring, zpow_add₀ hnp1, zpow_neg_one]
  field_simp [hnp1]

/-- **Corollary 3.1, natural-number form**: for `2 ≤ n` and `i : Fin n`, the number of parking
functions in which car `i` is lucky equals `(n + 1 - i.1) * (n + 1) ^ (n - 2)`. -/
theorem luckyCarCount_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    luckyCarCount n i = (n + 1 - i.1) * (n + 1) ^ (n - 2) := by
  rw [show luckyCarCount n i = (pollakSubsetPF n {i} ∅).card by
      rw [luckyCarCount_def, pollakSubsetPF_def]; congr 1; ext x; simp,
    card_pollakSubsetPF_of_lt (Finset.disjoint_empty_right {i}) (by simp; omega)]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Finset.card_singleton,
    Finset.card_empty, Nat.sub_zero]; rfl

end LuckyCarRowSums

/-! ### Column sums for lucky spots `0`, `1`, and `n - 1` -/

section LuckySpotColumnSums

/-- **Observation 3.1**: for `1 ≤ n`, spot `0` is lucky in every parking function of length `n`,
so `luckySpotCount n ⟨0, hn⟩ = (n + 1) ^ (n - 1)`. -/
theorem luckySpotCount_zero {n : ℕ} (hn : 1 ≤ n) :
    luckySpotCount n ⟨0, hn⟩ = (n + 1) ^ (n - 1) := by
  rw [luckySpotCount_def,
    show ((parkingFunctions n).filter fun x ↦ IsLuckySpot x ⟨0, hn⟩) = parkingFunctions n by
      ext x; simp only [Finset.mem_filter, mem_parkingFunctions, and_iff_left_iff_imp]
      exact fun hx ↦ isLuckySpot_zero hx hn,
    card_parkingFunctions]

/-- **Observation 3.1 (column sum form)**: for `1 ≤ n`,
`∑ i : Fin n, luckyCarSpotCount n i ⟨0, hn⟩ = (n + 1) ^ (n - 1)`. -/
theorem sum_luckyCarSpotCount_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, luckyCarSpotCount n i ⟨0, hn⟩ = (n + 1) ^ (n - 1) := by
  rw [sum_luckyCarSpotCount_left, luckySpotCount_zero hn]

private theorem isLuckySpot_one_iff {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    IsLuckySpot x ⟨1, hn⟩ ↔
      (∃ i₁ : Fin n, (∀ r : Fin n, r < i₁ → 1 < (x r).1) ∧ (x i₁).1 = 1) ∨
      (∃ i₁ i₂ : Fin n, i₁ < i₂ ∧
        (∀ r : Fin n, r < i₁ → 1 < (x r).1) ∧
        (∀ r : Fin n, i₁ < r → r < i₂ → 1 < (x r).1) ∧
        (x i₁).1 = 0 ∧ (x i₂).1 = 1) := by
  let s0 : Fin n := ⟨0, by omega⟩
  let s1 : Fin n := ⟨1, hn⟩
  have hge2 : ∀ i : Fin n, 1 < (x i).1 → 1 < (parkedSpot x i).1 := fun i hxi ↦ by
    have hle : (x i).1 ≤ (parkedSpot x i).1 := le_parkedSpot x i; omega
  have hpark0 : ∀ r : Fin n, (x r).1 = 0 → (∀ q < r, 1 < (x q).1) → parkedSpot x r = s0 := by
    intro r hr0 hq; rw [parkedSpot_eq_iff hx r s0, (Fin.ext hr0 : x r = s0)]
    refine ⟨fun q hqr hp0 ↦ ?_, le_rfl,
      fun z _ hlt ↦ absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)⟩
    have := hge2 q (hq q hqr); rw [hp0] at this; dsimp [s0] at this; omega
  constructor
  · intro hlucky
    obtain ⟨i, hli, hxi⟩ := (isLuckySpot_iff_exists_isLuckyCar x s1).mp hlucky
    have hnot_occ : ∀ r : Fin n, r < i → (parkedSpot x r).1 ≠ 1 := fun r hr h1 ↦ by
      have hne := (isLuckyCar_iff_forall_lt_parkedSpot_ne hx i).mp hli r hr
      rw [hxi] at hne; exact hne (Fin.ext h1)
    let E := Finset.univ.filter fun r : Fin n ↦ r < i ∧ (x r).1 ≤ 1
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · refine Or.inl ⟨i, fun r hr ↦ ?_, congrArg Fin.val hxi⟩; by_contra hle
      have : r ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, not_lt.mp hle⟩
      rw [hE0] at this; exact Finset.notMem_empty r this
    · let i₁ : Fin n := E.min' hEne
      have hi₁_mem := Finset.mem_filter.mp (Finset.min'_mem E hEne)
      have hgt1 : ∀ r : Fin n, r < i₁ → 1 < (x r).1 := fun r hr ↦ by
        by_contra hle
        exact not_lt_of_ge (Finset.min'_le E r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans hi₁_mem.2.1, not_lt.mp hle⟩)) hr
      have hxi₁0 : (x i₁).1 = 0 := by
        have hle : (x i₁).1 ≤ 1 := hi₁_mem.2.2
        have hne : (x i₁).1 ≠ 1 := fun h1 ↦ by
          have hp1 : parkedSpot x i₁ = s1 := by
            rw [parkedSpot_eq_iff hx i₁ s1, (Fin.ext h1 : x i₁ = s1)]
            refine ⟨fun r hr h1' ↦ by
                have := hge2 r (hgt1 r hr); rw [h1'] at this; dsimp [s1] at this; omega,
              le_rfl, fun z hle' hlt' ↦ absurd (hlt'.trans_le hle') (lt_irrefl _)⟩
          exact hnot_occ i₁ hi₁_mem.2.1 (congrArg Fin.val hp1)
        omega
      have hp_i₁ : parkedSpot x i₁ = s0 := hpark0 i₁ hxi₁0 hgt1
      let E₂ := Finset.univ.filter fun r : Fin n ↦ i₁ < r ∧ (x r).1 ≤ 1
      have hi_mem2 : i ∈ E₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_mem.2.1, by rw [hxi]⟩
      let i₂ : Fin n := E₂.min' ⟨i, hi_mem2⟩
      have hi₂_mem := Finset.mem_filter.mp (Finset.min'_mem E₂ ⟨i, hi_mem2⟩)
      have hi₂_le : i₂ ≤ i := Finset.min'_le E₂ i hi_mem2
      have hgt2 : ∀ r : Fin n, i₁ < r → r < i₂ → 1 < (x r).1 := fun r hr1 hr2 ↦ by
        by_contra hle
        exact not_lt_of_ge (Finset.min'_le E₂ r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, not_lt.mp hle⟩)) hr2
      have hxi₂1 : (x i₂).1 = 1 := by
        have hle : (x i₂).1 ≤ 1 := hi₂_mem.2.2
        have hne0 : (x i₂).1 ≠ 0 := fun h0 ↦ by
          have hp1 : parkedSpot x i₂ = s1 := by
            rw [parkedSpot_eq_iff hx i₂ s1, (Fin.ext h0 : x i₂ = s0)]
            refine ⟨fun q hq ↦ ?_, Fin.le_def.mpr (by dsimp [s0, s1]; omega), fun z _ hlt' ↦ ?_⟩
            · rcases lt_trichotomy q i₁ with hq1 | rfl | hq2
              · intro hp_s1; have := hge2 q (hgt1 q hq1)
                rw [hp_s1] at this; dsimp [s1] at this; omega
              · rw [hp_i₁]; intro h; have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
              · intro hp_s1; exact hnot_occ q (hq.trans_le hi₂_le) (congrArg Fin.val hp_s1)
            · have hz0 : z = s0 := Fin.ext (by have : z.1 < 1 := hlt'; omega)
              subst hz0; exact ⟨i₁, hi₂_mem.2.1, hp_i₁⟩
          rcases lt_or_eq_of_le hi₂_le with hlt | heq
          · exact hnot_occ i₂ hlt (congrArg Fin.val hp1)
          · rw [heq, hxi] at h0; dsimp [s1] at h0; omega
        omega
      exact Or.inr ⟨i₁, i₂, hi₂_mem.2.1, hgt1, hgt2, hxi₁0, hxi₂1⟩
  · rintro (⟨i₁, hgt1, h1⟩ | ⟨i₁, i₂, hi12, hgt1, hgt2, h0, h1⟩)
    · refine (isLuckySpot_iff_exists_isLuckyCar x s1).mpr ⟨i₁, ?_, Fin.ext h1⟩
      rw [isLuckyCar_iff_forall_lt_parkedSpot_ne hx i₁]; intro r hr hpark
      have := hge2 r (hgt1 r hr); rw [hpark, h1] at this; omega
    · have hp1 : parkedSpot x i₁ = s0 := hpark0 i₁ h0 hgt1
      refine (isLuckySpot_iff_exists_isLuckyCar x s1).mpr ⟨i₂, ?_, Fin.ext h1⟩
      rw [isLuckyCar_iff_forall_lt_parkedSpot_ne hx i₂]; intro r hr hpark
      rcases lt_trichotomy r i₁ with hr1 | rfl | hr2
      · have := hge2 r (hgt1 r hr1); rw [hpark, h1] at this; omega
      · rw [hp1] at hpark; have := congrArg Fin.val hpark; dsimp [s0] at this; omega
      · have := hge2 r (hgt2 r hr2 hr); rw [hpark, h1] at this; omega

private theorem card_bool_true_eq_choose (m r : ℕ) :
    (Finset.univ.filter fun w : Fin m → Bool ↦
      (Finset.univ.filter fun i : Fin m ↦ w i = true).card = r).card = m.choose r := by
  classical
  conv_rhs =>
    rw [← Fintype.card_fin m, ← Finset.card_univ,
      ← Finset.card_powersetCard r (Finset.univ : Finset (Fin m))]
  refine Finset.card_bij (fun w _ ↦ Finset.univ.filter fun i : Fin m ↦ w i = true)
    (fun w hw ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩)
    (fun w₁ _ w₂ _ h ↦ funext fun i ↦ by
      have hi : (i ∈ Finset.univ.filter fun i : Fin m ↦ w₁ i = true) ↔
          (i ∈ Finset.univ.filter fun i : Fin m ↦ w₂ i = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all)
    (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hfeq : (Finset.univ.filter fun i : Fin m ↦ decide (i ∈ S) = true) = S := by ext i; simp
      rw [hfeq]; exact (Finset.mem_powersetCard.mp hS).2⟩, by ext i; simp⟩)

private theorem card_valid_bool_words (ℓ k : ℕ) (hℓ : 2 ≤ ℓ) (hk1 : 1 ≤ k) (_hk2 : k ≤ ℓ - 1) :
    (Finset.univ.filter fun w : Fin ℓ → Bool ↦
      (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card = k ∧
        ¬ (w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true)).card =
      ℓ.choose k - (if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0) := by
  classical
  let A := Finset.univ.filter fun w : Fin ℓ → Bool ↦
    (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card = k
  let B := A.filter fun w : Fin ℓ → Bool ↦ w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true
  have hBcard : B.card = if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0 := by
    split_ifs with hk
    · let S₀ : Finset (Fin ℓ) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hS₀ : S₀.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
      let eC := (Finset.univ \ S₀).orderIsoOfFin (card_compl_fin S₀ hS₀)
      have hcard_split : ∀ w : Fin ℓ → Bool,
          w ⟨0, by omega⟩ = true → w ⟨1, by omega⟩ = true →
          (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card =
            2 + (Finset.univ.filter fun b : Fin (ℓ - 2) ↦ w (eC b).1 = true).card := by
        intro w hw0 hw1
        have hpart : (Finset.univ.filter fun r : Fin ℓ ↦ w r = true) =
            S₀ ∪ (Finset.univ.filter fun b : Fin (ℓ - 2) ↦ w (eC b).1 = true).image
              (fun b ↦ (eC b).1) := by
          ext r; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]; constructor
          · intro hwr; by_cases hr0 : r = ⟨0, by omega⟩
            · exact Or.inl (Or.inl hr0)
            · by_cases hr1 : r = ⟨1, by omega⟩
              · exact Or.inl (Or.inr hr1)
              · have hrC : r ∈ Finset.univ \ S₀ :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S₀, hr0, hr1]⟩
                refine Or.inr ⟨eC.symm ⟨r, hrC⟩, ?_, by simp⟩; simpa using hwr
          · rintro ((rfl | rfl) | ⟨b, hb, rfl⟩) <;> assumption
        have hdisj : Disjoint S₀ ((Finset.univ.filter fun b : Fin (ℓ - 2) ↦
            w (eC b).1 = true).image (fun b ↦ (eC b).1)) :=
          Finset.disjoint_left.mpr fun r hrS hrI ↦ by
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hrI
            exact (Finset.mem_sdiff.mp (eC b).2).2 hrS
        rw [hpart, Finset.card_union_of_disjoint hdisj, hS₀,
          Finset.card_image_of_injective _ fun _ _ h ↦ eC.injective (Subtype.ext h)]
      let c2 : Fin 2 → Bool := fun _ ↦ true
      have hprod : ({c2} : Finset (Fin 2 → Bool)).card *
          (Finset.univ.filter fun w : Fin (ℓ - 2) → Bool ↦
            (Finset.univ.filter fun i : Fin (ℓ - 2) ↦ w i = true).card = k - 2).card =
          (ℓ - 2).choose (k - 2) := by simp [card_bool_true_eq_choose]
      rw [← hprod, ← Finset.card_product ({c2} : Finset (Fin 2 → Bool)) _]
      refine Finset.card_equiv (finFunSplitEquiv S₀ hS₀ Bool) fun w ↦ ?_
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, finFunSplitEquiv, Equiv.coe_fn_mk, c2]; constructor
      · rintro ⟨hwk, hw0, hw1⟩
        have hsp := hcard_split w hw0 hw1
        refine ⟨funext fun a ↦ ?_, by dsimp only [eC] at hsp; omega⟩
        have ha := (S₀.orderIsoOfFin hS₀ a).2
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h0 | h1
        · rw [h0]; exact hw0
        · rw [h1]; exact hw1
      · rintro ⟨hwS, hwC⟩
        have hw0 : w ⟨0, by omega⟩ = true := by
          simpa using congrFun hwS ((S₀.orderIsoOfFin hS₀).symm ⟨⟨0, by omega⟩, by simp [S₀]⟩)
        have hw1 : w ⟨1, by omega⟩ = true := by
          simpa using congrFun hwS ((S₀.orderIsoOfFin hS₀).symm ⟨⟨1, by omega⟩, by simp [S₀]⟩)
        have hsp := hcard_split w hw0 hw1
        exact ⟨by dsimp only [eC] at hsp; omega, hw0, hw1⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw ⟨hw0, hw1⟩
      have hwk := (Finset.mem_filter.mp hw).2
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin ℓ)) ⊆
          Finset.univ.filter fun r : Fin ℓ ↦ w r = true := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> simp [hw0, hw1]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (by simp [Fin.ext_iff]), hwk] at hle; omega
  have hfeq : (Finset.univ.filter fun w : Fin ℓ → Bool ↦
      (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card = k ∧
        ¬ (w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true)) = A \ B := by
    ext w; simp [A, B]; tauto
  rw [hfeq, Finset.card_sdiff_of_subset (Finset.filter_subset _ A),
    card_bool_true_eq_choose ℓ k, hBcard]

private theorem inner_sum_spot_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∑ k ∈ Finset.Icc 1 (ℓ - 1),
      ((ℓ.choose k - if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0 : ℕ) : ℚ)) =
      (3 * (2 : ℚ) ^ ℓ - 4) / 4 := by
  have hle : ∀ k ∈ Finset.Icc 1 (ℓ - 1),
      (if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0) ≤ ℓ.choose k := fun k hk ↦ by
    split_ifs with h2
    · calc (ℓ - 2).choose (k - 2) = (ℓ - 2).choose (ℓ - k) := by
            have hsym : k - 2 ≤ ℓ - 2 := by have := (Finset.mem_Icc.mp hk).2; omega
            rw [← Nat.choose_symm hsym]; congr 1; omega
        _ ≤ ℓ.choose (ℓ - k) := Nat.choose_le_choose _ (by omega)
        _ = ℓ.choose k := Nat.choose_symm (by have := (Finset.mem_Icc.mp hk).2; omega)
    · exact Nat.zero_le _
  have hnat : ∑ k ∈ Finset.Icc 1 (ℓ - 1),
      (ℓ.choose k - if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0) = 3 * 2 ^ (ℓ - 2) - 1 := by
    rw [Finset.sum_tsub_distrib _ hle]
    have hsum1 : ∑ k ∈ Finset.Icc 1 (ℓ - 1), ℓ.choose k = 2 ^ ℓ - 2 := by
      have hall := Nat.sum_range_choose ℓ
      rw [show Finset.range (ℓ + 1) = insert 0 (insert ℓ (Finset.Icc 1 (ℓ - 1))) by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp [Finset.mem_Icc]; omega),
        Nat.choose_zero_right, Nat.choose_self] at hall; omega
    have hsum2 : ∑ k ∈ Finset.Icc 1 (ℓ - 1),
        (if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0) = 2 ^ (ℓ - 2) - 1 := by
      have hall := Nat.sum_range_choose (ℓ - 2)
      have hbij : ∑ k ∈ Finset.Icc 1 (ℓ - 1),
          (if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0) =
          ∑ r ∈ Finset.range (ℓ - 2), (ℓ - 2).choose r := by
        rw [show Finset.Icc 1 (ℓ - 1) = insert 1 (Finset.Icc 2 (ℓ - 1)) by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp [Finset.mem_Icc])]
        simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, zero_add]
        refine Finset.sum_bij (fun k _ ↦ k - 2)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
          (fun r hr ↦ ⟨r + 2, Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
          (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; simp [this])
      rw [hbij]; rw [Finset.sum_range_succ, Nat.choose_self] at hall; omega
    rw [hsum1, hsum2, show 2 ^ ℓ = 4 * 2 ^ (ℓ - 2) by
      conv_lhs => rw [show ℓ = (ℓ - 2) + 2 by omega]; rw [pow_add]
      exact mul_comm _ _]
    have hpos : 1 ≤ 2 ^ (ℓ - 2) := Nat.one_le_two_pow; omega
  rw [← Nat.cast_sum, hnat, Nat.cast_sub (by have := Nat.one_le_two_pow (n := ℓ - 2); omega)]
  push_cast
  rw [show (2 : ℚ) ^ ℓ = 4 * (2 : ℚ) ^ (ℓ - 2) by
    conv_lhs => rw [show ℓ = (ℓ - 2) + 2 by omega]; rw [pow_add]
    exact mul_comm _ _]; ring

private theorem card_spot_one_fiber {n : ℕ} (hn : 2 ≤ n) (L : Finset (Fin n)) (hL : 2 ≤ L.card) :
    ((parkingFunctions n).filter fun x ↦
        IsLuckySpot x ⟨1, hn⟩ ∧ (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨1, hn⟩) = L).card =
      (∑ k ∈ Finset.Icc 1 (L.card - 1),
          (L.card.choose k - if 2 ≤ k then (L.card - 2).choose (k - 2) else 0)) *
        (partialParkingFunctions (n - L.card) (n - 2)).card := by
  classical
  let s0 : Fin n := ⟨0, by omega⟩
  let s1 : Fin n := ⟨1, hn⟩
  let ℓ : ℕ := L.card
  have hℓ2 : 2 ≤ ℓ := hL
  have hℓn : ℓ ≤ n := by simpa [ℓ] using L.card_le_univ
  let C : Finset (Fin n) := Finset.univ \ L
  let eL : Fin ℓ ≃o L := L.orderIsoOfFin rfl
  let eC : Fin (n - ℓ) ≃o C := C.orderIsoOfFin (card_compl_fin L rfl)
  let W : Finset (Fin ℓ → Bool) := Finset.univ.filter fun w : Fin ℓ → Bool ↦
    (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card ∈ Finset.Icc 1 (ℓ - 1) ∧
      ¬ (w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true)
  have hWcard : W.card = ∑ k ∈ Finset.Icc 1 (ℓ - 1),
      (ℓ.choose k - if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0) := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (ℓ - 1))
        (fun k ↦ Finset.univ.filter fun w : Fin ℓ → Bool ↦
          (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card = k ∧
            ¬ (w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true)) := fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        hne ((Finset.mem_filter.mp hw₁).2.1.symm.trans (Finset.mem_filter.mp hw₂).2.1)
    have hW_eq : W = (Finset.Icc 1 (ℓ - 1)).biUnion
        (fun k ↦ Finset.univ.filter fun w : Fin ℓ → Bool ↦
          (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card = k ∧
            ¬ (w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true)) := by
      ext w; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨hk, hnot⟩ ↦ ⟨_, hk, rfl, hnot⟩, fun ⟨_, hk, hceq, hnot⟩ ↦ ⟨hceq ▸ hk, hnot⟩⟩
    rw [hW_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun k hk ↦
      card_valid_bool_words ℓ k hL (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  let W' : Finset (Fin ℓ → Fin n) := W.image fun w r ↦ if w r then s0 else s1
  let Y' : Finset (Fin (n - ℓ) → Fin n) := (partialParkingFunctions (n - ℓ) (n - 2)).image
    fun (y : Fin (n - ℓ) → Fin (n - 2)) u ↦ ⟨(y u).1 + 2, by have := (y u).isLt; omega⟩
  have hW'card : W'.card = W.card :=
    Finset.card_image_of_injective _ fun w₁ w₂ h ↦ funext fun r ↦ by
      have hr := congrArg Fin.val (congrFun h r)
      cases h1 : w₁ r <;> cases h2 : w₂ r <;> simp_all [s0, s1]
  have hY'card : Y'.card = (partialParkingFunctions (n - ℓ) (n - 2)).card :=
    Finset.card_image_of_injective _ fun y₁ y₂ h ↦ funext fun u ↦
      Fin.ext (by have := congrArg Fin.val (congrFun h u); dsimp only at this; omega)
  rw [← hWcard, ← hW'card, ← hY'card, ← Finset.card_product W' Y']
  refine Finset.card_equiv (finFunSplitEquiv L rfl (Fin n)) fun x ↦ ?_
  simp only [Finset.mem_filter, mem_parkingFunctions, Finset.mem_product,
    finFunSplitEquiv, Equiv.coe_fn_mk]
  change (IsParkingFunction x ∧ IsLuckySpot x s1 ∧
      (Finset.univ.filter fun i : Fin n ↦ x i ≤ s1) = L) ↔
    (fun r ↦ x (eL r).1) ∈ W' ∧ (fun u ↦ x (eC u).1) ∈ Y'
  constructor
  · rintro ⟨hxpf, hlucky, hLeq⟩
    let w : Fin ℓ → Bool := fun r ↦ decide ((x (eL r).1).1 = 0)
    have h0_mem : ∃ r : Fin ℓ, w r = true := by
      obtain ⟨j, hj⟩ := (parkedSpot_bijective hxpf).2 s0
      have hxj : (x j).1 = 0 :=
        Nat.eq_zero_of_le_zero (by have := le_parkedSpot x j; rw [hj] at this; exact this)
      have hjL : j ∈ L := hLeq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change (x j).1 ≤ 1; omega⟩
      exact ⟨eL.symm ⟨j, hjL⟩, by simp only [w, OrderIso.apply_symm_apply, hxj, decide_true]⟩
    have h1_mem : ∃ r : Fin ℓ, w r = false := by
      obtain ⟨j, _, hxj⟩ := (isLuckySpot_iff_exists_isLuckyCar x s1).mp hlucky
      have hjL : j ∈ L := hLeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hxj⟩
      exact ⟨eL.symm ⟨j, hjL⟩, by simp only [w, OrderIso.apply_symm_apply, hxj, s1]; decide⟩
    have hcard_pos : 1 ≤ (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card := by
      obtain ⟨r0, hr0⟩ := h0_mem
      exact Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
    have hcard_lt : (Finset.univ.filter fun r : Fin ℓ ↦ w r = true).card ≤ ℓ - 1 := by
      obtain ⟨r1, hr1⟩ := h1_mem
      have hle := Finset.card_le_card (s := Finset.univ.filter fun r : Fin ℓ ↦ w r = true)
        (t := Finset.univ.erase r1) fun r hr ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ by subst h; simp [hr1] at hr, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ r1), Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hnot01 : ¬ (w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true) := by
      rintro ⟨hw0, hw1⟩; simp only [w, decide_eq_true_eq] at hw0 hw1
      have first_is_zero : ∀ i₁ : Fin n,
          (∀ r < i₁, 1 < (x r).1) → (x i₁).1 ≤ 1 → i₁ = (eL ⟨0, by omega⟩).1 :=
        fun i₁ hgt1 hle1 ↦ by
        have hi₁L : i₁ ∈ L := hLeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1⟩
        let r₁ : Fin ℓ := eL.symm ⟨i₁, hi₁L⟩
        have hr₁_eq : (eL r₁).1 = i₁ := by simp [r₁]
        have hr₁_zero : r₁.1 = 0 := by
          by_contra hr₁_ne
          have hlt0 : (eL ⟨0, by omega⟩).1 < i₁ := lt_of_lt_of_eq
            (eL.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp only; omega))) hr₁_eq
          have := hgt1 _ hlt0; omega
        rw [(Fin.ext hr₁_zero.symm : (⟨0, by omega⟩ : Fin ℓ) = r₁), hr₁_eq]
      rcases (isLuckySpot_one_iff hn hxpf).mp hlucky with
        ⟨i₁, hgt1, h1⟩ | ⟨i₁, i₂, hi12, hgt1, hgt2, _, h2⟩
      · rw [← first_is_zero i₁ hgt1 (by omega)] at hw0; omega
      · have heq1 := first_is_zero i₁ hgt1 (by omega)
        have hi₂L : i₂ ∈ L := hLeq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by change (x i₂).1 ≤ 1; omega⟩
        let r₂ : Fin ℓ := eL.symm ⟨i₂, hi₂L⟩
        have hr₂_eq : (eL r₂).1 = i₂ := by simp [r₂]
        have hr₂_gt : 0 < r₂.1 :=
          Fin.lt_def.mp (eL.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr
            (lt_of_eq_of_lt heq1.symm (lt_of_lt_of_eq hi12 hr₂_eq.symm))))
        have hr₂_one : r₂.1 = 1 := by
          by_contra hr₂_ne
          have hlt1 : (eL ⟨1, by omega⟩).1 < i₂ := lt_of_lt_of_eq
            (eL.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp only; omega))) hr₂_eq
          have hgt0 : i₁ < (eL ⟨1, by omega⟩).1 := lt_of_eq_of_lt heq1
            (eL.lt_iff_lt.mpr (Fin.lt_def.mpr Nat.zero_lt_one))
          have := hgt2 _ hgt0 hlt1; omega
        have : (x (eL ⟨1, by omega⟩).1).1 = 1 := by
          rw [(Fin.ext hr₂_one.symm : (⟨1, by omega⟩ : Fin ℓ) = r₂), hr₂_eq]; exact h2
        omega
    have hw_mem : w ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hcard_pos, hcard_lt⟩, hnot01⟩
    have hw_eq : (fun r ↦ if w r then s0 else s1) = fun r ↦ x (eL r).1 := funext fun r ↦ by
      have hle1 : (x (eL r).1).1 ≤ 1 := by
        have hrF : (eL r).1 ∈ Finset.univ.filter fun i : Fin n ↦ x i ≤ s1 := hLeq.symm ▸ (eL r).2
        exact (Finset.mem_filter.mp hrF).2
      dsimp only [w]; split_ifs with h0
      · exact Fin.ext (by simp at h0; dsimp [s0]; omega)
      · exact Fin.ext (by simp at h0; dsimp [s1]; omega)
    have hgt_C : ∀ r ∈ C, 2 ≤ (x r).1 := fun r hr ↦ by
      have : r ∉ Finset.univ.filter fun i : Fin n ↦ x i ≤ s1 :=
        hLeq ▸ (Finset.mem_sdiff.mp hr).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      have : 1 < (x r).1 := this; omega
    let y : Fin (n - ℓ) → Fin (n - 2) := fun u ↦
      ⟨(x (eC u).1).1 - 2, by have hge := hgt_C _ (eC u).2; have hlt := (x (eC u).1).isLt; omega⟩
    refine ⟨Finset.mem_image.mpr ⟨w, hw_mem, hw_eq⟩, Finset.mem_image.mpr ⟨y, ?_,
      funext fun u ↦ Fin.ext
        (by have hge := hgt_C _ (eC u).2; change (x (eC u).1).1 - 2 + 2 = (x (eC u).1).1; omega)⟩⟩
    rcases Nat.eq_zero_or_pos (n - ℓ) with h0 | hpos
    · exact mem_partialParkingFunctions.mpr (isPartialParkingFunction_iff.mpr
        fun u ↦ Fin.elim0 (h0 ▸ u))
    · have hshift := isPartialParkingFunction_of_shift_compl L rfl
        (by dsimp only [ℓ] at *; omega : 1 ≤ n - 2) (Nat.sub_le n 2) x hxpf
        (fun r hr ↦ by have := hgt_C r hr; omega)
      convert mem_partialParkingFunctions.mpr hshift using 2; apply Fin.ext; dsimp [y, C, eC]; omega
  · rintro ⟨hwW', hyY'⟩
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hwW'
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.mem_image.mp hyY'
    have hy_pf : IsPartialParkingFunction y := mem_partialParkingFunctions.mp hy_mem
    obtain ⟨_, hk_mem, hnot01⟩ := Finset.mem_filter.mp hw
    have hxL : ∀ i (hiL : i ∈ L), x i = if w (eL.symm ⟨i, hiL⟩) then s0 else s1 :=
      fun i hiL ↦ by simpa using (congrFun hw_eq (eL.symm ⟨i, hiL⟩)).symm
    have hxC : ∀ i (hiC : i ∈ C), x i = ⟨(y (eC.symm ⟨i, hiC⟩)).1 + 2, by
        have := (y (eC.symm ⟨i, hiC⟩)).isLt; omega⟩ := fun i hiC ↦ by
      simpa using (congrFun hy_eq (eC.symm ⟨i, hiC⟩)).symm
    have hLeq : (Finset.univ.filter fun i : Fin n ↦ x i ≤ s1) = L := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hiL : i ∈ L
      · rw [hxL i hiL]; split_ifs <;> simp [s0, s1, hiL]
      · rw [hxC i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiL⟩)]
        exact ⟨fun h ↦ by change _ + 2 ≤ 1 at h; omega, fun h ↦ absurd h hiL⟩
    have hxpf : IsParkingFunction x :=
      isParkingFunction_of_compl_partial L rfl (Nat.sub_le n 2) x
        (fun j hj ↦ by
          have hj2 : j.1 ≤ 2 := by omega
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · simp [hj0]
          · rcases eq_or_lt_of_le hj2 with hj_eq2 | hj_eq1
            · have hsub : L ⊆ L.filter fun i ↦ x i < j := fun i hiL ↦ Finset.mem_filter.mpr ⟨hiL, by
                have hle1 : (x i).1 ≤ 1 := by
                  have hiF : i ∈ Finset.univ.filter fun q : Fin n ↦ x q ≤ s1 := hLeq.symm ▸ hiL
                  exact (Finset.mem_filter.mp hiF).2
                exact Fin.lt_def.mpr (by omega)⟩
              have hle := Finset.card_le_card hsub; have hLℓ : L.card = ℓ := rfl
              rw [hLℓ] at hle; omega
            · obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (Finset.mem_Icc.mp hk_mem).1
              have hr0t : w r0 = true := (Finset.mem_filter.mp hr0).2
              have hx0 : x (eL r0).1 = s0 := by
                rw [hxL (eL r0).1 (eL r0).2, OrderIso.symm_apply_apply]; simp [hr0t]
              have hmem0 : (eL r0).1 ∈ L.filter fun i ↦ x i < j := Finset.mem_filter.mpr
                ⟨(eL r0).2, by rw [hx0]; exact Fin.lt_def.mpr (by dsimp [s0]; omega)⟩
              have hpos := Finset.card_pos.mpr ⟨_, hmem0⟩; omega)
        (fun k _ ↦ Finset.card_le_card fun i hiL ↦ Finset.mem_filter.mpr ⟨hiL, by
          have hle1 : (x i).1 ≤ 1 := by
            have hiF : i ∈ Finset.univ.filter fun q : Fin n ↦ x q ≤ s1 := hLeq.symm ▸ hiL
            exact (Finset.mem_filter.mp hiF).2
          have hkn : n - (n - 2) ≤ k.1 := ‹_›; change (x i).1 ≤ k.1; omega⟩)
        y hy_pf (fun u ↦ by
          have h := congrArg Fin.val (congrFun hy_eq u)
          simpa [eC, Nat.sub_sub_self hn] using h.symm)
    refine ⟨hxpf, ?_, hLeq⟩
    rw [isLuckySpot_one_iff hn hxpf]
    have hlt_01 : (⟨0, by omega⟩ : Fin ℓ) < ⟨1, by omega⟩ := Fin.lt_def.mpr Nat.zero_lt_one
    have hgt_before0 : ∀ r : Fin n, r < (eL ⟨0, by omega⟩).1 → 1 < (x r).1 := fun r hr ↦ by
      by_contra hle
      have hrL : r ∈ L := hLeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
      have hlt : eL.symm ⟨r, hrL⟩ < ⟨0, by omega⟩ := by
        have := eL.symm.lt_iff_lt.mpr (show (⟨r, hrL⟩ : L) < eL ⟨0, by omega⟩ from hr)
        rwa [OrderIso.symm_apply_apply] at this
      have h0 : (eL.symm ⟨r, hrL⟩).1 < 0 := Fin.lt_def.mp hlt; omega
    have hgt_between : ∀ r : Fin n,
        (eL ⟨0, by omega⟩).1 < r → r < (eL ⟨1, by omega⟩).1 → 1 < (x r).1 := fun r hr1 hr2 ↦ by
      by_contra hle
      have hrL : r ∈ L := hLeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
      have h1 : 0 < (eL.symm ⟨r, hrL⟩).1 := by
        have := eL.symm.lt_iff_lt.mpr (show eL ⟨0, by omega⟩ < (⟨r, hrL⟩ : L) from hr1)
        rw [OrderIso.symm_apply_apply] at this; exact Fin.lt_def.mp this
      have h2 : (eL.symm ⟨r, hrL⟩).1 < 1 := by
        have := eL.symm.lt_iff_lt.mpr (show (⟨r, hrL⟩ : L) < eL ⟨1, by omega⟩ from hr2)
        rw [OrderIso.symm_apply_apply] at this; exact Fin.lt_def.mp this
      omega
    by_cases hw0 : w ⟨0, by omega⟩ = true
    · have hw1 : w ⟨1, by omega⟩ = false := by
        cases h1 : w ⟨1, by omega⟩ <;> [rfl; exact absurd ⟨hw0, h1⟩ hnot01]
      refine Or.inr ⟨(eL ⟨0, by omega⟩).1, (eL ⟨1, by omega⟩).1,
        eL.lt_iff_lt.mpr hlt_01, hgt_before0, hgt_between, ?_, ?_⟩
      · rw [hxL _ (eL ⟨0, by omega⟩).2, OrderIso.symm_apply_apply, hw0]; rfl
      · rw [hxL _ (eL ⟨1, by omega⟩).2, OrderIso.symm_apply_apply, hw1]; rfl
    · have hw0_f : w ⟨0, by omega⟩ = false := by cases h0 : w ⟨0, by omega⟩ <;> simp_all
      refine Or.inl ⟨(eL ⟨0, by omega⟩).1, hgt_before0, ?_⟩
      rw [hxL _ (eL ⟨0, by omega⟩).2, OrderIso.symm_apply_apply, hw0_f]; rfl

/-- **Theorem 3.1, rational form**: for `2 ≤ n`, the number of parking functions of length `n`
for which spot `1` (the second spot) is lucky equals
`(3 / 4) * (n + 1) ^ (n - 1) - (1 / 4) * (n - 1) ^ (n - 1)`. -/
theorem luckySpotCount_one_rat {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, (luckyCarSpotCount n i ⟨1, hn⟩ : ℚ)) =
      (3 / 4 : ℚ) * ((n : ℚ) + 1) ^ (n - 1) - (1 / 4 : ℚ) * ((n : ℚ) - 1) ^ (n - 1) := by
  classical
  rw [← Nat.cast_sum, sum_luckyCarSpotCount_left]
  let T := (parkingFunctions n).filter fun x ↦ IsLuckySpot x ⟨1, hn⟩
  let projL : (Fin n → Fin n) → Finset (Fin n) :=
    fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨1, hn⟩
  have hsum_pow : T.card = ∑ L ∈ (Finset.univ : Finset (Fin n)).powerset,
      (T.filter fun x ↦ projL x = L).card :=
    Finset.card_eq_sum_card_fiberwise (f := projL) (s := T)
      (t := (Finset.univ : Finset (Fin n)).powerset)
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
  have hsum_ℓ : T.card = ∑ ℓ ∈ Finset.Icc 2 n,
      n.choose ℓ *
        (∑ k ∈ Finset.Icc 1 (ℓ - 1),
          (ℓ.choose k - if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0)) *
        (partialParkingFunctions (n - ℓ) (n - 2)).card := by
    rw [hsum_pow, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin,
      show Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) by
        ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hsmall : ∀ d < 2, ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (T.filter fun x ↦ projL x = L).card = 0 := fun d hd ↦
      Finset.sum_eq_zero fun L hL ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun x hx hLeq ↦ by
          have hge := (isParkingFunction_iff_card_lt_ge x).mp
            (mem_parkingFunctions.mp (Finset.mem_filter.mp hx).1) 2 hn
          have hfeq : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < 2) = projL x := by
            ext i; simp only [projL, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.le_def]; omega
          rw [hfeq, hLeq, (Finset.mem_powersetCard.mp hL).2] at hge; omega)
    rw [hsmall 0 (by omega), hsmall 1 (by omega), zero_add, zero_add]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ2 := (Finset.mem_Icc.mp hℓ).1
    have hconst : ∀ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        (T.filter fun x ↦ projL x = L).card =
          (∑ k ∈ Finset.Icc 1 (ℓ - 1),
              (ℓ.choose k - if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0)) *
            (partialParkingFunctions (n - ℓ) (n - 2)).card := fun L hL ↦ by
      have hL2 : 2 ≤ L.card := by rw [(Finset.mem_powersetCard.mp hL).2]; exact hℓ2
      rw [show T.filter (fun x ↦ projL x = L) = (parkingFunctions n).filter fun x ↦
            IsLuckySpot x ⟨1, hn⟩ ∧ projL x = L by ext x; simp [T, and_assoc],
        card_spot_one_fiber hn L hL2, (Finset.mem_powersetCard.mp hL).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [luckySpotCount_def]; change (T.card : ℚ) = _; rw [hsum_ℓ, Nat.cast_sum]
  let a : ℚ := (n : ℚ) - 1
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have ha_eq : ((n - 2 : ℕ) : ℚ) + 1 = a := by dsimp only [a]; rw [Nat.cast_sub hn]; push_cast; ring
  let g : ℕ → ℚ := fun ℓ ↦
    (n.choose ℓ : ℚ) * (3 * (2 : ℚ) ^ ℓ - 4) * ((ℓ : ℚ) - 1) * a ^ (n - ℓ)
  let Sℓ : ℚ := ∑ ℓ ∈ Finset.Icc 2 n,
    ((n.choose ℓ * (∑ k ∈ Finset.Icc 1 (ℓ - 1),
        (ℓ.choose k - if 2 ≤ k then (ℓ - 2).choose (k - 2) else 0)) *
      (partialParkingFunctions (n - ℓ) (n - 2)).card : ℕ) : ℚ)
  change Sℓ = _
  have hmul_sum : 4 * a * Sℓ = ∑ ℓ ∈ Finset.Icc 2 n, g ℓ := by
    dsimp only [Sℓ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ2, hℓn⟩; push_cast
    rw [inner_sum_spot_one hℓ2, card_partialParkingFunctions_rat (by omega : n - ℓ ≤ n - 2),
      show n - 2 + 1 - (n - ℓ) = ℓ - 1 by omega, Nat.cast_sub (by omega : 1 ≤ ℓ), ha_eq,
      show (((n - ℓ : ℕ) : ℤ) - 1) = -1 + ((n - ℓ : ℕ) : ℤ) by ring,
      zpow_add₀ ha_ne, zpow_neg_one, zpow_natCast]; push_cast
    dsimp only [g]; field_simp [ha_ne]
  have hfull_g : ∑ ℓ ∈ Finset.range (n + 1), g ℓ = a ^ n + ∑ ℓ ∈ Finset.Icc 2 n, g ℓ := by
    rw [show Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) by
          ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      show g 0 = a ^ n by simp [g]; ring, show g 1 = 0 by simp [g], zero_add]
  have heval_g : ∑ ℓ ∈ Finset.range (n + 1), g ℓ =
      3 * (n : ℚ) * 2 * ((n : ℚ) + 1) ^ (n - 1) - 3 * ((n : ℚ) + 1) ^ n := by
    rw [Finset.sum_congr rfl (fun ℓ _ ↦ show g ℓ =
        3 * ((ℓ : ℚ) * (n.choose ℓ : ℚ) * (2 : ℚ) ^ ℓ * a ^ (n - ℓ)) -
        3 * ((n.choose ℓ : ℚ) * (2 : ℚ) ^ ℓ * a ^ (n - ℓ)) -
        4 * ((ℓ : ℚ) * (n.choose ℓ : ℚ) * (1 : ℚ) ^ ℓ * a ^ (n - ℓ)) +
        4 * ((n.choose ℓ : ℚ) * (1 : ℚ) ^ ℓ * a ^ (n - ℓ)) by dsimp only [g]; ring)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [binom_weighted_sum_rat (by omega : 1 ≤ n), binom_sum_rat,
      binom_weighted_sum_rat (by omega : 1 ≤ n), binom_sum_rat,
      show (2 : ℚ) + a = (n : ℚ) + 1 by dsimp only [a]; ring,
      show (1 : ℚ) + a = (n : ℚ) by dsimp only [a]; ring,
      show (n : ℚ) ^ n = (n : ℚ) * (n : ℚ) ^ (n - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]]; ring
  have h1 : ((n : ℚ) + 1) ^ n = ((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h2 : a ^ n = a * a ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hcancel := mul_left_cancel₀ ha_ne (by linarith [hmul_sum, hfull_g, heval_g, h1, h2] :
    a * (4 * Sℓ) = a * (3 * ((n : ℚ) + 1) ^ (n - 1) - a ^ (n - 1)))
  dsimp only [a] at hcancel; linarith

/-- **Theorem 3.1, natural-number form**: for `2 ≤ n`,
`4 * luckySpotCount n ⟨1, hn⟩ = 3 * (n + 1) ^ (n - 1) - (n - 1) ^ (n - 1)`. -/
theorem four_mul_luckySpotCount_one {n : ℕ} (hn : 2 ≤ n) :
    4 * luckySpotCount n ⟨1, hn⟩ = 3 * (n + 1) ^ (n - 1) - (n - 1) ^ (n - 1) := by
  apply Nat.cast_injective (R := ℚ)
  have hrat := luckySpotCount_one_rat hn
  rw [← Nat.cast_sum, sum_luckyCarSpotCount_left] at hrat
  have hle : (n - 1) ^ (n - 1) ≤ 3 * (n + 1) ^ (n - 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith

/-- **Observation 3.2**: for `1 ≤ n`, the number of parking functions of length `n` for which the
last spot `⟨n - 1, by omega⟩` is lucky equals `n ^ (n - 1)`. -/
theorem luckySpotCount_last {n : ℕ} (hn : 1 ≤ n) :
    luckySpotCount n ⟨n - 1, by omega⟩ = n ^ (n - 1) := by
  rw [← sum_luckyCarSpotCount_left]
  rw [Finset.sum_congr rfl (fun i _ ↦ luckyCarSpotCount_last_spot hn i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]

/-- **Observation 3.2 (column sum form)**: for `1 ≤ n`,
`∑ i : Fin n, luckyCarSpotCount n i ⟨n - 1, by omega⟩ = n ^ (n - 1)`. -/
theorem sum_luckyCarSpotCount_last {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, luckyCarSpotCount n i ⟨n - 1, by omega⟩ = n ^ (n - 1) := by
  rw [sum_luckyCarSpotCount_left, luckySpotCount_last hn]

end LuckySpotColumnSums

/-! ### Table 2 asymptotics and Conjecture 3.1 -/

section AsymptoticsAndConjecture

/-- **Table 2 (`j = 1`)**: the asymptotic probability that spot `0` (the first spot) is lucky is
`1`. -/
theorem tendsto_luckySpotProb_zero :
    Tendsto (fun n : ℕ ↦ (luckySpotCount (n + 1) ⟨0, Nat.succ_pos n⟩ : ℝ) / ((n + 2 : ℝ) ^ n))
      atTop (nhds 1) := by
  have hconst :
      (fun n : ℕ ↦ (luckySpotCount (n + 1) ⟨0, Nat.succ_pos n⟩ : ℝ) / ((n + 2 : ℝ) ^ n)) =
        fun _ ↦ (1 : ℝ) := by
    funext n; rw [luckySpotCount_zero (Nat.succ_pos n)]; push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, div_self (pow_ne_zero n (by positivity))]
  rw [hconst]; exact tendsto_const_nhds

/-- **Table 2 (`j = 2`)**: the asymptotic probability that spot `1` (the second spot) is lucky is
`3 / 4 - (1 / 4) * Real.exp (-2)`. -/
theorem tendsto_luckySpotProb_one :
    Tendsto (fun n : ℕ ↦ (luckySpotCount (n + 2) ⟨1, by omega⟩ : ℝ) / ((n + 3 : ℝ) ^ (n + 1)))
      atTop (nhds (3 / 4 - (1 / 4) * Real.exp (-2))) := by
  have hrewrite :
      (fun n : ℕ ↦ (luckySpotCount (n + 2) ⟨1, by omega⟩ : ℝ) / ((n + 3 : ℝ) ^ (n + 1))) =
        fun n : ℕ ↦ 3 / 4 - (1 / 4) * (((n + 1 : ℝ) / (n + 3 : ℝ)) ^ (n + 1)) := by
    funext n
    have h4 := congrArg (Nat.cast (R := ℝ)) (four_mul_luckySpotCount_one (n := n + 2) (by omega))
    have hle : (n + 2 - 1) ^ (n + 2 - 1) ≤ 3 * (n + 2 + 1) ^ (n + 2 - 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.cast_sub hle] at h4; push_cast at h4
    have hnat : 4 * (luckySpotCount (n + 2) ⟨1, by omega⟩ : ℝ) =
        3 * ((n + 3 : ℝ) ^ (n + 1)) - ((n + 1 : ℝ) ^ (n + 1)) := by
      simpa [show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring,
        show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring] using h4
    have hne : (n + 3 : ℝ) ≠ 0 := by positivity
    rw [div_pow]; field_simp [hne]; linarith
  rw [hrewrite]
  have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 3 : ℝ)) ^ (n + 1))
      atTop (nhds (Real.exp (-2))) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hden : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (4 : ℝ) / (k : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hratio : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((1 : ℝ) + (4 : ℝ) / (k : ℝ))) atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero using 1; norm_num
    have hlim_g : Tendsto (fun k : ℕ ↦ (k : ℝ) * ((-2 : ℝ) / ((k : ℝ) + 4))) atTop (nhds (-2)) := by
      have hcongr : (fun k : ℕ ↦ (k : ℝ) * ((-2 : ℝ) / ((k : ℝ) + 4))) =ᶠ[atTop]
          fun k : ℕ ↦ (-2 : ℝ) * ((1 : ℝ) / ((1 : ℝ) + (4 : ℝ) / (k : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hk4_ne : (k : ℝ) + 4 ≠ 0 := by positivity
        field_simp [hk_ne, hk4_ne]
      have hmul := (tendsto_const_nhds (x := (-2 : ℝ))).mul hratio
      rw [mul_one] at hmul; exact hmul.congr' hcongr.symm
    have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (-2 : ℝ) / ((k : ℝ) + 4)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hexp := hbase.mul (hbase.mul (Real.tendsto_one_add_pow_exp_of_tendsto hlim_g))
    rw [one_mul, one_mul] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    have hk4_ne : (k : ℝ) + 4 ≠ 0 := by positivity
    rw [show (1 : ℝ) + (-2 : ℝ) / ((k : ℝ) + 4) = ((k : ℝ) + 2) / ((k : ℝ) + 4) by
          field_simp [hk4_ne]; ring,
      show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) + 3 = (k : ℝ) + 4 by push_cast; ring,
      ← pow_succ', ← pow_succ']
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)

/-- **Conjecture 3.1** (`arXiv:2412.07873v1`, Section 3, Conjecture 3.1): for every `m ≥ 1`
(corresponding to the `(m + 1)`-st spot in 1-indexed notation), there exists a polynomial
`f : Polynomial ℚ` of degree `m - 1` and a rational number `r : ℚ` such that for all `n > m`,
the rational count `luckySpotCount n ⟨m, hn⟩` equals
`((m + 2) / (2 * (m + 1))) * (n + 1) ^ (n - 1) - f.eval n * (n - m) ^ (n - m)`,
and the asymptotic probability that spot `m` is lucky equals
`(m + 2) / (2 * (m + 1)) - r * exp (-(m + 1))`. -/
@[nolint defsWithUnderscore]
def LuckySpotColumnConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∃ f : Polynomial ℚ, f.natDegree = m - 1 ∧ ∀ (n : ℕ) (hn : m < n),
      (luckySpotCount n ⟨m, hn⟩ : ℚ) =
        (((m : ℚ) + 2) / (2 * ((m : ℚ) + 1))) * ((n : ℚ) + 1) ^ (n - 1) -
          f.eval (n : ℚ) * ((n : ℚ) - (m : ℚ)) ^ (n - m)) ∧
    (∃ r : ℚ, Tendsto (fun n : ℕ ↦
        (luckySpotCount (n + m + 1) ⟨m, by omega⟩ : ℝ) / ((n + m + 2 : ℝ) ^ (n + m)))
      atTop (nhds ((((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) - (r : ℝ) * Real.exp (-((m : ℝ) + 1)))))

end AsymptoticsAndConjecture

end Papers.arxiv_2412_07873
