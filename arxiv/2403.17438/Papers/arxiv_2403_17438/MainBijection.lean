module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Excess
public import Papers.arxiv_2403_17438.DyckBijection
public import Papers.arxiv_2403_17438.LukasiewiczStats

/-!
# The Bijection Between Non-Decreasing Parking Functions and Łukasiewicz Paths

This module formalizes Section 2 of Selig and Zhu (`arXiv:2403.17438`) through the main bijection:
the multiplicity-offset map `pfToLuk` from parking functions to Łukasiewicz paths, the
prefix-height / excess-cars identity, the inverse replication algorithm `lukToPF` and its
graphical step-crossing characterization, the statistic-preserving bijection `incPFEquivLuk`
between non-decreasing parking functions and Łukasiewicz paths mapping total displacement to
trapezium area and maximum displacement to path height, the Dyck-word comparison on `U`/`D` steps,
and the general height lower bound `lukHeight (pfToLuk p) ≤ maxDisplacement p.2`.

## Main declarations

* **Map from parking functions to Łukasiewicz paths**:
  `Papers.arxiv_2403_17438.pfToLuk`, `Papers.arxiv_2403_17438.pfToLuk_def`,
  `Papers.arxiv_2403_17438.steps_pfToLuk`, `Papers.arxiv_2403_17438.pfToLuk_comp_equiv`.
* **Prefix height and excess cars**:
  `Papers.arxiv_2403_17438.prefixHeight_pfToLuk_add_eq`,
  `Papers.arxiv_2403_17438.prefixHeight_pfToLuk_eq_card_sub`,
  `Papers.arxiv_2403_17438.prefixHeight_pfToLuk_succ`,
  `Papers.arxiv_2403_17438.prefixHeight_pfToLuk_of_monotone`.
* **Inverse algorithm and graphical step-crossing characterization**:
  `Papers.arxiv_2403_17438.lukToPFList`, `Papers.arxiv_2403_17438.lukToPFList_def`,
  `Papers.arxiv_2403_17438.lukToPFList_eq_flatMap`,
  `Papers.arxiv_2403_17438.length_lukToPFList`,
  `Papers.arxiv_2403_17438.pairwise_le_lukToPFList`, `Papers.arxiv_2403_17438.lukToPF`,
  `Papers.arxiv_2403_17438.lukToPF_def`, `Papers.arxiv_2403_17438.coe_lukToPF_apply`,
  `Papers.arxiv_2403_17438.lukToPF_apply_eq_iff`, `Papers.arxiv_2403_17438.pfToLuk_lukToPF`,
  `Papers.arxiv_2403_17438.lukToPF_pfToLuk`, `Papers.arxiv_2403_17438.incPFEquivLuk`,
  `Papers.arxiv_2403_17438.incPFEquivLuk_apply`,
  `Papers.arxiv_2403_17438.incPFEquivLuk_symm_apply`.
* **Main bijection, displacement-to-area/height identities, Dyck-word comparison, and height
bound**:
  `Papers.arxiv_2403_17438.pfToLuk_inc_bijective`,
  `Papers.arxiv_2403_17438.carDisplacement_of_monotone_add`,
  `Papers.arxiv_2403_17438.totalDisplacement_eq_area_pfToLuk_of_monotone`,
  `Papers.arxiv_2403_17438.maxDisplacement_eq_height_pfToLuk`,
  `Papers.arxiv_2403_17438.thm_bij_pf_luk`,
  `Papers.arxiv_2403_17438.equivDyckWord_incPFEquivLuk_toList`,
  `Papers.arxiv_2403_17438.height_pfToLuk_le_maxDisplacement`.

## Source correspondence

* , , :
  `pfToLuk`, `pfToLuk_def`, `steps_pfToLuk`, `pfToLuk_comp_equiv`.
* , :
  `prefixHeight_pfToLuk_add_eq`, `prefixHeight_pfToLuk_eq_card_sub`,
  `prefixHeight_pfToLuk_succ`, `prefixHeight_pfToLuk_of_monotone`.
* , :
  `lukToPFList`, `lukToPFList_eq_flatMap`, `length_lukToPFList`, `pairwise_le_lukToPFList`,
  `lukToPF`, `pfToLuk_lukToPF`, `lukToPF_pfToLuk`, `incPFEquivLuk`.
* : `lukToPF_apply_eq_iff`.
* , :
  `pfToLuk_inc_bijective`, `carDisplacement_of_monotone_add`,
  `totalDisplacement_eq_area_pfToLuk_of_monotone`, `maxDisplacement_eq_height_pfToLuk`,
  `thm_bij_pf_luk`.
* : `equivDyckWord_incPFEquivLuk_toList`.
*  (height bound on general parking functions):
  `height_pfToLuk_le_maxDisplacement`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_17438

public section

open Combinatorics Finset

/-! ### 1. Multiplicity-Offset Map from Parking Functions to Łukasiewicz Paths -/

private theorem card_filter_val_lt {n j : ℕ} (hj : j ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j).card = j := by
  conv_rhs => rw [← Finset.card_range j]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

private theorem sum_ite_lt_prefCount_sub_one {n j : ℕ} (α : Fin n → Fin n) (hj : j ≤ n) :
    (∑ i : Fin n, if (i : ℕ) < j then ((prefCount α i : ℤ) - 1) else 0) =
      ((Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < j).card : ℤ) - (j : ℤ) := by
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_prefCount_eq_card_filter]
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ α i ∈ Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < j) =
        Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < j := by
    ext i
    simp
  rw [hfilt, Finset.sum_const, card_filter_val_lt hj, nsmul_eq_mul, mul_one]

/-- Maps a parking function `p : ParkingFunction n` to the Łukasiewicz path of length `n` whose
`i`-th step is `(prefCount p.1 i : ℤ) - 1`, one less than the number of cars preferring spot
`i`. -/
def pfToLuk {n : ℕ} (p : ParkingFunction n) : LukasiewiczPath n where
  steps i := (prefCount p.1 i : ℤ) - 1
  step_ge _ := by omega
  prefix_nonneg k hk := by
    rw [sum_ite_lt_prefCount_sub_one p.1 hk]
    have hge := (isParkingFunction_iff_card_lt_ge p.1).mp p.2 k hk
    omega
  final_zero := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_prefCount, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]

/-- Step-function unfolding of `pfToLuk`. -/
theorem pfToLuk_def {n : ℕ} (p : ParkingFunction n) :
    (pfToLuk p).steps = fun i ↦ (prefCount p.1 i : ℤ) - 1 := by
  rfl

/-- Pointwise evaluation of the `i`-th step of `pfToLuk`. -/
@[simp, grind =]
theorem steps_pfToLuk {n : ℕ} (p : ParkingFunction n) (i : Fin n) :
    (pfToLuk p).steps i = (prefCount p.1 i : ℤ) - 1 := by
  rfl

/-- Permuting car indices leaves the associated Łukasiewicz path invariant. -/
@[simp, grind =]
theorem pfToLuk_comp_equiv {n : ℕ} (p : ParkingFunction n) (σ : Equiv.Perm (Fin n)) :
    pfToLuk ⟨p.1 ∘ σ, (isParkingFunction_comp_equiv p.1 σ).mpr p.2⟩ = pfToLuk p := by
  ext i
  simp

/-! ### 2. Prefix Height and Excess Cars -/

/-- For any parking function `p` and `j ≤ n`, adding `j` to the prefix height of `pfToLuk p` after
`j` steps equals the number of cars preferring one of the first `j` spots. -/
theorem prefixHeight_pfToLuk_add_eq {n : ℕ} (p : ParkingFunction n) {j : ℕ} (hj : j ≤ n) :
    (pfToLuk p).prefixHeight j + j =
      (Finset.univ.filter fun i : Fin n ↦ (p.1 i : ℕ) < j).card := by
  have hcast := (pfToLuk p).intCast_prefixHeight j
  simp only [steps_pfToLuk] at hcast
  rw [sum_ite_lt_prefCount_sub_one p.1 hj] at hcast
  omega

/-- For any parking function `p` and `j ≤ n`, the prefix height of `pfToLuk p` after `j` steps
equals the excess number of cars preferring one of the first `j` spots. -/
theorem prefixHeight_pfToLuk_eq_card_sub {n : ℕ} (p : ParkingFunction n) {j : ℕ} (hj : j ≤ n) :
    (pfToLuk p).prefixHeight j =
      (Finset.univ.filter fun i : Fin n ↦ (p.1 i : ℕ) < j).card - j := by
  have hadd := prefixHeight_pfToLuk_add_eq p hj
  omega

/-- At step `j.1 + 1` for `j : Fin n`, the prefix height of `pfToLuk p` equals the number of cars
preferring a spot `≤ j` minus `j.1 + 1`. -/
theorem prefixHeight_pfToLuk_succ {n : ℕ} (p : ParkingFunction n) (j : Fin n) :
    (pfToLuk p).prefixHeight (j.1 + 1) =
      (Finset.univ.filter fun i : Fin n ↦ p.1 i ≤ j).card - (j.1 + 1) := by
  rw [prefixHeight_pfToLuk_eq_card_sub p (Nat.succ_le_of_lt j.2)]
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ (p.1 i : ℕ) < j.1 + 1) =
        Finset.univ.filter fun i : Fin n ↦ p.1 i ≤ j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  rw [hfilt]

/-- Excess-cars formula for the prefix height of `pfToLuk p.toParkingFunction` when `p` is a
non-decreasing parking function. -/
theorem prefixHeight_pfToLuk_of_monotone {n : ℕ} (p : NonDecreasingParkingFunction n) {j : ℕ}
    (hj : j ≤ n) :
    (pfToLuk p.toParkingFunction).prefixHeight j =
      (Finset.univ.filter fun i : Fin n ↦ (p.1 i : ℕ) < j).card - j := by
  rw [prefixHeight_pfToLuk_eq_card_sub p.toParkingFunction hj,
    NonDecreasingParkingFunction.toParkingFunction_coe]

/-! ### 3. Inverse Algorithm and Graphical Step-Crossing Characterization -/

/-- Iterative list construction converting a Łukasiewicz path `ℓ` of length `n` into a preference
list by starting from `[]` and appending `(ℓ.steps i + 1).toNat` copies of `i` for each
`i ∈ List.finRange n`. -/
def lukToPFList {n : ℕ} (ℓ : LukasiewiczPath n) : List (Fin n) :=
  (List.finRange n).foldl (fun acc i ↦ acc ++ List.replicate (ℓ.steps i + 1).toNat i) []

/-- Definitional unfolding of `lukToPFList`. -/
theorem lukToPFList_def {n : ℕ} (ℓ : LukasiewiczPath n) :
    lukToPFList ℓ =
      (List.finRange n).foldl (fun acc i ↦ acc ++ List.replicate (ℓ.steps i + 1).toNat i) [] := by
  rfl

private theorem foldl_append_eq_append_flatMap {α β : Type*} (f : α → List β) :
    ∀ (xs : List α) (init : List β),
      xs.foldl (fun acc a ↦ acc ++ f a) init = init ++ xs.flatMap f
  | [], init => by simp
  | a :: xs, init => by
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [foldl_append_eq_append_flatMap f xs (init ++ f a), List.append_assoc]

/-- Expresses `lukToPFList` as a `List.flatMap` over `List.finRange n`. -/
theorem lukToPFList_eq_flatMap {n : ℕ} (ℓ : LukasiewiczPath n) :
    lukToPFList ℓ =
      (List.finRange n).flatMap fun i ↦ List.replicate (ℓ.steps i + 1).toNat i := by
  rw [lukToPFList_def, foldl_append_eq_append_flatMap, List.nil_append]

private theorem length_flatMap_take_finRange {n : ℕ} (ℓ : LukasiewiczPath n) :
    ∀ {j : ℕ} (_ : j ≤ n),
      (((List.finRange n).take j).flatMap
        fun i ↦ List.replicate (ℓ.steps i + 1).toNat i).length = j + ℓ.prefixHeight j
  | 0, _ => by simp
  | k + 1, hk => by
    have hklt : k < n := Nat.lt_of_succ_le hk
    have hlen_fr : k < (List.finRange n).length := by simpa using hklt
    rw [List.take_add_one, List.getElem?_eq_getElem hlen_fr, Option.toList_some,
      List.flatMap_append, List.length_append, length_flatMap_take_finRange ℓ hklt.le,
      List.flatMap_singleton, List.length_replicate, List.getElem_finRange]
    have hstep_ge := ℓ.step_ge ⟨k, hklt⟩
    have hsucc := ℓ.intCast_prefixHeight_succ hklt
    change (ℓ.prefixHeight (k + 1) : ℤ) = (ℓ.prefixHeight k : ℤ) + ℓ.steps ⟨k, hklt⟩ at hsucc
    have hcast : (Fin.cast List.length_finRange ⟨k, hlen_fr⟩ : Fin n) = ⟨k, hklt⟩ := rfl
    rw [hcast]
    omega

/-- The list `lukToPFList ℓ` constructed from any Łukasiewicz path of length `n` has length `n`. -/
theorem length_lukToPFList {n : ℕ} (ℓ : LukasiewiczPath n) :
    (lukToPFList ℓ).length = n := by
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  have hlen := length_flatMap_take_finRange ℓ le_rfl
  rw [htake, ← lukToPFList_eq_flatMap, ℓ.prefixHeight_self, add_zero] at hlen
  exact hlen

private theorem lukToPFList_decomp {n : ℕ} (ℓ : LukasiewiczPath n) (j : Fin n) :
    lukToPFList ℓ =
      (((List.finRange n).take j.1).flatMap fun r ↦ List.replicate (ℓ.steps r + 1).toNat r) ++
        List.replicate (ℓ.steps j + 1).toNat j ++
        (((List.finRange n).drop (j.1 + 1)).flatMap
          fun r ↦ List.replicate (ℓ.steps r + 1).toNat r) := by
  have hjlen : j.1 < (List.finRange n).length := by simp
  have hsplit :
      List.finRange n =
        (List.finRange n).take j.1 ++ (j :: (List.finRange n).drop (j.1 + 1)) := by
    have hcons := List.drop_eq_getElem_cons hjlen
    have hget : (List.finRange n)[j.1] = j := by simp
    rw [hget] at hcons
    rw [← hcons, List.take_append_drop]
  rw [lukToPFList_eq_flatMap]
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private theorem getElem_lukToPFList_lt_of_lt {n : ℕ} (ℓ : LukasiewiczPath n) (i j : Fin n)
    (hi : i.1 < j.1 + ℓ.prefixHeight j.1) :
    (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) < j := by
  set L := ((List.finRange n).take j.1).flatMap fun r ↦ List.replicate (ℓ.steps r + 1).toNat r
  have hLlen : L.length = j.1 + ℓ.prefixHeight j.1 := length_flatMap_take_finRange ℓ j.2.le
  have hiL : i.1 < L.length := hLlen ▸ hi
  have hmem : (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) ∈ L := by
    have hget :
        (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) = L[i.1]'hiL := by
      conv_lhs => simp only [lukToPFList_decomp ℓ j, List.append_assoc]
      exact List.getElem_append_left hiL
    rw [hget]
    exact List.getElem_mem hiL
  obtain ⟨r, hr_take, hr_rep⟩ := List.mem_flatMap.mp hmem
  have hr_eq : (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) = r :=
    List.eq_of_mem_replicate hr_rep
  obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp hr_take
  rw [List.length_take] at hk_len
  have hkj : k < j.1 := lt_of_lt_of_le hk_len (min_le_left _ _)
  rw [List.getElem_take, List.getElem_finRange] at hk_eq
  rw [hr_eq, ← hk_eq]
  exact Fin.lt_def.mpr hkj

private theorem getElem_lukToPFList_eq_of_mem_Ico {n : ℕ} (ℓ : LukasiewiczPath n) (i j : Fin n)
    (hlo : j.1 + ℓ.prefixHeight j.1 ≤ i.1) (hhi : i.1 < j.1 + 1 + ℓ.prefixHeight (j.1 + 1)) :
    (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) = j := by
  set L := ((List.finRange n).take j.1).flatMap fun r ↦ List.replicate (ℓ.steps r + 1).toNat r
  set M := List.replicate (ℓ.steps j + 1).toNat j
  have hLlen : L.length = j.1 + ℓ.prefixHeight j.1 := length_flatMap_take_finRange ℓ j.2.le
  have hstep_ge := ℓ.step_ge j
  have hsucc := ℓ.intCast_prefixHeight_succ j.2
  change (ℓ.prefixHeight (j.1 + 1) : ℤ) = (ℓ.prefixHeight j.1 : ℤ) + ℓ.steps j at hsucc
  have hLMlen : (L ++ M).length = j.1 + 1 + ℓ.prefixHeight (j.1 + 1) := by
    rw [List.length_append, hLlen, List.length_replicate]
    omega
  have hiLM : i.1 < (L ++ M).length := hLMlen ▸ hhi
  have hiM : i.1 - L.length < M.length := by
    rw [List.length_append] at hiLM
    omega
  have hget : (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) = M[i.1 - L.length] := by
    conv_lhs => simp only [lukToPFList_decomp ℓ j]
    rw [List.getElem_append_left hiLM, List.getElem_append_right (hLlen ▸ hlo)]
  rw [hget, List.getElem_replicate]

private theorem lt_getElem_lukToPFList_of_le {n : ℕ} (ℓ : LukasiewiczPath n) (i j : Fin n)
    (hge : j.1 + 1 + ℓ.prefixHeight (j.1 + 1) ≤ i.1) :
    j < (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) := by
  set L := ((List.finRange n).take j.1).flatMap fun r ↦ List.replicate (ℓ.steps r + 1).toNat r
  set M := List.replicate (ℓ.steps j + 1).toNat j
  set R := ((List.finRange n).drop (j.1 + 1)).flatMap fun r ↦ List.replicate (ℓ.steps r + 1).toNat r
  have hLlen : L.length = j.1 + ℓ.prefixHeight j.1 := length_flatMap_take_finRange ℓ j.2.le
  have hstep_ge := ℓ.step_ge j
  have hsucc := ℓ.intCast_prefixHeight_succ j.2
  change (ℓ.prefixHeight (j.1 + 1) : ℤ) = (ℓ.prefixHeight j.1 : ℤ) + ℓ.steps j at hsucc
  have hLMlen : (L ++ M).length = j.1 + 1 + ℓ.prefixHeight (j.1 + 1) := by
    rw [List.length_append, hLlen, List.length_replicate]
    omega
  have htot : (L ++ M ++ R).length = n := by
    rw [← lukToPFList_decomp ℓ j, length_lukToPFList]
  have hiR : i.1 - (L ++ M).length < R.length := by
    rw [List.length_append] at htot
    omega
  have hmem : (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) ∈ R := by
    have hget :
        (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) =
          R[i.1 - (L ++ M).length]'hiR := by
      conv_lhs => simp only [lukToPFList_decomp ℓ j]
      exact List.getElem_append_right (hLMlen ▸ hge)
    rw [hget]
    exact List.getElem_mem hiR
  obtain ⟨r, hr_drop, hr_rep⟩ := List.mem_flatMap.mp hmem
  have hr_eq : (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) = r :=
    List.eq_of_mem_replicate hr_rep
  obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp hr_drop
  rw [List.getElem_drop, List.getElem_finRange] at hk_eq
  rw [hr_eq, ← hk_eq]
  exact Fin.lt_def.mpr (by dsimp; omega)

private theorem getElem_lukToPFList_le_iff {n : ℕ} (ℓ : LukasiewiczPath n) (i j : Fin n) :
    (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) ≤ j ↔
      i.1 < j.1 + 1 + ℓ.prefixHeight (j.1 + 1) := by
  have hstep_ge := ℓ.step_ge j
  have hsucc := ℓ.intCast_prefixHeight_succ j.2
  change (ℓ.prefixHeight (j.1 + 1) : ℤ) = (ℓ.prefixHeight j.1 : ℤ) + ℓ.steps j at hsucc
  have hbound : j.1 + ℓ.prefixHeight j.1 ≤ j.1 + 1 + ℓ.prefixHeight (j.1 + 1) := by omega
  by_cases hhi : i.1 < j.1 + 1 + ℓ.prefixHeight (j.1 + 1)
  · refine iff_of_true ?_ hhi
    by_cases hlo : i.1 < j.1 + ℓ.prefixHeight j.1
    · exact (getElem_lukToPFList_lt_of_lt ℓ i j hlo).le
    · exact (getElem_lukToPFList_eq_of_mem_Ico ℓ i j (not_lt.mp hlo) hhi).le
  · refine iff_of_false ?_ hhi
    exact not_le_of_gt (lt_getElem_lukToPFList_of_le ℓ i j (not_lt.mp hhi))

/-- The entries of `lukToPFList ℓ` are weakly increasing. -/
theorem pairwise_le_lukToPFList {n : ℕ} (ℓ : LukasiewiczPath n) :
    (lukToPFList ℓ).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  have ha' : a < n := by rwa [length_lukToPFList] at ha
  have hb' : b < n := by rwa [length_lukToPFList] at hb
  let ia : Fin n := ⟨a, ha'⟩
  let ib : Fin n := ⟨b, hb'⟩
  let j : Fin n := (lukToPFList ℓ)[ib.1]'hb
  have hjb : ib.1 < j.1 + 1 + ℓ.prefixHeight (j.1 + 1) :=
    (getElem_lukToPFList_le_iff ℓ ib j).mp le_rfl
  exact (getElem_lukToPFList_le_iff ℓ ia j).mpr (hab.trans hjb)

private theorem monotone_lukToPFFun {n : ℕ} (ℓ : LukasiewiczPath n) :
    Monotone (fun i : Fin n ↦ (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2)) := by
  intro i₁ i₂ hi
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (pairwise_le_lukToPFList ℓ) i₁.1 i₂.1 _ _ hlt

private theorem isParkingFunction_lukToPFFun {n : ℕ} (ℓ : LukasiewiczPath n) :
    IsParkingFunction
      (fun i : Fin n ↦ (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2)) := by
  refine (isParkingFunction_of_monotone_iff (monotone_lukToPFFun ℓ)).mpr fun i ↦ ?_
  exact (getElem_lukToPFList_le_iff ℓ i i).mpr (by omega)

/-- Maps a Łukasiewicz path `ℓ : LukasiewiczPath n` to the non-decreasing parking function of
length `n` obtained by indexing into `lukToPFList ℓ`. -/
@[expose] def lukToPF {n : ℕ} (ℓ : LukasiewiczPath n) : NonDecreasingParkingFunction n :=
  ⟨fun i ↦ (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2),
    by exact isParkingFunction_lukToPFFun ℓ, by exact monotone_lukToPFFun ℓ⟩

/-- Underlying function unfolding of `lukToPF`. -/
theorem lukToPF_def {n : ℕ} (ℓ : LukasiewiczPath n) :
    (lukToPF ℓ).1 = fun i ↦ (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) :=
  rfl

/-- Pointwise evaluation of `lukToPF` via `lukToPFList`. -/
@[simp, grind =]
theorem coe_lukToPF_apply {n : ℕ} (ℓ : LukasiewiczPath n) (i : Fin n) :
    (lukToPF ℓ).1 i = (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2) :=
  rfl

/-- Graphical step-crossing characterization of `lukToPF`: car `i` prefers spot `j` if and only
if `i` lies in the horizontal span `[j + h(ℓ; j), j + 1 + h(ℓ; j + 1))` crossed by the `j`-th
step `(ℓ_j + 1, ℓ_j)` of `ℓ`. -/
theorem lukToPF_apply_eq_iff {n : ℕ} (ℓ : LukasiewiczPath n) (i j : Fin n) :
    (lukToPF ℓ).1 i = j ↔
      j.1 + ℓ.prefixHeight j.1 ≤ i.1 ∧ i.1 < j.1 + 1 + ℓ.prefixHeight (j.1 + 1) := by
  rw [coe_lukToPF_apply]
  constructor
  · rintro rfl
    set x := (lukToPFList ℓ)[i.1]'(by rw [length_lukToPFList]; exact i.2)
    refine ⟨?_, (getElem_lukToPFList_le_iff ℓ i x).mp le_rfl⟩
    by_contra hlt
    exact lt_irrefl x (getElem_lukToPFList_lt_of_lt ℓ i x (not_le.mp hlt))
  · rintro ⟨hlo, hhi⟩
    exact getElem_lukToPFList_eq_of_mem_Ico ℓ i j hlo hhi

/-- Applying `pfToLuk` after `lukToPF` recovers the original Łukasiewicz path. -/
@[simp, grind =]
theorem pfToLuk_lukToPF {n : ℕ} (ℓ : LukasiewiczPath n) :
    pfToLuk (lukToPF ℓ).toParkingFunction = ℓ := by
  ext j
  rw [steps_pfToLuk, NonDecreasingParkingFunction.toParkingFunction_coe, prefCount_def]
  have hsub := ℓ.prefixHeight_le_sub (j.1 + 1)
  have hstep_ge := ℓ.step_ge j
  have hsucc := ℓ.intCast_prefixHeight_succ j.2
  change (ℓ.prefixHeight (j.1 + 1) : ℤ) = (ℓ.prefixHeight j.1 : ℤ) + ℓ.steps j at hsucc
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ (lukToPF ℓ).1 i = j).card =
        (Finset.Ico (j.1 + ℓ.prefixHeight j.1) (j.1 + 1 + ℓ.prefixHeight (j.1 + 1))).card := by
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ((lukToPF_apply_eq_iff ℓ i j).mp (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have hk2 := (Finset.mem_Ico.mp hk).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (lukToPF_apply_eq_iff ℓ ⟨k, by have hk2 := (Finset.mem_Ico.mp hk).2; omega⟩ j).mpr
            (Finset.mem_Ico.mp hk)⟩,
        rfl⟩)
  rw [hcard, Nat.card_Ico]
  omega

private theorem monotone_apply_le_iff_lt_card {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f)
    (i j : Fin n) :
    f i ≤ j ↔ i.1 < (Finset.univ.filter fun k : Fin n ↦ f k ≤ j).card := by
  constructor
  · intro hij
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun k : Fin n ↦ f k ≤ j := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hf (Finset.mem_Iic.mp hk)).trans hij⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hnot
    have hgt : j < f i := lt_of_not_ge hnot
    have hsub : (Finset.univ.filter fun k : Fin n ↦ f k ≤ j) ⊆
        Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < i.1 := by
      intro k hk
      have hfk : f k ≤ j := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      by_contra hki
      have hik : i ≤ k := Fin.le_iff_val_le_val.mpr (not_lt.mp hki)
      exact not_lt_of_ge ((hf hik).trans hfk) hgt
    have hle := Finset.card_le_card hsub
    rw [card_filter_val_lt i.2.le] at hle
    omega

/-- Applying `lukToPF` after `pfToLuk` recovers any non-decreasing parking function. -/
@[simp, grind =]
theorem lukToPF_pfToLuk {n : ℕ} (p : NonDecreasingParkingFunction n) :
    lukToPF (pfToLuk p.toParkingFunction) = p := by
  ext i : 2
  set ℓ := pfToLuk p.toParkingFunction
  have hiff : ∀ j : Fin n, (lukToPF ℓ).1 i ≤ j ↔ p.1 i ≤ j := by
    intro j
    rw [coe_lukToPF_apply, getElem_lukToPFList_le_iff, monotone_apply_le_iff_lt_card p.2.2 i j]
    have hcard := prefixHeight_pfToLuk_add_eq p.toParkingFunction (Nat.succ_le_of_lt j.2)
    have hfilt :
        (Finset.univ.filter fun k : Fin n ↦ (p.1 k : ℕ) < j.1 + 1) =
          Finset.univ.filter fun k : Fin n ↦ p.1 k ≤ j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    rw [NonDecreasingParkingFunction.toParkingFunction_coe, hfilt] at hcard
    rw [← hcard, add_comm]
  exact le_antisymm ((hiff (p.1 i)).mpr le_rfl) ((hiff ((lukToPF ℓ).1 i)).mp le_rfl)

/-- Explicit equivalence between non-decreasing parking functions of length `n` and Łukasiewicz
paths of length `n`. -/
@[expose] def incPFEquivLuk (n : ℕ) : NonDecreasingParkingFunction n ≃ LukasiewiczPath n where
  toFun p := pfToLuk p.toParkingFunction
  invFun := lukToPF
  left_inv := lukToPF_pfToLuk
  right_inv := pfToLuk_lukToPF

/-- Forward application of `incPFEquivLuk` evaluates `pfToLuk`. -/
@[simp, grind =]
theorem incPFEquivLuk_apply {n : ℕ} (p : NonDecreasingParkingFunction n) :
    incPFEquivLuk n p = pfToLuk p.toParkingFunction :=
  rfl

/-- Inverse application of `incPFEquivLuk` evaluates `lukToPF`. -/
@[simp, grind =]
theorem incPFEquivLuk_symm_apply {n : ℕ} (ℓ : LukasiewiczPath n) :
    (incPFEquivLuk n).symm ℓ = lukToPF ℓ :=
  rfl

/-! ### 4. Main Bijection, Displacement Identities, Dyck-Word Comparison, and Height Bound -/

/-- Restricted to non-decreasing parking functions of length `n`, `pfToLuk` is a bijection onto
`LukasiewiczPath n`. -/
theorem pfToLuk_inc_bijective (n : ℕ) :
    Function.Bijective (fun p : NonDecreasingParkingFunction n ↦ pfToLuk p.toParkingFunction) :=
  (incPFEquivLuk n).bijective

/-- Partial displacement formula for a non-decreasing parking function `p`: for any spot `j` and
offset `r` such that `(pfToLuk p.toParkingFunction).prefixHeight j.1 + r` does not exceed
`(pfToLuk p.toParkingFunction).prefixHeight (j.1 + 1)`, the car at index
`j.1 + (pfToLuk p.toParkingFunction).prefixHeight j.1 + r` has displacement
`(pfToLuk p.toParkingFunction).prefixHeight j.1 + r`. -/
theorem carDisplacement_of_monotone_add {n : ℕ} (p : NonDecreasingParkingFunction n)
    (j : Fin n) (r : ℕ) (hr : j.1 + (pfToLuk p.toParkingFunction).prefixHeight j.1 + r < n)
    (hr_le : (pfToLuk p.toParkingFunction).prefixHeight j.1 + r ≤
      (pfToLuk p.toParkingFunction).prefixHeight (j.1 + 1)) :
    carDisplacement p.2.1 ⟨j.1 + (pfToLuk p.toParkingFunction).prefixHeight j.1 + r, hr⟩ =
      (pfToLuk p.toParkingFunction).prefixHeight j.1 + r := by
  let ℓ := pfToLuk p.toParkingFunction
  have hr' : j.1 + ℓ.prefixHeight j.1 + r < n := hr
  have hr_le' : ℓ.prefixHeight j.1 + r ≤ ℓ.prefixHeight (j.1 + 1) := hr_le
  have hp_eq : p.1 = (lukToPF ℓ).1 := congrArg Subtype.val (lukToPF_pfToLuk p).symm
  let i : Fin n := ⟨j.1 + ℓ.prefixHeight j.1 + r, hr'⟩
  have hij : p.1 i = j := by
    rw [hp_eq]
    exact (lukToPF_apply_eq_iff ℓ i j).mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
  rw [carDisplacement_of_monotone p.2.1 p.2.2 i, hij]
  change j.1 + ℓ.prefixHeight j.1 + r - j.1 = ℓ.prefixHeight j.1 + r
  omega

/-- For any non-decreasing parking function `p`, its total displacement equals the area of the
corresponding Łukasiewicz path `pfToLuk p.toParkingFunction`. -/
theorem totalDisplacement_eq_area_pfToLuk_of_monotone {n : ℕ}
    (p : NonDecreasingParkingFunction n) :
    totalDisplacement p.2.1 = lukArea (pfToLuk p.toParkingFunction) := by
  let ℓ := pfToLuk p.toParkingFunction
  change totalDisplacement p.2.1 = lukArea ℓ
  have hp_eq : p.1 = (lukToPF ℓ).1 := congrArg Subtype.val (lukToPF_pfToLuk p).symm
  rw [totalDisplacement_def,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := p.1)
      (fun _ _ ↦ Finset.mem_univ _) (carDisplacement p.2.1),
    lukArea_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep_ge := ℓ.step_ge j
  rcases eq_or_lt_of_le hstep_ge with hneg | hpos
  · have hp0 : prefCount p.1 j = 0 := by
      have hs : ℓ.steps j = (prefCount p.1 j : ℤ) - 1 := by
        simp [ℓ]
      omega
    have hemp : (Finset.univ.filter fun i : Fin n ↦ p.1 i = j) = ∅ :=
      Finset.card_eq_zero.mp (prefCount_def p.1 j ▸ hp0)
    rw [hemp, Finset.sum_empty, ← hneg, lukStepArea_neg_one]
  · set m := (ℓ.steps j).toNat
    have hm : ℓ.steps j = (m : ℤ) := by omega
    have hsucc := ℓ.prefixHeight_succ_of_nonneg j.2 hm
    have hsub := ℓ.prefixHeight_le_sub (j.1 + 1)
    rw [hm, ← sum_range_add_eq_lukStepArea m (ℓ.prefixHeight j.1)]
    symm
    refine Finset.sum_bij
      (fun r hr ↦ ⟨j.1 + ℓ.prefixHeight j.1 + r, by
        have hrlt := Finset.mem_range.mp hr
        omega⟩)
      (fun r hr ↦ by
        have hrlt := Finset.mem_range.mp hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hp_eq]
        exact (lukToPF_apply_eq_iff ℓ _ j).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
      (fun r₁ _ r₂ _ heq ↦ by
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega)
      (fun i hi ↦ by
        have hij : (lukToPF ℓ).1 i = j := hp_eq ▸ (Finset.mem_filter.mp hi).2
        obtain ⟨hlo, hhi⟩ := (lukToPF_apply_eq_iff ℓ i j).mp hij
        refine ⟨i.1 - (j.1 + ℓ.prefixHeight j.1), Finset.mem_range.mpr (by omega), ?_⟩
        ext
        dsimp
        omega)
      (fun r hr ↦ by
        have hrlt := Finset.mem_range.mp hr
        exact (carDisplacement_of_monotone_add p j r
          (show j.1 + ℓ.prefixHeight j.1 + r < n by omega)
          (show ℓ.prefixHeight j.1 + r ≤ ℓ.prefixHeight (j.1 + 1) by omega)).symm)

/-- For any non-decreasing parking function `p`, its maximum displacement equals the height of the
corresponding Łukasiewicz path `pfToLuk p.toParkingFunction`. -/
theorem maxDisplacement_eq_height_pfToLuk {n : ℕ} (p : NonDecreasingParkingFunction n) :
    maxDisplacement p.2.1 = lukHeight (pfToLuk p.toParkingFunction) := by
  let ℓ := pfToLuk p.toParkingFunction
  change maxDisplacement p.2.1 = lukHeight ℓ
  have hp_eq : p.1 = (lukToPF ℓ).1 := congrArg Subtype.val (lukToPF_pfToLuk p).symm
  refine le_antisymm ?_ ?_
  · refine (maxDisplacement_le_iff p.2.1).mpr fun i ↦ ?_
    let j := p.1 i
    have hij : (lukToPF ℓ).1 i = j := hp_eq ▸ rfl
    obtain ⟨_, hhi⟩ := (lukToPF_apply_eq_iff ℓ i j).mp hij
    have hle_ht := prefixHeight_le_lukHeight ℓ (j.1 + 1)
    rw [carDisplacement_of_monotone p.2.1 p.2.2 i]
    change i.1 - j.1 ≤ lukHeight ℓ
    omega
  · rcases Nat.eq_zero_or_pos (lukHeight ℓ) with hh0 | hhpos
    · rw [hh0]
      exact Nat.zero_le _
    · have hn : 0 < n := by
        have hlen := lukHeight_le_length ℓ
        omega
      obtain ⟨j, hj_nonneg, hj_ht⟩ := exists_step_nonneg_and_prefixHeight_succ_eq_lukHeight hn ℓ
      have hsub := ℓ.prefixHeight_le_sub (j.1 + 1)
      have hsucc := ℓ.intCast_prefixHeight_succ j.2
      change (ℓ.prefixHeight (j.1 + 1) : ℤ) = (ℓ.prefixHeight j.1 : ℤ) + ℓ.steps j at hsucc
      let r := ℓ.prefixHeight (j.1 + 1) - ℓ.prefixHeight j.1
      have hr : j.1 + ℓ.prefixHeight j.1 + r < n := by dsimp [r]; omega
      have hr_le : ℓ.prefixHeight j.1 + r ≤ ℓ.prefixHeight (j.1 + 1) := by dsimp [r]; omega
      have hdisp : carDisplacement p.2.1 ⟨j.1 + ℓ.prefixHeight j.1 + r, hr⟩ = lukHeight ℓ := by
        rw [carDisplacement_of_monotone_add p j r hr hr_le]
        change ℓ.prefixHeight j.1 + r = lukHeight ℓ
        rw [← hj_ht]
        dsimp [r]
        omega
      rw [← hdisp]
      exact carDisplacement_le_maxDisplacement p.2.1 _

/-- Composing `incPFEquivLuk n` with `LukasiewiczPath.equivDyckWord n` sends a non-decreasing
parking function `p` to the `(U, D)`-Dyck word `U^{q_0} D U^{q_1} D ⋯ U^{q_{n-1}} D`, where
`q_i = prefCount p.1 i`. -/
theorem equivDyckWord_incPFEquivLuk_toList {n : ℕ} (p : NonDecreasingParkingFunction n) :
    (LukasiewiczPath.equivDyckWord n (incPFEquivLuk n p)).1.toList =
      (List.finRange n).flatMap
        fun i ↦ List.replicate (prefCount p.1 i) DyckStep.U ++ [DyckStep.D] := by
  change
    ((List.ofFn fun i : Fin n ↦ (((incPFEquivLuk n p).steps i) + 1).toNat).map
        fun k ↦ List.replicate k DyckStep.U ++ [DyckStep.D]).flatten =
      (List.finRange n).flatMap
        fun i ↦ List.replicate (prefCount p.1 i) DyckStep.U ++ [DyckStep.D]
  rw [List.ofFn_eq_map, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun i _ ↦ ?_
  simp [Function.comp_apply]

/-- For every parking function `p`, the height of `pfToLuk p` is bounded above by the maximum
displacement of `p`. -/
theorem height_pfToLuk_le_maxDisplacement {n : ℕ} (p : ParkingFunction n) :
    lukHeight (pfToLuk p) ≤ maxDisplacement p.2 := by
  refine (lukHeight_le_iff (pfToLuk p) _).mpr fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · let S := Finset.univ.filter fun i : Fin n ↦ (p.1 i : ℕ) < k
    have hScard : S.card = (pfToLuk p).prefixHeight k + k :=
      (prefixHeight_pfToLuk_add_eq p hk).symm
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let T := S.image (parkingOutcome p.2)
    have hTne : T.Nonempty := hSne.image _
    have hTcard : T.card = (pfToLuk p).prefixHeight k + k := by
      rw [Finset.card_image_of_injective S (parkingOutcome p.2).injective, hScard]
    let m := T.max' hTne
    have hTsub : T ⊆ Finset.Iic m := fun v hv ↦ Finset.mem_Iic.mpr (Finset.le_max' T v hv)
    have hm_bound : T.card ≤ m.1 + 1 := by
      have hle := Finset.card_le_card hTsub
      rwa [Fin.card_Iic] at hle
    obtain ⟨i, hiS, him⟩ := Finset.mem_image.mp (Finset.max'_mem T hTne)
    have hpi : (p.1 i : ℕ) < k := (Finset.mem_filter.mp hiS).2
    have hdisp : (pfToLuk p).prefixHeight k ≤ carDisplacement p.2 i := by
      rw [carDisplacement_def, him]
      omega
    exact hdisp.trans (carDisplacement_le_maxDisplacement p.2 i)

/-- Theorem 2.1: `pfToLuk` restricts to a bijection from
`NonDecreasingParkingFunction n` to `LukasiewiczPath n` mapping total displacement to path area
and maximum displacement to path height. -/
theorem thm_bij_pf_luk (n : ℕ) :
    Function.Bijective (fun p : NonDecreasingParkingFunction n ↦ pfToLuk p.toParkingFunction) ∧
      (∀ p : NonDecreasingParkingFunction n,
        totalDisplacement p.2.1 = lukArea (pfToLuk p.toParkingFunction)) ∧
      (∀ p : NonDecreasingParkingFunction n,
        maxDisplacement p.2.1 = lukHeight (pfToLuk p.toParkingFunction)) :=
  ⟨pfToLuk_inc_bijective n, totalDisplacement_eq_area_pfToLuk_of_monotone,
    maxDisplacement_eq_height_pfToLuk⟩

end

end Papers.arxiv_2403_17438
