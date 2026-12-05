module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.SequentialOutcome
public import PaperLib.Combinatorics.ParkingFunction.UnitInterval

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sequential Parking Process, Outcomes, and Displacement Statistics

This module formalizes the Section 1.1 preliminaries of Selig and Zhu (`arXiv:2403.17438`) on top
of the canonical `Combinatorics` parking-function API (`Combinatorics.parkSpot?`,
`Combinatorics.parkPrefix`, `Combinatorics.parkCar?`, `Combinatorics.classicalOutcome`,
`Combinatorics.parkingOutcome`, `Combinatorics.carDisplacement`, `Combinatorics.totalDisplacement`,
`Combinatorics.parkingOutcome_of_monotone`, `Combinatorics.parkingOutcome_apply_of_monotone`,
`Combinatorics.carDisplacement_of_monotone`,
`Combinatorics.sum_coe_add_totalDisplacement_eq_choose_two`, and
`Combinatorics.totalDisplacement_eq_sum_sub`).

Conventions: cars and parking spots in `{1, …, n}` are indexed zero-based in `Fin n`, so a
1-indexed preference tuple `(p₁, …, pₙ) ∈ [n]ⁿ` corresponds to `p : Fin n → Fin n` via
`pᵢ = (p i : ℕ) + 1`.

## Main declarations

* **Canonical subtype carriers**:
  `Papers.arxiv_2403_17438.ParkingFunction`,
  `Papers.arxiv_2403_17438.NonDecreasingParkingFunction`,
  `Papers.arxiv_2403_17438.NonDecreasingParkingFunction.toParkingFunction`,
  `Papers.arxiv_2403_17438.NonDecreasingParkingFunction.toParkingFunction_coe`.
* **Characterizations (`pro:pf_char`)**:
  `Papers.arxiv_2403_17438.isParkingFunction_of_monotone_iff`,
  `Papers.arxiv_2403_17438.parkCar?_isSome_iff_isParkingFunction`,
  `Papers.arxiv_2403_17438.classicalOutcome_isSome_iff_isParkingFunction`,
  `Papers.arxiv_2403_17438.tfae_parkingFunction`.
* **Parking outcomes and monotonicity (`def:spotSeq`, `fact:inc_pf_inc_outcome`)**:
  `Papers.arxiv_2403_17438.parkingOutcome_eq_of_parkCar?_eq_some`,
  `Papers.arxiv_2403_17438.parkingOutcome_lt_of_lt_of_le`,
  `Papers.arxiv_2403_17438.parkingOutcome_of_nonDecreasing`,
  `Papers.arxiv_2403_17438.parkingOutcome_of_nonDecreasing_apply`,
  `Papers.arxiv_2403_17438.carDisplacement_of_nonDecreasing`.
* **Displacement identities and maximum displacement (`def:displacement`, `thm:surj_PF_luk`)**:
  `Papers.arxiv_2403_17438.totalDisplacement_add_sum_eq`,
  `Papers.arxiv_2403_17438.totalDisplacement_add_sum_succ_eq`,
  `Papers.arxiv_2403_17438.totalDisplacement_comp_equiv`,
  `Papers.arxiv_2403_17438.maxDisplacement`,
  `Papers.arxiv_2403_17438.maxDisplacement_def`,
  `Papers.arxiv_2403_17438.maxDisplacement_eq_sup'`,
  `Papers.arxiv_2403_17438.carDisplacement_le_maxDisplacement`,
  `Papers.arxiv_2403_17438.maxDisplacement_le_iff`,
  `Papers.arxiv_2403_17438.exists_carDisplacement_eq_maxDisplacement`.
* **Worked example on `Fin 5` (`exa:PF_outcome`)**:
  `Papers.arxiv_2403_17438.example1Pref`,
  `Papers.arxiv_2403_17438.example1Pref_def`,
  `Papers.arxiv_2403_17438.isParkingFunction_example1Pref`,
  `Papers.arxiv_2403_17438.parkingOutcome_example1Pref_apply`,
  `Papers.arxiv_2403_17438.carDisplacement_example1Pref_apply`,
  `Papers.arxiv_2403_17438.totalDisplacement_example1Pref`,
  `Papers.arxiv_2403_17438.maxDisplacement_example1Pref`.

## Source correspondence

* : `Combinatorics.parkSpot?`, `Combinatorics.parkPrefix`,
  `Combinatorics.parkCar?`, `Combinatorics.classicalOutcome`, `ParkingFunction`,
  `NonDecreasingParkingFunction`.
* : `Combinatorics.parkingOutcome`, `Combinatorics.le_parkingOutcome`,
  `parkingOutcome_eq_of_parkCar?_eq_some`.
* : `Combinatorics.carDisplacement`, `Combinatorics.totalDisplacement`,
  `maxDisplacement`.
* : `example1Pref`, `example1Pref_def`,
  `isParkingFunction_example1Pref`, `parkingOutcome_example1Pref_apply`,
  `carDisplacement_example1Pref_apply`, `totalDisplacement_example1Pref`,
  `maxDisplacement_example1Pref`.
* : `parkCar?_isSome_iff_isParkingFunction`,
  `classicalOutcome_isSome_iff_isParkingFunction`, `tfae_parkingFunction`.
* : `parkingOutcome_lt_of_lt_of_le`,
  `parkingOutcome_of_nonDecreasing`, `parkingOutcome_of_nonDecreasing_apply`,
  `carDisplacement_of_nonDecreasing`.
*  (permutation invariance of total displacement):
  `Combinatorics.sum_coe_add_totalDisplacement_eq_choose_two`,
  `Combinatorics.totalDisplacement_eq_sum_sub`, `totalDisplacement_add_sum_eq`,
  `totalDisplacement_add_sum_succ_eq`, `totalDisplacement_comp_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_17438

open Combinatorics Finset

/-! ### 1. Canonical Subtype Carriers -/

/-- The type of parking functions of length `n`. -/
abbrev ParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsParkingFunction p }

/-- The type of non-decreasing (weakly increasing) parking functions of length `n`. -/
abbrev NonDecreasingParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsParkingFunction p ∧ Monotone p }

/-- Forgetful inclusion from non-decreasing parking functions to general parking functions. -/
def NonDecreasingParkingFunction.toParkingFunction {n : ℕ}
    (p : NonDecreasingParkingFunction n) : ParkingFunction n :=
  ⟨p.1, p.2.1⟩

/-- Coercing `p.toParkingFunction` to `Fin n → Fin n` recovers `p.1`. -/
@[simp, grind =]
theorem NonDecreasingParkingFunction.toParkingFunction_coe {n : ℕ}
    (p : NonDecreasingParkingFunction n) :
    (p.toParkingFunction : Fin n → Fin n) = p.1 := by
  rfl

/-! ### 2. Characterizations of Parking Functions (`pro:pf_char`) -/

/-- A monotone preference vector `p : Fin n → Fin n` is a parking function if and only if
`p i ≤ i` for every `i : Fin n`. -/
theorem isParkingFunction_of_monotone_iff {n : ℕ} {p : Fin n → Fin n} (hmono : Monotone p) :
    IsParkingFunction p ↔ ∀ i : Fin n, p i ≤ i := by
  rw [isParkingFunction_iff_comp_sort_le, Tuple.sort_eq_refl_iff_monotone.mpr hmono]
  rfl

/-- Every car succeeds in parking under `Combinatorics.parkCar?` if and only if `p` is a
parking function. -/
theorem parkCar?_isSome_iff_isParkingFunction {n : ℕ} (p : Fin n → Fin n) :
    (∀ i : Fin n, (parkCar? p i).isSome) ↔ IsParkingFunction p := by
  rw [← parkPrefix_isSome_iff_isParkingFunction p, parkPrefix_isSome_iff_forall p le_rfl]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i i.isLt⟩

/-- Every car succeeds in parking under `Combinatorics.classicalOutcome` if and only if `p` is a
parking function. -/
theorem classicalOutcome_isSome_iff_isParkingFunction {n : ℕ} (p : Fin n → Fin n) :
    (∀ i : Fin n, (classicalOutcome p i).isSome) ↔ IsParkingFunction p :=
  forall_classicalOutcome_isSome_iff_isParkingFunction p

/-- Three-way equivalence (`pro:pf_char`) between sequential parking (`parkCar?`), the
non-decreasing rearrangement bound (`∀ i, p (Tuple.sort p i) ≤ i`), and `IsParkingFunction p`. -/
theorem tfae_parkingFunction {n : ℕ} (p : Fin n → Fin n) :
    List.TFAE [∀ i : Fin n, (parkCar? p i).isSome,
      ∀ i : Fin n, p (Tuple.sort p i) ≤ i, IsParkingFunction p] := by
  tfae_have 1 ↔ 3 := parkCar?_isSome_iff_isParkingFunction p
  tfae_have 3 ↔ 2 := isParkingFunction_iff_comp_sort_le p
  tfae_finish

/-! ### 3. Parking Outcomes and Monotonicity (`def:spotSeq`, `fact:inc_pf_inc_outcome`) -/

/-- If car `i` parks at spot `s` under `parkCar? p i`, then `parkingOutcome hp i = s`. -/
theorem parkingOutcome_eq_of_parkCar?_eq_some {n : ℕ} {p : Fin n → Fin n}
    (hp : IsParkingFunction p) {i s : Fin n} (h : parkCar? p i = some s) :
    parkingOutcome hp i = s :=
  Option.some.inj ((parkCar?_eq_some_parkingOutcome hp i).symm.trans h)

/-- If car `i` arrives strictly before car `j` and prefers a spot weakly before `p j`, then
`parkingOutcome hp i < parkingOutcome hp j`. -/
theorem parkingOutcome_lt_of_lt_of_le {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p)
    {i j : Fin n} (hij : i < j) (hpij : p i ≤ p j) :
    parkingOutcome hp i < parkingOutcome hp j := by
  by_contra hnot
  have hne : parkingOutcome hp i ≠ parkingOutcome hp j :=
    (parkingOutcome hp).injective.ne hij.ne
  have hj_lt_i : parkingOutcome hp j < parkingOutcome hp i :=
    lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hj_lt : j < i := by
    simpa only [Equiv.symm_apply_apply] using
      parkingOutcome_symm_lt_of_lt hp (hpij.trans (le_parkingOutcome hp j)) hj_lt_i
  exact not_lt_of_gt hj_lt hij

/-- Fact 1.1 (`fact:inc_pf_inc_outcome`): every non-decreasing parking function has the identity
parking outcome `Equiv.refl (Fin n)`. -/
theorem parkingOutcome_of_nonDecreasing {n : ℕ} (p : NonDecreasingParkingFunction n) :
    parkingOutcome p.2.1 = Equiv.refl (Fin n) :=
  Combinatorics.parkingOutcome_of_monotone p.2.1 p.2.2

/-- Pointwise form of Fact 1.1 (`fact:inc_pf_inc_outcome`): for any non-decreasing parking function
`p`, car `i` parks at spot `i`. -/
@[simp, grind =]
theorem parkingOutcome_of_nonDecreasing_apply {n : ℕ} (p : NonDecreasingParkingFunction n)
    (i : Fin n) :
    parkingOutcome p.2.1 i = i :=
  Combinatorics.parkingOutcome_apply_of_monotone p.2.1 p.2.2 i

/-- Displacement of car `i` under a non-decreasing parking function `p` is `(i : ℕ) - (p.1 i : ℕ)`.
-/
theorem carDisplacement_of_nonDecreasing {n : ℕ} (p : NonDecreasingParkingFunction n)
    (i : Fin n) :
    carDisplacement p.2.1 i = (i : ℕ) - (p.1 i : ℕ) :=
  Combinatorics.carDisplacement_of_monotone p.2.1 p.2.2 i

/-! ### 4. Displacement Identities and Maximum Displacement (`def:displacement`,
  `thm:surj_PF_luk`) -/

/-- Zero-indexed total displacement conservation identity:
`totalDisplacement hp + ∑ i, (p i : ℕ) = n * (n - 1) / 2`. -/
theorem totalDisplacement_add_sum_eq {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p) :
    totalDisplacement hp + ∑ i : Fin n, (p i : ℕ) = n * (n - 1) / 2 := by
  rw [add_comm, sum_coe_add_totalDisplacement_eq_choose_two hp, Nat.choose_two_right]

/-- One-indexed total displacement conservation identity:
`totalDisplacement hp + ∑ i, ((p i : ℕ) + 1) = n * (n + 1) / 2`. -/
theorem totalDisplacement_add_sum_succ_eq {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p) :
    totalDisplacement hp + ∑ i : Fin n, ((p i : ℕ) + 1) = n * (n + 1) / 2 := by
  have hsum := sum_coe_add_totalDisplacement_eq_choose_two hp
  have hchoose : n.choose 2 + n = n * (n + 1) / 2 := by
    have h := Nat.choose_succ_succ n 1
    rw [Nat.choose_one_right, Nat.choose_two_right (n + 1), Nat.add_sub_cancel,
      Nat.mul_comm (n + 1) n] at h
    change n * (n + 1) / 2 = n + n.choose 2 at h
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  omega

/-- Permuting car preferences leaves the total displacement invariant. -/
@[simp, grind =]
theorem totalDisplacement_comp_equiv {n : ℕ} (p : Fin n → Fin n) (hp : IsParkingFunction p)
    (σ : Equiv.Perm (Fin n)) :
    totalDisplacement ((isParkingFunction_comp_equiv p σ).mpr hp) = totalDisplacement hp := by
  rw [totalDisplacement_eq_sum_sub, totalDisplacement_eq_sum_sub]
  simp only [Function.comp_apply, Equiv.sum_comp σ fun k : Fin n ↦ (p k : ℕ)]

/-- The maximum displacement among all cars in a parking function `p`. -/
noncomputable def maxDisplacement {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p) : ℕ :=
  Finset.univ.sup (carDisplacement hp)

/-- Definitional unfolding of `maxDisplacement`. -/
theorem maxDisplacement_def {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p) :
    maxDisplacement hp = Finset.univ.sup (carDisplacement hp) := by
  rfl

/-- For positive `n`, `maxDisplacement hp` agrees with `Finset.univ.sup'`. -/
theorem maxDisplacement_eq_sup' {n : ℕ} (hn : 0 < n) {p : Fin n → Fin n}
    (hp : IsParkingFunction p) :
    maxDisplacement hp =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (carDisplacement hp) := by
  rw [maxDisplacement_def]
  exact (Finset.sup'_eq_sup (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (carDisplacement hp)).symm

/-- Every car's displacement is bounded above by `maxDisplacement hp`. -/
theorem carDisplacement_le_maxDisplacement {n : ℕ} {p : Fin n → Fin n}
    (hp : IsParkingFunction p) (i : Fin n) :
    carDisplacement hp i ≤ maxDisplacement hp := by
  rw [maxDisplacement_def]
  exact Finset.le_sup (f := carDisplacement hp) (Finset.mem_univ i)

/-- `maxDisplacement hp` is bounded above by `k` if and only if every car's displacement is
`≤ k`. -/
@[simp, grind =]
theorem maxDisplacement_le_iff {n : ℕ} {p : Fin n → Fin n} (hp : IsParkingFunction p) {k : ℕ} :
    maxDisplacement hp ≤ k ↔ ∀ i : Fin n, carDisplacement hp i ≤ k := by
  rw [maxDisplacement_def, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- For positive `n`, some car achieves `maxDisplacement hp`. -/
theorem exists_carDisplacement_eq_maxDisplacement {n : ℕ} (hn : 0 < n)
    {p : Fin n → Fin n} (hp : IsParkingFunction p) :
    ∃ i : Fin n, carDisplacement hp i = maxDisplacement hp := by
  rw [maxDisplacement_eq_sup' hn hp]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (carDisplacement hp)
  exact ⟨i, hi.symm⟩

/-! ### 5. Worked Example on `Fin 5` (`exa:PF_outcome`) -/

/-- Zero-indexed preference vector `![1, 0, 3, 3, 0]` for the 1-indexed parking preference
`p = (2, 1, 4, 4, 1)` of length `5`. -/
@[expose] def example1Pref : Fin 5 → Fin 5 :=
  ![1, 0, 3, 3, 0]

/-- Definitional unfolding of `example1Pref`. -/
theorem example1Pref_def : example1Pref = ![1, 0, 3, 3, 0] :=
  rfl

/-- Verification that `![1, 0, 3, 3, 0]` is a parking function. -/
theorem isParkingFunction_example1Pref : IsParkingFunction example1Pref := by
  decide

/-- Pointwise evaluation of the parking outcome for `example1Pref`: `(1, 0, 3, 4, 2)`
(1-indexed `(2, 1, 4, 5, 3)`). -/
@[simp, grind =]
theorem parkingOutcome_example1Pref_apply (i : Fin 5) :
    parkingOutcome isParkingFunction_example1Pref i =
      (![1, 0, 3, 4, 2] : Fin 5 → Fin 5) i := by
  fin_cases i <;>
    exact parkingOutcome_eq_of_parkCar?_eq_some isParkingFunction_example1Pref (by decide)

/-- Pointwise evaluation of the car displacement vector for `example1Pref`: `(0, 0, 0, 1, 2)`. -/
@[simp, grind =]
theorem carDisplacement_example1Pref_apply (i : Fin 5) :
    carDisplacement isParkingFunction_example1Pref i = (![0, 0, 0, 1, 2] : Fin 5 → ℕ) i := by
  rw [carDisplacement_def, parkingOutcome_example1Pref_apply]
  fin_cases i <;> decide

/-- Verification that the total displacement of `example1Pref` is `3`. -/
theorem totalDisplacement_example1Pref :
    totalDisplacement isParkingFunction_example1Pref = 3 := by
  rw [totalDisplacement_def]
  simp only [carDisplacement_example1Pref_apply]
  decide

/-- Verification that the maximum displacement of `example1Pref` is `2`. -/
theorem maxDisplacement_example1Pref :
    maxDisplacement isParkingFunction_example1Pref = 2 := by
  rw [maxDisplacement_def, Finset.sup_congr rfl fun i _ ↦ carDisplacement_example1Pref_apply i]
  decide

end Papers.arxiv_2403_17438
