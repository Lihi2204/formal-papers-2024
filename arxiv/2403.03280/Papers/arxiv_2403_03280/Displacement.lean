module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Colmenarejo, Aleyah Dawkins, Jennifer
   Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner,
   "On the Lucky and Displacement Statistics of Stirling Permutations", arXiv:2403.03280,
   https://arxiv.org/abs/2403.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2403_03280.Basic
public import Papers.arxiv_2403_03280.ExtremelyLucky

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Displacement Statistic and Displacement Compositions of Stirling Permutations

This module formalizes Section 5 of Colmenarejo, Dawkins, Elder, Harris, Harry, Kara, Smith, and
Tenner, *On the Lucky and Displacement Statistics of Stirling Permutations* (`arXiv:2403.03280`).

For a Stirling permutation `w : Combinatorics.StirlingPermutation n`, we define the individual
car displacements `stirlingCarDisplacement w i`, total displacement `stirlingTotalDisplacement w`,
and the displacement composition vector `dispVec w : Fin (2 * n) → ℕ`. We prove permutation
invariance of total displacement (`stirlingTotalDisplacement_comp_equiv`), the constant total
displacement identity `stirlingTotalDisplacement w = n ^ 2` (`stirlingTotalDisplacement_eq_sq`),
and the bounds on the numbers of zero and nonzero entries in `dispVec w`
(`card_dispVec_eq_zero_bounds` and `card_dispVec_ne_zero_bounds`).

For extremely lucky Stirling permutations, we index the `n` unlucky cars in increasing order via
`unluckyCar w hw : Fin n → Fin (2 * n)` and prove that the `i`-th unlucky car prefers spot
`Fin.rev i` (`w_unluckyCar_eq_rev`), parks in spot `n + i` (`parkingOutcome_unluckyCar`), and has
displacement `2 * i + 1` (`dispVec_unluckyCar`). We deduce that `dispVec` is injective on extremely
lucky Stirling permutations (`eq_of_isExtremelyLucky_of_dispVec_eq` and
`dispVec_injOn_isExtremelyLucky`), prove the concrete examples from Section 5 (`w₁₁₂₄₄₂₃₃`,
`w₁₁₃₃₂₂`, `w₃₃₁₁₂₂`, and `w₁₄₅₅₄₂₃₃₂₁`), and establish the bijection and Catalan enumeration for
Stirling permutations whose displacement composition has `n` nonzero entries
(`equiv_extremelyLucky_of_card_dispVec_ne_zero_eq`, `card_dispVec_ne_zero_eq_catalan`).

## Main declarations

* `Papers.arxiv_2403_03280.stirlingCarDisplacement`,
  `Papers.arxiv_2403_03280.stirlingTotalDisplacement`,
  `Papers.arxiv_2403_03280.stirlingTotalDisplacement_comp_equiv`,
  `Papers.arxiv_2403_03280.stirlingTotalDisplacement_eq_sq`:
  individual and total displacement for Stirling permutations, permutation invariance, and `n ^ 2`
  total displacement.
* `Papers.arxiv_2403_03280.dispVec`, `Papers.arxiv_2403_03280.dispVec_eq_zero_iff`,
  `Papers.arxiv_2403_03280.dispVec_zero_eq_zero`, `Papers.arxiv_2403_03280.sum_dispVec`,
  `Papers.arxiv_2403_03280.card_dispVec_eq_zero_bounds`,
  `Papers.arxiv_2403_03280.card_dispVec_ne_zero_bounds`:
  displacement composition vector and entry bounds.
* `Papers.arxiv_2403_03280.unluckyCar`, `Papers.arxiv_2403_03280.w_unluckyCar_eq_rev`,
  `Papers.arxiv_2403_03280.parkingOutcome_unluckyCar`,
  `Papers.arxiv_2403_03280.dispVec_unluckyCar`:
  unlucky car preferences, parking outcomes, and displacements in extremely lucky permutations.
* `Papers.arxiv_2403_03280.isExtremelyLucky_of_dispVec_eq`,
  `Papers.arxiv_2403_03280.eq_of_isExtremelyLucky_of_dispVec_eq`,
  `Papers.arxiv_2403_03280.dispVec_injOn_isExtremelyLucky`,
  `Papers.arxiv_2403_03280.equiv_extremelyLucky_of_card_dispVec_ne_zero_eq`,
  `Papers.arxiv_2403_03280.card_dispVec_ne_zero_eq_card_extremelyLucky`,
  `Papers.arxiv_2403_03280.card_dispVec_ne_zero_eq_catalan`,
  `Papers.arxiv_2403_03280.card_image_dispVec_isExtremelyLucky`:
  injectivity of `dispVec` on extremely lucky Stirling permutations and Catalan enumeration.
* `Papers.arxiv_2403_03280.w₁₁₂₄₄₂₃₃`, `Papers.arxiv_2403_03280.w₁₁₃₃₂₂`,
  `Papers.arxiv_2403_03280.w₃₃₁₁₂₂`, `Papers.arxiv_2403_03280.w₁₄₅₅₄₂₃₃₂₁`:
  concrete displacement composition examples and non-uniqueness witnesses.

## Source correspondence

* `main.tex`, Section 5 (`sec:displacement`):
  - `def:displacement`, `lem:constant displacement`, `cor:displacement`:
    `stirlingCarDisplacement`, `stirlingTotalDisplacement`, `stirlingTotalDisplacement_comp_equiv`,
    `stirlingTotalDisplacement_eq_sq`.
  - Displacement composition and `cor:bounds for m_D`:
    `dispVec`, `dispVec_eq_zero_iff`, `dispVec_zero_eq_zero`, `sum_dispVec`,
    `card_dispVec_eq_zero_bounds`, `card_dispVec_ne_zero_bounds`, `w₁₁₂₄₄₂₃₃`,
    `w₁₁₃₃₂₂`, `w₃₃₁₁₂₂`.
  - `lem:unlucky preference and displacement`:
    `unluckyCar`, `w_unluckyCar_eq_rev`, `parkingOutcome_unluckyCar`, `dispVec_unluckyCar`.
  - `thm:displacement_implies_unique`, `cor:displace_num`:
    `isExtremelyLucky_of_dispVec_eq`, `eq_of_isExtremelyLucky_of_dispVec_eq`,
    `dispVec_injOn_isExtremelyLucky`, `w₁₄₅₅₄₂₃₃₂₁`,
    `equiv_extremelyLucky_of_card_dispVec_ne_zero_eq`,
    `card_dispVec_ne_zero_eq_card_extremelyLucky`, `card_dispVec_ne_zero_eq_catalan`,
    `card_image_dispVec_isExtremelyLucky`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03280

open Combinatorics

/-! ### Displacement and total displacement of Stirling permutations -/

section Displacement

/-- The displacement of car `i` in the greedy parking simulation of a Stirling permutation `w`. -/
@[expose] noncomputable def stirlingCarDisplacement {n : ℕ} (w : StirlingPermutation n)
    (i : Fin (2 * n)) : ℕ :=
  carDisplacement w.isParkingFunction_toParking i

/-- Definitional unfolding of `stirlingCarDisplacement`. -/
theorem stirlingCarDisplacement_def {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    stirlingCarDisplacement w i = carDisplacement w.isParkingFunction_toParking i :=
  rfl

/-- The total displacement of a Stirling permutation `w`. -/
@[expose] noncomputable def stirlingTotalDisplacement {n : ℕ} (w : StirlingPermutation n) : ℕ :=
  totalDisplacement w.isParkingFunction_toParking

/-- Definitional unfolding of `stirlingTotalDisplacement`. -/
theorem stirlingTotalDisplacement_def {n : ℕ} (w : StirlingPermutation n) :
    stirlingTotalDisplacement w = totalDisplacement w.isParkingFunction_toParking :=
  rfl

/-- The total displacement of `w` is the sum of the individual car displacements. -/
theorem stirlingTotalDisplacement_eq_sum {n : ℕ} (w : StirlingPermutation n) :
    stirlingTotalDisplacement w = ∑ i : Fin (2 * n), stirlingCarDisplacement w i :=
  totalDisplacement_def w.isParkingFunction_toParking

/-- Total displacement is invariant under permuting the entries of `w.toParking`. -/
theorem stirlingTotalDisplacement_comp_equiv {n : ℕ} (w : StirlingPermutation n)
    (σ : Equiv.Perm (Fin (2 * n))) :
    totalDisplacement
        ((isParkingFunction_comp_equiv w.toParking σ).mpr w.isParkingFunction_toParking) =
      stirlingTotalDisplacement w :=
  totalDisplacement_comp_equiv w.isParkingFunction_toParking σ

/-- Every Stirling permutation of order `n` has total displacement `n ^ 2`. -/
theorem stirlingTotalDisplacement_eq_sq {n : ℕ} (w : StirlingPermutation n) :
    stirlingTotalDisplacement w = n ^ 2 :=
  totalDisplacement_toParking w

/-- The displacement composition vector `i ↦ stirlingCarDisplacement w i` of a Stirling
permutation `w`. -/
@[expose] noncomputable def dispVec {n : ℕ} (w : StirlingPermutation n) : Fin (2 * n) → ℕ :=
  fun i ↦ stirlingCarDisplacement w i

/-- Definitional unfolding of `dispVec`. -/
theorem dispVec_def {n : ℕ} (w : StirlingPermutation n) :
    dispVec w = fun i ↦ stirlingCarDisplacement w i :=
  rfl

/-- Pointwise evaluation of `dispVec`. -/
@[simp, grind =]
theorem dispVec_apply {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    dispVec w i = stirlingCarDisplacement w i :=
  rfl

/-- Car `i` has zero displacement if and only if it belongs to `luckySet w`. -/
theorem dispVec_eq_zero_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    dispVec w i = 0 ↔ i ∈ luckySet w := by
  rw [dispVec_apply, stirlingCarDisplacement_def, mem_luckySet, isLuckyCar_iff]

/-- Car `i` has positive displacement if and only if it is unlucky. -/
theorem dispVec_pos_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    0 < dispVec w i ↔ i ∉ luckySet w := by
  rw [Nat.pos_iff_ne_zero, ne_eq, dispVec_eq_zero_iff]

/-- Car `0` always has displacement `0` when `0 < n`. -/
theorem dispVec_zero_eq_zero {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    dispVec w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = 0 :=
  (dispVec_eq_zero_iff w _).mpr (zero_mem_luckySet hn w)

/-- The entries of `dispVec w` sum to `n ^ 2`. -/
theorem sum_dispVec {n : ℕ} (w : StirlingPermutation n) :
    ∑ i : Fin (2 * n), dispVec w i = n ^ 2 := by
  simpa [dispVec_apply, ← stirlingTotalDisplacement_eq_sum] using
    stirlingTotalDisplacement_eq_sq w

/-- For `0 < n`, the number of zero entries in `dispVec w` lies in `[1, n]`. -/
theorem card_dispVec_eq_zero_bounds {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    1 ≤ (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0).card ∧
      (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0).card ≤ n := by
  have hfilt : (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0) = luckySet w := by
    ext i
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), dispVec_eq_zero_iff]
  rw [hfilt, ← lucky_def]
  exact ⟨lucky_pos hn w, lucky_le_n w⟩

/-- For `0 < n`, the number of nonzero entries in `dispVec w` lies in `[n, 2 * n - 1]`. -/
theorem card_dispVec_ne_zero_bounds {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    n ≤ (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card ∧
      (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card ≤ 2 * n - 1 := by
  have hsum :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0).card +
        (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card = 2 * n := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n)))) (p := fun i ↦ dispVec w i = 0)
  have hz := card_dispVec_eq_zero_bounds hn w
  omega

end Displacement

/-! ### Unlucky cars in extremely lucky Stirling permutations -/

section ExtremelyLuckyDisplacement

private theorem image_luckySet_eq_univ_of_isExtremelyLucky {n : ℕ} {w : StirlingPermutation n}
    (hw : IsExtremelyLucky w) :
    (luckySet w).image w = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (injOn_of_mem_luckySet w), ← lucky_def, hw, Fintype.card_fin]

private theorem firstPos_mem_luckySet_of_isExtremelyLucky {n : ℕ} {w : StirlingPermutation n}
    (hw : IsExtremelyLucky w) (v : Fin n) :
    w.firstPos v ∈ luckySet w := by
  have hv : v ∈ (luckySet w).image w := by
    rw [image_luckySet_eq_univ_of_isExtremelyLucky hw]
    exact Finset.mem_univ v
  rcases Finset.mem_image.mp hv with ⟨i, hi, hwi⟩
  have hfirst : w.IsFirstOcc i := isFirstOcc_of_mem_luckySet hi
  rw [StirlingPermutation.isFirstOcc_iff, hwi] at hfirst
  rwa [← hfirst]

private theorem mem_luckySet_iff_isFirstOcc_of_isExtremelyLucky {n : ℕ}
    {w : StirlingPermutation n} (hw : IsExtremelyLucky w) (i : Fin (2 * n)) :
    i ∈ luckySet w ↔ w.IsFirstOcc i :=
  ⟨isFirstOcc_of_mem_luckySet, fun h ↦ by
    rw [(w.isFirstOcc_iff i).mp h]
    exact firstPos_mem_luckySet_of_isExtremelyLucky hw (w i)⟩

private theorem not_mem_luckySet_iff_isSecondOcc_of_isExtremelyLucky {n : ℕ}
    {w : StirlingPermutation n} (hw : IsExtremelyLucky w) (i : Fin (2 * n)) :
    i ∉ luckySet w ↔ w.IsSecondOcc i := by
  rw [mem_luckySet_iff_isFirstOcc_of_isExtremelyLucky hw, w.not_isFirstOcc_iff]

private theorem parkingOutcome_firstPos_of_isExtremelyLucky {n : ℕ} {w : StirlingPermutation n}
    (hw : IsExtremelyLucky w) (v : Fin n) :
    parkingOutcome w.isParkingFunction_toParking (w.firstPos v) =
      Fin.castLE (Nat.le_mul_of_pos_left n Nat.zero_lt_two) v := by
  have hmem := firstPos_mem_luckySet_of_isExtremelyLucky hw v
  rw [mem_luckySet_iff_parkingOutcome_eq] at hmem
  simpa [StirlingPermutation.toParking_apply] using hmem

private theorem secondPos_succ_lt_secondPos_of_isExtremelyLucky {n : ℕ}
    {w : StirlingPermutation n} (hw : IsExtremelyLucky w) (v : Fin n) (hv : v.1 + 1 < n) :
    w.secondPos ⟨v.1 + 1, hv⟩ < w.secondPos v := by
  let v' : Fin n := ⟨v.1 + 1, hv⟩
  by_contra hle
  have hle' : w.secondPos v ≤ w.secondPos v' := not_lt.mp hle
  have hne_v : v ≠ v' := by
    intro h
    have : v.1 = v'.1 := congrArg Fin.val h
    simp [v'] at this
  have hlt_sec : w.secondPos v < w.secondPos v' :=
    lt_of_le_of_ne hle' (w.secondPos_injective.ne hne_v)
  have hlt_fp : w.secondPos v < w.firstPos v' := by
    rcases lt_trichotomy (w.firstPos v') (w.secondPos v) with hlt | heq | hgt
    · have hlt_v : v' < w (w.secondPos v) := w.lt_of_firstPos_lt_lt_secondPos hlt hlt_sec
      rw [w.apply_secondPos] at hlt_v
      have : v.1 + 1 < v.1 := hlt_v
      omega
    · have hval : w (w.firstPos v') = w (w.secondPos v) := congrArg w heq
      rw [w.apply_firstPos, w.apply_secondPos] at hval
      exact absurd hval.symm hne_v
    · exact hgt
  let hx := w.isParkingFunction_toParking
  have hi_lucky : w.firstPos v' ∈ luckySet w := firstPos_mem_luckySet_of_isExtremelyLucky hw v'
  have hle_out : w.toParking (w.firstPos v') ≤ parkingOutcome hx (w.secondPos v) := by
    have hle_sec := le_parkingOutcome hx (w.secondPos v)
    have hne_fp : parkingOutcome hx (w.firstPos v) ≠ parkingOutcome hx (w.secondPos v) :=
      (parkingOutcome hx).injective.ne (w.firstPos_lt_secondPos v).ne
    have hfp_out := parkingOutcome_firstPos_of_isExtremelyLucky hw v
    have h1 : v.1 ≤ (parkingOutcome hx (w.secondPos v)).1 := by
      have hle' : (w.toParking (w.secondPos v)).1 ≤ (parkingOutcome hx (w.secondPos v)).1 :=
        hle_sec
      simpa [StirlingPermutation.toParking_apply] using hle'
    have h2 : (parkingOutcome hx (w.secondPos v)).1 ≠ v.1 := by
      intro heq
      apply hne_fp
      ext
      rw [hfp_out]
      simpa using heq.symm
    change (w.toParking (w.firstPos v')).1 ≤ (parkingOutcome hx (w.secondPos v)).1
    rw [StirlingPermutation.toParking_apply, Fin.val_castLE, w.apply_firstPos]
    change v.1 + 1 ≤ (parkingOutcome hx (w.secondPos v)).1
    omega
  rcases eq_or_lt_of_le hle_out with heq | hlt
  · exact ((mem_luckySet_iff_forall_lt_ne w _).mp hi_lucky) (w.secondPos v) hlt_fp heq.symm
  · have hpref_le : w.toParking (w.secondPos v) ≤ w.toParking (w.firstPos v') := by
      change (w.toParking (w.secondPos v)).1 ≤ (w.toParking (w.firstPos v')).1
      simp [StirlingPermutation.toParking_apply, v']
    have hk_lt : (parkingOutcome hx).symm (w.toParking (w.firstPos v')) < w.secondPos v :=
      parkingOutcome_symm_lt_of_lt hx hpref_le hlt
    exact ((mem_luckySet_iff_forall_lt_ne w _).mp hi_lucky)
      ((parkingOutcome hx).symm (w.toParking (w.firstPos v')))
      (lt_trans hk_lt hlt_fp)
      ((parkingOutcome hx).apply_symm_apply _)

private theorem secondPos_strictAnti_of_isExtremelyLucky {n : ℕ} {w : StirlingPermutation n}
    (hw : IsExtremelyLucky w) :
    StrictAnti w.secondPos := by
  intro v₁ v₂ hlt
  have hstep : ∀ d : ℕ, ∀ u₁ u₂ : Fin n, u₂.1 = u₁.1 + d + 1 →
      w.secondPos u₂ < w.secondPos u₁ := by
    intro d
    induction d with
    | zero =>
      intro u₁ u₂ hu
      have hlt_n : u₁.1 + 1 < n := by omega
      have hu_eq : u₂ = ⟨u₁.1 + 1, hlt_n⟩ := Fin.ext (by omega)
      rw [hu_eq]
      exact secondPos_succ_lt_secondPos_of_isExtremelyLucky hw u₁ hlt_n
    | succ d ih =>
      intro u₁ u₂ hu
      have hlt_n : u₁.1 + d + 1 < n := by omega
      let um : Fin n := ⟨u₁.1 + d + 1, hlt_n⟩
      have h1 : w.secondPos um < w.secondPos u₁ := ih u₁ um rfl
      have hlt_n2 : um.1 + 1 < n := by simp [um]; omega
      have hu_eq : u₂ = ⟨um.1 + 1, hlt_n2⟩ := Fin.ext (by simp [um]; omega)
      have h2 : w.secondPos u₂ < w.secondPos um := by
        rw [hu_eq]
        exact secondPos_succ_lt_secondPos_of_isExtremelyLucky hw um hlt_n2
      exact lt_trans h2 h1
  exact hstep (v₂.1 - v₁.1 - 1) v₁ v₂ (by have : v₁.1 < v₂.1 := hlt; omega)

/-- An extremely lucky Stirling permutation of order `n` has exactly `n` unlucky cars. -/
theorem card_sdiff_luckySet_of_isExtremelyLucky {n : ℕ} {w : StirlingPermutation n}
    (hw : IsExtremelyLucky w) :
    (Finset.univ \ luckySet w).card = n := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hl : (luckySet w).card = n := hw
  rw [hl]
  omega

/-- The `i`-th unlucky car of an extremely lucky Stirling permutation `w` (`0`-indexed `i : Fin n`),
ordered from left to right. -/
@[expose] noncomputable def unluckyCar {n : ℕ} (w : StirlingPermutation n)
    (hw : IsExtremelyLucky w) (i : Fin n) : Fin (2 * n) :=
  (Finset.univ \ luckySet w).orderEmbOfFin (card_sdiff_luckySet_of_isExtremelyLucky hw) i

/-- Definitional unfolding of `unluckyCar`. -/
theorem unluckyCar_def {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
    (i : Fin n) :
    unluckyCar w hw i =
      (Finset.univ \ luckySet w).orderEmbOfFin (card_sdiff_luckySet_of_isExtremelyLucky hw) i :=
  rfl

/-- The indexing map `unluckyCar w hw` is strictly increasing. -/
theorem unluckyCar_strictMono {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w) :
    StrictMono (unluckyCar w hw) :=
  ((Finset.univ \ luckySet w).orderEmbOfFin (card_sdiff_luckySet_of_isExtremelyLucky hw)).strictMono

/-- Every `unluckyCar w hw i` is indeed unlucky (`∉ luckySet w`). -/
theorem unluckyCar_not_mem_luckySet {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
    (i : Fin n) :
    unluckyCar w hw i ∉ luckySet w := by
  have hmem :=
    (Finset.univ \ luckySet w).orderEmbOfFin_mem (card_sdiff_luckySet_of_isExtremelyLucky hw) i
  exact (Finset.mem_sdiff.mp hmem).2

/-- The range of `unluckyCar w hw` is the set of all unlucky cars `Finset.univ \ luckySet w`. -/
theorem range_unluckyCar {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w) :
    Set.range (unluckyCar w hw) = (Finset.univ \ luckySet w : Finset (Fin (2 * n))) :=
  (Finset.univ \ luckySet w).range_orderEmbOfFin (card_sdiff_luckySet_of_isExtremelyLucky hw)

/-- In an extremely lucky Stirling permutation, the `i`-th unlucky car is the second occurrence of
`Fin.rev i`. -/
theorem unluckyCar_eq_secondPos_rev {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
    (i : Fin n) :
    unluckyCar w hw i = w.secondPos (Fin.rev i) := by
  have hmono : StrictMono (fun k : Fin n ↦ w.secondPos (Fin.rev k)) := by
    intro k₁ k₂ hk
    exact secondPos_strictAnti_of_isExtremelyLucky hw (Fin.rev_lt_rev.mpr hk)
  have hmem : ∀ k : Fin n, w.secondPos (Fin.rev k) ∈ Finset.univ \ luckySet w := by
    intro k
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      not_mem_luckySet_of_isSecondOcc (w.isSecondOcc_secondPos (Fin.rev k))⟩
  have heq := Finset.orderEmbOfFin_unique (card_sdiff_luckySet_of_isExtremelyLucky hw) hmem hmono
  exact (congrFun heq i).symm

/-- In an extremely lucky Stirling permutation of order `n`, the `i`-th unlucky car (`0`-indexed
`i : Fin n`) prefers spot `Fin.rev i` (corresponding to one-based spot `n - i`). -/
theorem w_unluckyCar_eq_rev {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
    (i : Fin n) :
    w (unluckyCar w hw i) = Fin.rev i := by
  rw [unluckyCar_eq_secondPos_rev, w.apply_secondPos]

/-- In an extremely lucky Stirling permutation of order `n`, the `i`-th unlucky car parks in spot
`n + i` (one-based spot `n + i + 1`). -/
theorem parkingOutcome_unluckyCar {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
    (i : Fin n) :
    parkingOutcome w.isParkingFunction_toParking (unluckyCar w hw i) = ⟨n + i.1, by omega⟩ := by
  let hx := w.isParkingFunction_toParking
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let c := unluckyCar w hw i
    let target : Fin (2 * n) := ⟨n + i.1, by omega⟩
    have hpref_le : w.toParking c ≤ target := by
      change (w.toParking c).1 ≤ target.1
      rw [StirlingPermutation.toParking_apply, Fin.val_castLE, w_unluckyCar_eq_rev w hw i,
        Fin.val_rev]
      dsimp only [target]
      omega
    have hnot_occ : ∀ k : Fin (2 * n), k < c → parkingOutcome hx k ≠ target := by
      intro k hkc heq
      by_cases hk : k ∈ luckySet w
      · have hpark := (mem_luckySet_iff_parkingOutcome_eq w k).mp hk
        have hval : (parkingOutcome hx k).1 = target.1 := congrArg Fin.val heq
        rw [hpark, StirlingPermutation.toParking_apply, Fin.val_castLE] at hval
        dsimp only [target] at hval
        exact absurd (w k).isLt (by omega)
      · have hk_range : k ∈ Set.range (unluckyCar w hw) := by
          rw [range_unluckyCar]
          exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
        rcases hk_range with ⟨j, rfl⟩
        have hji : j < i := (unluckyCar_strictMono w hw).lt_iff_lt.mp hkc
        have hj_out := ih j hji
        rw [hj_out] at heq
        have hval : n + j.1 = n + i.1 := congrArg Fin.val heq
        exact hji.ne (Fin.ext (by omega))
    have hle_target : parkingOutcome hx c ≤ target :=
      (isLeast_parkingOutcome hx c).2 ⟨hpref_le, hnot_occ⟩
    have hge_target : target ≤ parkingOutcome hx c := by
      by_contra hlt
      let s := parkingOutcome hx c
      have hs_lt : s < target := not_le.mp hlt
      have hs_ge : w.toParking c ≤ s := le_parkingOutcome hx c
      have hs_val_ge : n - (i.1 + 1) ≤ s.1 := by
        have h1 : (w.toParking c).1 ≤ s.1 := hs_ge
        rw [StirlingPermutation.toParking_apply, Fin.val_castLE, w_unluckyCar_eq_rev w hw i,
          Fin.val_rev] at h1
        exact h1
      by_cases hsn : s.1 < n
      · let v : Fin n := ⟨s.1, hsn⟩
        have hv_ge : Fin.rev i ≤ v := by
          change (Fin.rev i).1 ≤ v.1
          rw [Fin.val_rev]
          exact hs_val_ge
        have hsec_le : w.secondPos v ≤ c := by
          dsimp only [c]
          rw [unluckyCar_eq_secondPos_rev]
          rcases eq_or_lt_of_le hv_ge with heq | hv_lt
          · rw [heq]
          · exact (secondPos_strictAnti_of_isExtremelyLucky hw hv_lt).le
        have hfp_lt : w.firstPos v < c := lt_of_lt_of_le (w.firstPos_lt_secondPos v) hsec_le
        have hfp_eq : parkingOutcome hx (w.firstPos v) = s := by
          rw [parkingOutcome_firstPos_of_isExtremelyLucky hw v]
          ext
          simp [v]
        exact hfp_lt.ne ((parkingOutcome hx).injective hfp_eq)
      · let j : Fin n := ⟨s.1 - n, by
          have hs_lt_val : s.1 < target.1 := hs_lt
          dsimp only [target] at hs_lt_val
          omega⟩
        have hji : j < i := by
          have hs_lt_val : s.1 < target.1 := hs_lt
          dsimp only [target] at hs_lt_val
          change s.1 - n < i.1
          omega
        have hj_lt : unluckyCar w hw j < c := unluckyCar_strictMono w hw hji
        have hj_eq : parkingOutcome hx (unluckyCar w hw j) = s := by
          rw [ih j hji]
          ext
          dsimp only [j]
          omega
        exact hj_lt.ne ((parkingOutcome hx).injective hj_eq)
    exact le_antisymm hle_target hge_target

/-- In an extremely lucky Stirling permutation of order `n`, the `i`-th unlucky car (`0`-indexed
`i : Fin n`) has displacement `2 * i + 1`. -/
theorem dispVec_unluckyCar {n : ℕ} (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
    (i : Fin n) :
    dispVec w (unluckyCar w hw i) = 2 * i.1 + 1 := by
  rw [dispVec_apply, stirlingCarDisplacement_def, carDisplacement_def,
    parkingOutcome_unluckyCar w hw i, w.toParking_apply, Fin.val_castLE,
    w_unluckyCar_eq_rev w hw i, Fin.val_rev]
  change (n + i.1) - (n - (i.1 + 1)) = 2 * i.1 + 1
  have hi : i.1 < n := i.isLt
  omega

end ExtremelyLuckyDisplacement

/-! ### Uniqueness from displacement compositions -/

section Uniqueness

/-- If `w₁` is extremely lucky and `dispVec w₁ = dispVec w₂`, then `w₂` is also extremely lucky. -/
theorem isExtremelyLucky_of_dispVec_eq {n : ℕ} {w₁ w₂ : StirlingPermutation n}
    (hw₁ : IsExtremelyLucky w₁) (hdisp : dispVec w₁ = dispVec w₂) :
    IsExtremelyLucky w₂ := by
  have hlucky : luckySet w₁ = luckySet w₂ := by
    ext i
    rw [← dispVec_eq_zero_iff w₁ i, ← dispVec_eq_zero_iff w₂ i, hdisp]
  rw [isExtremelyLucky_iff, lucky_def, ← hlucky, ← lucky_def]
  exact hw₁

private theorem unluckyCar_eq_of_dispVec_eq {n : ℕ} {w₁ w₂ : StirlingPermutation n}
    (hw₁ : IsExtremelyLucky w₁) (hw₂ : IsExtremelyLucky w₂) (hdisp : dispVec w₁ = dispVec w₂) :
    unluckyCar w₁ hw₁ = unluckyCar w₂ hw₂ := by
  have hlucky : luckySet w₁ = luckySet w₂ := by
    ext i
    rw [← dispVec_eq_zero_iff w₁ i, ← dispVec_eq_zero_iff w₂ i, hdisp]
  refine Finset.orderEmbOfFin_unique (card_sdiff_luckySet_of_isExtremelyLucky hw₂) ?_
    (unluckyCar_strictMono w₁ hw₁)
  intro i
  rw [← hlucky]
  exact (Finset.univ \ luckySet w₁).orderEmbOfFin_mem
    (card_sdiff_luckySet_of_isExtremelyLucky hw₁) i

/-- **Uniqueness from displacement compositions**: an extremely lucky Stirling permutation `w₁` is
uniquely determined by its displacement composition `dispVec w₁`. -/
theorem eq_of_isExtremelyLucky_of_dispVec_eq {n : ℕ} {w₁ w₂ : StirlingPermutation n}
    (hw₁ : IsExtremelyLucky w₁) (hdisp : dispVec w₁ = dispVec w₂) :
    w₁ = w₂ := by
  have hw₂ : IsExtremelyLucky w₂ := isExtremelyLucky_of_dispVec_eq hw₁ hdisp
  have hlucky : luckySet w₁ = luckySet w₂ := by
    ext i
    rw [← dispVec_eq_zero_iff w₁ i, ← dispVec_eq_zero_iff w₂ i, hdisp]
  have hsec : ∀ v : Fin n, w₁.secondPos v = w₂.secondPos v := by
    intro v
    have h1 := unluckyCar_eq_secondPos_rev w₁ hw₁ (Fin.rev v)
    have h2 := unluckyCar_eq_secondPos_rev w₂ hw₂ (Fin.rev v)
    rw [Fin.rev_rev] at h1 h2
    rw [← h1, ← h2, unluckyCar_eq_of_dispVec_eq hw₁ hw₂ hdisp]
  have hfirst_aux : ∀ k : ℕ, ∀ v : Fin n, n - 1 - v.1 = k →
      w₁.firstPos v = w₂.firstPos v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      have hih : ∀ u : Fin n, v < u → w₁.firstPos u = w₂.firstPos u := by
        intro u hvu
        have hk' : n - 1 - u.1 < k := by
          have : v.1 < u.1 := hvu
          have : u.1 < n := u.isLt
          omega
        exact ih (n - 1 - u.1) hk' u rfl
      let avail (w : StirlingPermutation n) : Finset (Fin (2 * n)) :=
        (luckySet w).filter fun j ↦ j < w.secondPos v ∧ ∀ u : Fin n, v < u → j ≠ w.firstPos u
      have hmem₁ : w₁.firstPos v ∈ avail w₁ := by
        refine Finset.mem_filter.mpr
          ⟨firstPos_mem_luckySet_of_isExtremelyLucky hw₁ v, w₁.firstPos_lt_secondPos v, ?_⟩
        intro u hvu heq
        exact hvu.ne (w₁.firstPos_injective heq)
      have hmem₂ : w₂.firstPos v ∈ avail w₂ := by
        refine Finset.mem_filter.mpr
          ⟨firstPos_mem_luckySet_of_isExtremelyLucky hw₂ v, w₂.firstPos_lt_secondPos v, ?_⟩
        intro u hvu heq
        exact hvu.ne (w₂.firstPos_injective heq)
      have hmax_le : ∀ (w : StirlingPermutation n) (hw : IsExtremelyLucky w)
          {j : Fin (2 * n)}, j ∈ avail w → j ≤ w.firstPos v := by
        intro w hw j hj
        rcases Finset.mem_filter.mp hj with ⟨hj_lucky, hj_sec, hj_ne⟩
        by_contra hlt
        have hfp_lt : w.firstPos v < j := not_le.mp hlt
        have hv_lt : v < w j := w.lt_of_firstPos_lt_lt_secondPos hfp_lt hj_sec
        have hj_fp : j = w.firstPos (w j) :=
          (w.isFirstOcc_iff j).mp (isFirstOcc_of_mem_luckySet hj_lucky)
        exact hj_ne (w j) hv_lt hj_fp
      have hmax₁ : w₁.firstPos v = (avail w₁).max' ⟨w₁.firstPos v, hmem₁⟩ :=
        le_antisymm (Finset.le_max' _ _ hmem₁)
          (Finset.max'_le _ _ _ fun j hj ↦ hmax_le w₁ hw₁ hj)
      have hmax₂ : w₂.firstPos v = (avail w₂).max' ⟨w₂.firstPos v, hmem₂⟩ :=
        le_antisymm (Finset.le_max' _ _ hmem₂)
          (Finset.max'_le _ _ _ fun j hj ↦ hmax_le w₂ hw₂ hj)
      have havail_eq : avail w₁ = avail w₂ := by
        ext j
        simp only [avail, Finset.mem_filter, hlucky, hsec v]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        refine forall₂_congr fun u hvu ↦ ?_
        rw [hih u hvu]
      have hle₁ : w₁.firstPos v ≤ w₂.firstPos v := by
        rw [hmax₂]
        exact Finset.le_max' _ _ (havail_eq ▸ hmem₁)
      have hle₂ : w₂.firstPos v ≤ w₁.firstPos v := by
        rw [hmax₁]
        exact Finset.le_max' _ _ (havail_eq.symm ▸ hmem₂)
      exact le_antisymm hle₁ hle₂
  have hfirst : ∀ v : Fin n, w₁.firstPos v = w₂.firstPos v :=
    fun v ↦ hfirst_aux (n - 1 - v.1) v rfl
  rw [StirlingPermutation.ext_iff_apply]
  intro i
  rcases w₁.eq_firstPos_or_secondPos (rfl : w₁ i = w₁ i) with hi₁ | hi₂
  · have hi_eq : i = w₂.firstPos (w₁ i) := hi₁.trans (hfirst (w₁ i))
    conv_rhs => rw [hi_eq, w₂.apply_firstPos]
  · have hi_eq : i = w₂.secondPos (w₁ i) := hi₂.trans (hsec (w₁ i))
    conv_rhs => rw [hi_eq, w₂.apply_secondPos]

/-- The displacement composition map `dispVec` is injective on extremely lucky Stirling
permutations of order `n`. -/
theorem dispVec_injOn_isExtremelyLucky {n : ℕ} :
    Set.InjOn (dispVec (n := n)) { w : StirlingPermutation n | IsExtremelyLucky w } :=
  fun _ hw₁ _ _ hdisp ↦ eq_of_isExtremelyLucky_of_dispVec_eq hw₁ hdisp

/-- A Stirling permutation has `n` nonzero entries in `dispVec w` if and only if it is
extremely lucky. -/
theorem card_dispVec_ne_zero_eq_iff_isExtremelyLucky {n : ℕ} (w : StirlingPermutation n) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card = n ↔
      IsExtremelyLucky w := by
  have hsum :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0).card +
        (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card = 2 * n := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n)))) (p := fun i ↦ dispVec w i = 0)
  have hzero :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0).card = lucky w := by
    have hfilt : (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i = 0) = luckySet w := by
      ext i
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), dispVec_eq_zero_iff]
    rw [hfilt, ← lucky_def]
  have hle : lucky w ≤ n := lucky_le_n w
  rw [isExtremelyLucky_iff]
  omega

/-- Equivalence between Stirling permutations whose displacement composition has `n` nonzero
entries and extremely lucky Stirling permutations. -/
@[expose] noncomputable def equiv_extremelyLucky_of_card_dispVec_ne_zero_eq (n : ℕ) :
    { w : StirlingPermutation n //
        (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card = n } ≃
      { w : StirlingPermutation n // IsExtremelyLucky w } where
  toFun w := ⟨w.1, (card_dispVec_ne_zero_eq_iff_isExtremelyLucky w.1).mp w.2⟩
  invFun w := ⟨w.1, (card_dispVec_ne_zero_eq_iff_isExtremelyLucky w.1).mpr w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of Stirling permutations whose displacement composition has `n` nonzero entries
equals the number of extremely lucky Stirling permutations of order `n`. -/
theorem card_dispVec_ne_zero_eq_card_extremelyLucky (n : ℕ) :
    Fintype.card { w : StirlingPermutation n //
        (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card = n } =
      Fintype.card { w : StirlingPermutation n // IsExtremelyLucky w } :=
  Fintype.card_congr (equiv_extremelyLucky_of_card_dispVec_ne_zero_eq n)

/-- **Catalan enumeration of displacement compositions with `n` nonzero entries**
(`cor:displace_num`): for every `n : ℕ`, the number of Stirling permutations of order `n` whose
displacement composition has `n` nonzero entries equals `catalan n`. -/
theorem card_dispVec_ne_zero_eq_catalan (n : ℕ) :
    Fintype.card { w : StirlingPermutation n //
        (Finset.univ.filter fun i : Fin (2 * n) ↦ dispVec w i ≠ 0).card = n } =
      catalan n :=
  (card_dispVec_ne_zero_eq_card_extremelyLucky n).trans (card_extremelyLucky n)

/-- The image of the extremely lucky Stirling permutations under `dispVec` has the same cardinality
as the subtype of extremely lucky Stirling permutations. -/
theorem card_image_dispVec_isExtremelyLucky (n : ℕ) :
    ((Finset.univ.filter fun w : StirlingPermutation n ↦
        IsExtremelyLucky w).image dispVec).card =
      Fintype.card { w : StirlingPermutation n // IsExtremelyLucky w } := by
  have hinj :
      Set.InjOn dispVec
        (↑(Finset.univ.filter fun w : StirlingPermutation n ↦ IsExtremelyLucky w) :
          Set (StirlingPermutation n)) := by
    intro w₁ hw₁ w₂ hw₂ hdisp
    exact eq_of_isExtremelyLucky_of_dispVec_eq (Finset.mem_filter.mp hw₁).2 hdisp
  rw [Finset.card_image_of_injOn hinj, Fintype.card_subtype]

end Uniqueness

/-! ### Concrete examples from Section 5 -/

section Examples

private theorem dispVec_eq_of_parkCar? {n : ℕ} (w : StirlingPermutation n)
    (p : Fin (2 * n) → Fin (2 * n))
    (hp : ∀ i : Fin (2 * n), parkCar? w.toParking i = some (p i))
    (d : Fin (2 * n) → ℕ)
    (hd : ∀ i : Fin (2 * n), (p i).1 - (w i).1 = d i) :
    dispVec w = d := by
  ext i
  have hcar := hp i
  rw [parkCar?_eq_some_parkingOutcome w.isParkingFunction_toParking i, Option.some.injEq] at hcar
  rw [dispVec_apply, stirlingCarDisplacement_def, carDisplacement_def, hcar,
    w.toParking_apply, Fin.val_castLE]
  exact hd i

/-- The order-`4` Stirling permutation `11244233`, represented zero-indexed as
`![0, 0, 1, 3, 3, 1, 2, 2]`. -/
@[expose] def w₁₁₂₄₄₂₃₃ : StirlingPermutation 4 :=
  let f : Fin (2 * 4) → Fin 4 := ![0, 0, 1, 3, 3, 1, 2, 2]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₁₁₂₄₄₂₃₃`. -/
@[simp, grind =]
theorem w₁₁₂₄₄₂₃₃_apply (i : Fin (2 * 4)) :
    w₁₁₂₄₄₂₃₃ i = (![0, 0, 1, 3, 3, 1, 2, 2] : Fin (2 * 4) → Fin 4) i :=
  rfl

/-- The displacement composition of `11244233` is `(0, 1, 1, 0, 1, 4, 4, 5)`. -/
theorem dispVec_w₁₁₂₄₄₂₃₃ :
    dispVec w₁₁₂₄₄₂₃₃ = ![0, 1, 1, 0, 1, 4, 4, 5] :=
  dispVec_eq_of_parkCar? w₁₁₂₄₄₂₃₃ ![0, 1, 2, 3, 4, 5, 6, 7] (by decide)
    ![0, 1, 1, 0, 1, 4, 4, 5] (by decide)

/-- The order-`3` Stirling permutation `113322`, represented zero-indexed as
`![0, 0, 2, 2, 1, 1]`. -/
@[expose] def w₁₁₃₃₂₂ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![0, 0, 2, 2, 1, 1]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₁₁₃₃₂₂`. -/
@[simp, grind =]
theorem w₁₁₃₃₂₂_apply (i : Fin (2 * 3)) :
    w₁₁₃₃₂₂ i = (![0, 0, 2, 2, 1, 1] : Fin (2 * 3) → Fin 3) i :=
  rfl

/-- The order-`3` Stirling permutation `331122`, represented zero-indexed as
`![2, 2, 0, 0, 1, 1]`. -/
@[expose] def w₃₃₁₁₂₂ : StirlingPermutation 3 :=
  let f : Fin (2 * 3) → Fin 3 := ![2, 2, 0, 0, 1, 1]
  have hf : IsStirlingPermutation f := by decide
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₃₃₁₁₂₂`. -/
@[simp, grind =]
theorem w₃₃₁₁₂₂_apply (i : Fin (2 * 3)) :
    w₃₃₁₁₂₂ i = (![2, 2, 0, 0, 1, 1] : Fin (2 * 3) → Fin 3) i :=
  rfl

/-- `w₁₁₃₃₂₂` (`113322`) and `w₃₃₁₁₂₂` (`331122`) are distinct Stirling permutations. -/
theorem w₁₁₃₃₂₂_ne_w₃₃₁₁₂₂ : w₁₁₃₃₂₂ ≠ w₃₃₁₁₂₂ := by
  intro h
  have h0 : w₁₁₃₃₂₂ 0 = w₃₃₁₁₂₂ 0 := congrArg (fun w : StirlingPermutation 3 ↦ w 0) h
  revert h0
  decide

/-- The displacement composition of `113322` is `(0, 1, 0, 1, 3, 4)`. -/
theorem dispVec_w₁₁₃₃₂₂ : dispVec w₁₁₃₃₂₂ = ![0, 1, 0, 1, 3, 4] :=
  dispVec_eq_of_parkCar? w₁₁₃₃₂₂ ![0, 1, 2, 3, 4, 5] (by decide)
    ![0, 1, 0, 1, 3, 4] (by decide)

/-- The displacement composition of `331122` is `(0, 1, 0, 1, 3, 4)`. -/
theorem dispVec_w₃₃₁₁₂₂ : dispVec w₃₃₁₁₂₂ = ![0, 1, 0, 1, 3, 4] :=
  dispVec_eq_of_parkCar? w₃₃₁₁₂₂ ![2, 3, 0, 1, 4, 5] (by decide)
    ![0, 1, 0, 1, 3, 4] (by decide)

/-- Non-uniqueness witness: `113322` and `331122` share the same displacement composition
`(0, 1, 0, 1, 3, 4)`. -/
theorem dispVec_w₁₁₃₃₂₂_eq_dispVec_w₃₃₁₁₂₂ : dispVec w₁₁₃₃₂₂ = dispVec w₃₃₁₁₂₂ := by
  rw [dispVec_w₁₁₃₃₂₂, dispVec_w₃₃₁₁₂₂]

/-- The order-`5` extremely lucky Stirling permutation `1455423321`, represented zero-indexed as
`![0, 3, 4, 4, 3, 1, 2, 2, 1, 0]`. -/
@[expose] def w₁₄₅₅₄₂₃₃₂₁ : StirlingPermutation 5 :=
  let f : Fin (2 * 5) → Fin 5 := ![0, 3, 4, 4, 3, 1, 2, 2, 1, 0]
  have hf : IsStirlingPermutation f := by
    rw [isStirlingPermutation_iff]
    refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · fin_cases v <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [f]
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- Pointwise evaluation of `w₁₄₅₅₄₂₃₃₂₁`. -/
@[simp, grind =]
theorem w₁₄₅₅₄₂₃₃₂₁_apply (i : Fin (2 * 5)) :
    w₁₄₅₅₄₂₃₃₂₁ i = (![0, 3, 4, 4, 3, 1, 2, 2, 1, 0] : Fin (2 * 5) → Fin 5) i :=
  rfl

/-- The displacement composition of `1455423321` is `(0, 0, 0, 1, 3, 0, 0, 5, 7, 9)`. -/
theorem dispVec_w₁₄₅₅₄₂₃₃₂₁ :
    dispVec w₁₄₅₅₄₂₃₃₂₁ = ![0, 0, 0, 1, 3, 0, 0, 5, 7, 9] :=
  dispVec_eq_of_parkCar? w₁₄₅₅₄₂₃₃₂₁ ![0, 3, 4, 5, 6, 1, 2, 7, 8, 9] (by decide)
    ![0, 0, 0, 1, 3, 0, 0, 5, 7, 9] (by decide)

/-- `w₁₄₅₅₄₂₃₃₂₁` (`1455423321`) is an extremely lucky Stirling permutation of order `5`. -/
theorem isExtremelyLucky_w₁₄₅₅₄₂₃₃₂₁ : IsExtremelyLucky w₁₄₅₅₄₂₃₃₂₁ := by
  rw [isExtremelyLucky_iff, lucky_def]
  have hfilt : luckySet w₁₄₅₅₄₂₃₃₂₁ =
      Finset.univ.filter fun i : Fin (2 * 5) ↦
        (![0, 0, 0, 1, 3, 0, 0, 5, 7, 9] : Fin (2 * 5) → ℕ) i = 0 := by
    ext i
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i),
      ← dispVec_eq_zero_iff w₁₄₅₅₄₂₃₃₂₁ i, dispVec_w₁₄₅₅₄₂₃₃₂₁]
  rw [hfilt]
  decide

end Examples

end Papers.arxiv_2403_03280
