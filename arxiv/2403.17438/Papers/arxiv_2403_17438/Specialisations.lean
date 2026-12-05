module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2403_17438.LukasiewiczFamilies
public import Papers.arxiv_2403_17438.GeneralSurjection

import Mathlib.Tactic.FinCases

/-!
# Specialisations: Motzkin, Prime, and Unit-Interval Parking Functions

This module formalizes Section 3 of Selig and Zhu (`arXiv:2403.17438`):
1. **The Motzkin family**: Motzkin parking functions where every spot is
   preferred by at most two cars, permutation invariance, their bijection with Motzkin paths under
   `pfToLuk`, Motzkin enumeration `Nat.motzkin n`, and concrete `Fin 4`/`Fin 3` witnesses.
2. **Prime parking functions**: breakpoints of parking functions and
   their characterization as intermediate zeros of `pfToLuk`, permutation invariance of breakpoints
   and primality, the induced bijection between non-decreasing prime parking functions and prime
   Łukasiewicz paths, Catalan enumeration `catalan (n - 1)`, commutation with the prefix-shift
   bijection on `Fin (n - 1)`, and concrete `Fin 4`/`Fin 3` witnesses.
3. **Unit-interval parking functions**: built directly on canonical
   `Combinatorics.IsUnitIntervalParkingFunction`, establishing the `maxDisplacement ≤ 1` and
   outcome `o_i ∈ {p_i, p_i + 1}` characterizations, the Motzkin implication, the bijection
   between non-decreasing unit-interval parking functions and `$1$-Motzkin` paths, enumeration
   `2 ^ (n - 1)`, and the complete `Fin 3` Remark 3.2 witness suite showing
   non-permutation-invariance and a step labelling of a `$1$-Motzkin` path yielding a
   non-unit-interval parking function.

## Main declarations

* **Motzkin parking functions**:
  `Papers.arxiv_2403_17438.IsMotzkinParkingFunction`,
  `Papers.arxiv_2403_17438.isMotzkinParkingFunction_def`,
  `Papers.arxiv_2403_17438.isMotzkinParkingFunction_iff`,
  `Papers.arxiv_2403_17438.instDecidableIsMotzkinParkingFunction`,
  `Papers.arxiv_2403_17438.isMotzkinParkingFunction_comp_equiv`,
  `Papers.arxiv_2403_17438.MotzkinParkingFunction`,
  `Papers.arxiv_2403_17438.NonDecreasingMotzkinParkingFunction`,
  `Papers.arxiv_2403_17438.isMotzkinParkingFunction_iff_steps_pfToLuk_le_one`,
  `Papers.arxiv_2403_17438.pfToLukMotzkin`,
  `Papers.arxiv_2403_17438.pfToLukMotzkin_coe`,
  `Papers.arxiv_2403_17438.incMotzPFEquivMotzkinPath`,
  `Papers.arxiv_2403_17438.incMotzPFEquivMotzkinPath_apply`,
  `Papers.arxiv_2403_17438.incMotzPFEquivMotzkinPath_symm_apply_coe`,
  `Papers.arxiv_2403_17438.card_nonDecreasingMotzkinParkingFunction`,
  `Papers.arxiv_2403_17438.motzkinPref4`,
  `Papers.arxiv_2403_17438.isMotzkinParkingFunction_motzkinPref4`,
  `Papers.arxiv_2403_17438.nonMotzkinPref3`,
  `Papers.arxiv_2403_17438.isParkingFunction_nonMotzkinPref3`,
  `Papers.arxiv_2403_17438.not_isMotzkinParkingFunction_nonMotzkinPref3`.
* **Breakpoints and prime parking functions**:
  `Papers.arxiv_2403_17438.IsBreakpoint`, `Papers.arxiv_2403_17438.isBreakpoint_def`,
  `Papers.arxiv_2403_17438.isBreakpoint_iff`,
  `Papers.arxiv_2403_17438.instDecidableIsBreakpoint`,
  `Papers.arxiv_2403_17438.isBreakpoint_comp_equiv`,
  `Papers.arxiv_2403_17438.isBreakpoint_last`,
  `Papers.arxiv_2403_17438.isBreakpoint_iff_prefixHeight_pfToLuk_eq_zero`,
  `Papers.arxiv_2403_17438.IsPrimeParkingFunction`,
  `Papers.arxiv_2403_17438.isPrimeParkingFunction_def`,
  `Papers.arxiv_2403_17438.isPrimeParkingFunction_iff`,
  `Papers.arxiv_2403_17438.instDecidableIsPrimeParkingFunction`,
  `Papers.arxiv_2403_17438.isPrimeParkingFunction_comp_equiv`,
  `Papers.arxiv_2403_17438.PrimeParkingFunction`,
  `Papers.arxiv_2403_17438.NonDecreasingPrimeParkingFunction`,
  `Papers.arxiv_2403_17438.isPrimeParkingFunction_iff_isPrimeLukasiewiczPath`,
  `Papers.arxiv_2403_17438.incPrimePFEquivPrimeLuk`,
  `Papers.arxiv_2403_17438.incPrimePFEquivPrimeLuk_apply`,
  `Papers.arxiv_2403_17438.incPrimePFEquivPrimeLuk_symm_apply_coe`,
  `Papers.arxiv_2403_17438.isPrimeParkingFunction_of_monotone_iff`,
  `Papers.arxiv_2403_17438.incPrimePFEquivPredIncPF`,
  `Papers.arxiv_2403_17438.incPrimePFEquivPredIncPF_apply`,
  `Papers.arxiv_2403_17438.card_nonDecreasingPrimeParkingFunction`,
  `Papers.arxiv_2403_17438.primeLukEquivPredLuk_comp_incPrimePFEquivPrimeLuk`,
  `Papers.arxiv_2403_17438.primePref4`,
  `Papers.arxiv_2403_17438.isPrimeParkingFunction_primePref4`,
  `Papers.arxiv_2403_17438.nonPrimePref3`,
  `Papers.arxiv_2403_17438.isParkingFunction_nonPrimePref3`,
  `Papers.arxiv_2403_17438.not_isPrimeParkingFunction_nonPrimePref3`.
* **Unit-interval parking functions and Remark 3.2 witnesses**:
  `Papers.arxiv_2403_17438.UnitIntervalParkingFunction`,
  `Papers.arxiv_2403_17438.NonDecreasingUnitIntervalParkingFunction`,
  `Papers.arxiv_2403_17438.isUnitIntervalParkingFunction_iff_maxDisplacement_le_one`,
  `Papers.arxiv_2403_17438.isUnitIntervalParkingFunction_iff_outcome_mem`,
  `Papers.arxiv_2403_17438.isMotzkinParkingFunction_of_isUnitIntervalParkingFunction`,
  `Papers.arxiv_2403_17438.lukHeight_pfToLuk_le_one_of_unitInterval`,
  `Papers.arxiv_2403_17438.isUnitIntervalParkingFunction_of_monotone_iff_lukHeight_le_one`,
  `Papers.arxiv_2403_17438.incUPFEquivOneMotzkin`,
  `Papers.arxiv_2403_17438.incUPFEquivOneMotzkin_apply`,
  `Papers.arxiv_2403_17438.incUPFEquivOneMotzkin_symm_apply_coe`,
  `Papers.arxiv_2403_17438.isUnitIntervalParkingFunction_of_monotone_iff`,
  `Papers.arxiv_2403_17438.card_nonDecreasingUnitIntervalParkingFunction`,
  `Papers.arxiv_2403_17438.unitIntervalMotzkinPref3`,
  `Papers.arxiv_2403_17438.isUnitIntervalParkingFunction_unitIntervalMotzkinPref3`,
  `Papers.arxiv_2403_17438.nonUnitIntervalMotzkinPref3`,
  `Papers.arxiv_2403_17438.nonUnitIntervalMotzkinPref3_def`,
  `Papers.arxiv_2403_17438.isParkingFunction_nonUnitIntervalMotzkinPref3`,
  `Papers.arxiv_2403_17438.nonUnitIntervalMotzkinPF3`,
  `Papers.arxiv_2403_17438.nonUnitIntervalMotzkinPF3_def`,
  `Papers.arxiv_2403_17438.unitIntervalMotzkinPref3_comp_swap`,
  `Papers.arxiv_2403_17438.parkingOutcome_nonUnitIntervalMotzkinPref3_apply`,
  `Papers.arxiv_2403_17438.carDisplacement_nonUnitIntervalMotzkinPref3`,
  `Papers.arxiv_2403_17438.not_isUnitIntervalParkingFunction_nonUnitIntervalMotzkinPref3`,
  `Papers.arxiv_2403_17438.not_perm_invariant_unitIntervalParkingFunction`,
  `Papers.arxiv_2403_17438.steps_pfToLuk_nonUnitIntervalMotzkinPF3`,
  `Papers.arxiv_2403_17438.lukHeight_pfToLuk_nonUnitIntervalMotzkinPF3_le_one`,
  `Papers.arxiv_2403_17438.nonUnitIntervalOneMotzkin3`,
  `Papers.arxiv_2403_17438.pfToLuk_nonUnitIntervalMotzkinPF3`,
  `Papers.arxiv_2403_17438.nonUnitIntervalStepLabelling3`,
  `Papers.arxiv_2403_17438.lukasiewiczStepLabellingEquivFiber_nonUnitIntervalStepLabelling3`,
  `Papers.arxiv_2403_17438.not_isUnitInterval_of_nonUnitIntervalStepLabelling3`.

## Source correspondence

* , , :
  `IsMotzkinParkingFunction`, `isMotzkinParkingFunction_comp_equiv`, `MotzkinParkingFunction`,
  `NonDecreasingMotzkinParkingFunction`, `isMotzkinParkingFunction_iff_steps_pfToLuk_le_one`,
  `pfToLukMotzkin`, `incMotzPFEquivMotzkinPath`, `card_nonDecreasingMotzkinParkingFunction`,
  `motzkinPref4`, `nonMotzkinPref3`.
* , :
  `IsBreakpoint`, `isBreakpoint_comp_equiv`, `isBreakpoint_last`,
  `isBreakpoint_iff_prefixHeight_pfToLuk_eq_zero`, `IsPrimeParkingFunction`,
  `isPrimeParkingFunction_comp_equiv`, `PrimeParkingFunction`, `NonDecreasingPrimeParkingFunction`,
  `isPrimeParkingFunction_iff_isPrimeLukasiewiczPath`, `primePref4`, `nonPrimePref3`.
* , :
  `incPrimePFEquivPrimeLuk`, `isPrimeParkingFunction_of_monotone_iff`,
  `incPrimePFEquivPredIncPF`, `card_nonDecreasingPrimeParkingFunction`,
  `primeLukEquivPredLuk_comp_incPrimePFEquivPrimeLuk`.
* , , :
  `Combinatorics.IsUnitIntervalParkingFunction`, `UnitIntervalParkingFunction`,
  `NonDecreasingUnitIntervalParkingFunction`,
  `isUnitIntervalParkingFunction_iff_maxDisplacement_le_one`,
  `isUnitIntervalParkingFunction_iff_outcome_mem`,
  `isMotzkinParkingFunction_of_isUnitIntervalParkingFunction`,
  `lukHeight_pfToLuk_le_one_of_unitInterval`,
  `isUnitIntervalParkingFunction_of_monotone_iff_lukHeight_le_one`.
* : `incUPFEquivOneMotzkin`,
  `isUnitIntervalParkingFunction_of_monotone_iff`, `card_nonDecreasingUnitIntervalParkingFunction`.
* : `unitIntervalMotzkinPref3`,
  `isUnitIntervalParkingFunction_unitIntervalMotzkinPref3`, `nonUnitIntervalMotzkinPref3`,
  `isParkingFunction_nonUnitIntervalMotzkinPref3`, `nonUnitIntervalMotzkinPF3`,
  `unitIntervalMotzkinPref3_comp_swap`, `carDisplacement_nonUnitIntervalMotzkinPref3`,
  `not_isUnitIntervalParkingFunction_nonUnitIntervalMotzkinPref3`,
  `not_perm_invariant_unitIntervalParkingFunction`, `steps_pfToLuk_nonUnitIntervalMotzkinPF3`,
  `lukHeight_pfToLuk_nonUnitIntervalMotzkinPF3_le_one`, `nonUnitIntervalOneMotzkin3`,
  `nonUnitIntervalStepLabelling3`,
  `lukasiewiczStepLabellingEquivFiber_nonUnitIntervalStepLabelling3`,
  `not_isUnitInterval_of_nonUnitIntervalStepLabelling3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_17438

open Combinatorics Finset

/-! ### 1. The Motzkin Family -/

/-- A preference vector `p : Fin n → Fin n` is a **Motzkin parking function** if it is a parking
function in which every spot is preferred by at most two cars. -/
def IsMotzkinParkingFunction {n : ℕ} (p : Fin n → Fin n) : Prop :=
  IsParkingFunction p ∧ ∀ i : Fin n, prefCount p i ≤ 2

/-- Definitional unfolding of `IsMotzkinParkingFunction`. -/
theorem isMotzkinParkingFunction_def {n : ℕ} (p : Fin n → Fin n) :
    IsMotzkinParkingFunction p = (IsParkingFunction p ∧ ∀ i : Fin n, prefCount p i ≤ 2) := by
  rfl

/-- Characterization of `IsMotzkinParkingFunction`. -/
theorem isMotzkinParkingFunction_iff {n : ℕ} {p : Fin n → Fin n} :
    IsMotzkinParkingFunction p ↔ IsParkingFunction p ∧ ∀ i : Fin n, prefCount p i ≤ 2 :=
  Iff.rfl

/-- Decidability instance for `IsMotzkinParkingFunction`. -/
instance instDecidableIsMotzkinParkingFunction {n : ℕ} (p : Fin n → Fin n) :
    Decidable (IsMotzkinParkingFunction p) :=
  decidable_of_iff (IsParkingFunction p ∧ ∀ i : Fin n, prefCount p i ≤ 2)
    isMotzkinParkingFunction_iff.symm

/-- Permuting car preferences preserves the Motzkin parking function property. -/
@[simp, grind =]
theorem isMotzkinParkingFunction_comp_equiv {n : ℕ} (p : Fin n → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    IsMotzkinParkingFunction (p ∘ σ) ↔ IsMotzkinParkingFunction p := by
  simp only [isMotzkinParkingFunction_iff, isParkingFunction_comp_equiv, prefCount_comp_perm]

/-- The type of Motzkin parking functions of length `n`. -/
abbrev MotzkinParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsMotzkinParkingFunction p }

/-- The type of non-decreasing Motzkin parking functions of length `n`. -/
abbrev NonDecreasingMotzkinParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsMotzkinParkingFunction p ∧ Monotone p }

/-- A parking function `p` is a Motzkin parking function if and only if every step of `pfToLuk p`
has size at most `1` (making `pfToLuk p` a Motzkin path). -/
theorem isMotzkinParkingFunction_iff_steps_pfToLuk_le_one {n : ℕ} (p : ParkingFunction n) :
    IsMotzkinParkingFunction p.1 ↔ ∀ i : Fin n, (pfToLuk p).steps i ≤ 1 := by
  simp only [isMotzkinParkingFunction_iff, p.2, true_and, steps_pfToLuk]
  exact forall_congr' fun _ ↦ by omega

/-- Maps a Motzkin parking function of length `n` to its corresponding Motzkin path of length
`n`. -/
def pfToLukMotzkin {n : ℕ} (p : MotzkinParkingFunction n) : MotzkinPath n :=
  let hp : IsParkingFunction p.1 := (isMotzkinParkingFunction_iff.mp p.2).1
  ⟨pfToLuk ⟨p.1, hp⟩,
    (isMotzkinParkingFunction_iff_steps_pfToLuk_le_one ⟨p.1, hp⟩).mp p.2⟩

/-- Coercing `pfToLukMotzkin p` to `LukasiewiczPath n` recovers `pfToLuk`. -/
@[simp, grind =]
theorem pfToLukMotzkin_coe {n : ℕ} (p : MotzkinParkingFunction n) :
    (pfToLukMotzkin p).1 = pfToLuk ⟨p.1, (isMotzkinParkingFunction_iff.mp p.2).1⟩ := by
  rfl

/-- Explicit bijection between non-decreasing Motzkin parking functions of length `n` and Motzkin
paths of length `n`, induced by `pfToLuk` and `lukToPF`. -/
def incMotzPFEquivMotzkinPath (n : ℕ) :
    NonDecreasingMotzkinParkingFunction n ≃ MotzkinPath n where
  toFun p := pfToLukMotzkin ⟨p.1, p.2.1⟩
  invFun m :=
    ⟨(lukToPF m.1).1,
      ⟨(lukToPF m.1).2.1, fun i ↦ by
        have hm := m.2 i
        have hs : (pfToLuk (lukToPF m.1).toParkingFunction).steps i = m.1.steps i :=
          congrFun (congrArg LukasiewiczPath.steps (pfToLuk_lukToPF m.1)) i
        simp only [steps_pfToLuk, NonDecreasingParkingFunction.toParkingFunction_coe] at hs
        omega⟩,
      (lukToPF m.1).2.2⟩
  left_inv p := by
    dsimp only
    let q : NonDecreasingParkingFunction n :=
      ⟨p.1, (isMotzkinParkingFunction_iff.mp p.2.1).1, p.2.2⟩
    have hcoe : q.toParkingFunction = ⟨p.1, (isMotzkinParkingFunction_iff.mp p.2.1).1⟩ :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe q)
    have hval : (lukToPF (pfToLukMotzkin ⟨p.1, p.2.1⟩).1).1 = p.1 := by
      rw [pfToLukMotzkin_coe, ← hcoe]
      exact congrArg Subtype.val (lukToPF_pfToLuk q)
    exact Subtype.ext hval
  right_inv m := by
    ext i
    dsimp only
    rw [pfToLukMotzkin_coe]
    have hcoe :
        (⟨(lukToPF m.1).1, (lukToPF m.1).2.1⟩ : ParkingFunction n) =
          (lukToPF m.1).toParkingFunction :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe (lukToPF m.1)).symm
    rw [hcoe, pfToLuk_lukToPF m.1]

/-- Forward application of `incMotzPFEquivMotzkinPath`. -/
@[simp, grind =]
theorem incMotzPFEquivMotzkinPath_apply (n : ℕ) (p : NonDecreasingMotzkinParkingFunction n) :
    incMotzPFEquivMotzkinPath n p = pfToLukMotzkin ⟨p.1, p.2.1⟩ := by
  rfl

/-- Inverse application of `incMotzPFEquivMotzkinPath` evaluated as a preference vector. -/
@[simp, grind =]
theorem incMotzPFEquivMotzkinPath_symm_apply_coe (n : ℕ) (m : MotzkinPath n) :
    ((incMotzPFEquivMotzkinPath n).symm m).1 = (lukToPF m.1).1 := by
  rfl

/-- The number of non-decreasing Motzkin parking functions of length `n` equals the `n`-th Motzkin
number `Nat.motzkin n`. -/
theorem card_nonDecreasingMotzkinParkingFunction (n : ℕ) :
    Fintype.card (NonDecreasingMotzkinParkingFunction n) = Nat.motzkin n := by
  rw [Fintype.card_congr (incMotzPFEquivMotzkinPath n), card_motzkinPath n]

/-- Non-degenerate positive witness on `Fin 4`: `![0, 0, 1, 2]` is a Motzkin parking function. -/
@[expose]
def motzkinPref4 : Fin 4 → Fin 4 :=
  ![0, 0, 1, 2]

/-- Verification that `![0, 0, 1, 2]` is a Motzkin parking function. -/
theorem isMotzkinParkingFunction_motzkinPref4 : IsMotzkinParkingFunction motzkinPref4 := by
  decide

/-- Negative witness on `Fin 3`: `![0, 0, 0]` is a parking function that is not Motzkin. -/
@[expose]
def nonMotzkinPref3 : Fin 3 → Fin 3 :=
  ![0, 0, 0]

/-- Verification that `![0, 0, 0]` is a classical parking function. -/
theorem isParkingFunction_nonMotzkinPref3 : IsParkingFunction nonMotzkinPref3 := by
  decide

/-- Verification that `![0, 0, 0]` is not a Motzkin parking function (three cars prefer `0`). -/
theorem not_isMotzkinParkingFunction_nonMotzkinPref3 :
    ¬ IsMotzkinParkingFunction nonMotzkinPref3 := by
  decide

/-! ### 2. Breakpoints and Prime Parking Functions -/

/-- Index `j : Fin n` (representing 1-indexed spot `j.1 + 1`) is a **breakpoint** of `p` if
precisely `j.1 + 1` cars prefer one of the first `j.1 + 1` spots (`≤ j`). -/
def IsBreakpoint {n : ℕ} (p : Fin n → Fin n) (j : Fin n) : Prop :=
  (Finset.univ.filter fun i : Fin n ↦ p i ≤ j).card = j.1 + 1

/-- Definitional unfolding of `IsBreakpoint`. -/
theorem isBreakpoint_def {n : ℕ} (p : Fin n → Fin n) (j : Fin n) :
    IsBreakpoint p j = ((Finset.univ.filter fun i : Fin n ↦ p i ≤ j).card = j.1 + 1) := by
  rfl

/-- Characterization of `IsBreakpoint`. -/
theorem isBreakpoint_iff {n : ℕ} {p : Fin n → Fin n} {j : Fin n} :
    IsBreakpoint p j ↔ (Finset.univ.filter fun i : Fin n ↦ p i ≤ j).card = j.1 + 1 :=
  Iff.rfl

/-- Decidability instance for `IsBreakpoint`. -/
instance instDecidableIsBreakpoint {n : ℕ} (p : Fin n → Fin n) (j : Fin n) :
    Decidable (IsBreakpoint p j) :=
  decidable_of_iff ((Finset.univ.filter fun i : Fin n ↦ p i ≤ j).card = j.1 + 1)
    isBreakpoint_iff.symm

/-- Permuting car preferences preserves breakpoints. -/
@[simp, grind =]
theorem isBreakpoint_comp_equiv {n : ℕ} (p : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    IsBreakpoint (p ∘ σ) j ↔ IsBreakpoint p j := by
  rw [isBreakpoint_iff, isBreakpoint_iff]
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ (p ∘ σ) i ≤ j).card =
        (Finset.univ.filter fun i : Fin n ↦ p i ≤ j).card := by
    refine Finset.card_equiv σ fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  rw [hcard]

/-- The final index `j` with `j.1 + 1 = n` is always a breakpoint. -/
theorem isBreakpoint_last {n : ℕ} (p : Fin n → Fin n) (j : Fin n) (hj : j.1 + 1 = n) :
    IsBreakpoint p j := by
  rw [isBreakpoint_iff]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ p i ≤ j) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, iff_true]
    exact Nat.le_of_lt_succ ((p i).isLt.trans_eq hj.symm)
  rw [hfilt, Finset.card_univ, Fintype.card_fin, hj]

/-- An index `j : Fin n` is a breakpoint of a parking function `p` if and only if the Łukasiewicz
path `pfToLuk p` hits height `0` after `j.1 + 1` steps. -/
theorem isBreakpoint_iff_prefixHeight_pfToLuk_eq_zero {n : ℕ} (p : ParkingFunction n)
    (j : Fin n) :
    IsBreakpoint p.1 j ↔ (pfToLuk p).prefixHeight (j.1 + 1) = 0 := by
  rw [isBreakpoint_iff, prefixHeight_pfToLuk_succ p j]
  have hge := isParkingFunction_iff.mp p.2 j
  omega

/-- A parking function `p : Fin n → Fin n` is **prime** if it has no breakpoints strictly before
index `n` (so its only breakpoint is at index `n`). -/
def IsPrimeParkingFunction {n : ℕ} (p : Fin n → Fin n) : Prop :=
  IsParkingFunction p ∧ ∀ j : Fin n, j.1 + 1 < n → ¬ IsBreakpoint p j

/-- Definitional unfolding of `IsPrimeParkingFunction`. -/
theorem isPrimeParkingFunction_def {n : ℕ} (p : Fin n → Fin n) :
    IsPrimeParkingFunction p =
      (IsParkingFunction p ∧ ∀ j : Fin n, j.1 + 1 < n → ¬ IsBreakpoint p j) := by
  rfl

/-- Characterization of `IsPrimeParkingFunction`. -/
theorem isPrimeParkingFunction_iff {n : ℕ} {p : Fin n → Fin n} :
    IsPrimeParkingFunction p ↔
      IsParkingFunction p ∧ ∀ j : Fin n, j.1 + 1 < n → ¬ IsBreakpoint p j :=
  Iff.rfl

/-- Decidability instance for `IsPrimeParkingFunction`. -/
instance instDecidableIsPrimeParkingFunction {n : ℕ} (p : Fin n → Fin n) :
    Decidable (IsPrimeParkingFunction p) :=
  decidable_of_iff (IsParkingFunction p ∧ ∀ j : Fin n, j.1 + 1 < n → ¬ IsBreakpoint p j)
    isPrimeParkingFunction_iff.symm

/-- Permuting car preferences preserves the prime parking function property. -/
@[simp, grind =]
theorem isPrimeParkingFunction_comp_equiv {n : ℕ} (p : Fin n → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    IsPrimeParkingFunction (p ∘ σ) ↔ IsPrimeParkingFunction p := by
  simp only [isPrimeParkingFunction_iff, isParkingFunction_comp_equiv, isBreakpoint_comp_equiv]

/-- The type of prime parking functions of length `n`. -/
abbrev PrimeParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsPrimeParkingFunction p }

/-- The type of non-decreasing prime parking functions of length `n`. -/
abbrev NonDecreasingPrimeParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsPrimeParkingFunction p ∧ Monotone p }

/-- A parking function `p` is prime if and only if its corresponding Łukasiewicz path `pfToLuk p`
is a prime Łukasiewicz path. -/
theorem isPrimeParkingFunction_iff_isPrimeLukasiewiczPath {n : ℕ} (p : ParkingFunction n) :
    IsPrimeParkingFunction p.1 ↔ IsPrimeLukasiewiczPath (pfToLuk p) := by
  rw [isPrimeParkingFunction_iff, isPrimeLukasiewiczPath_iff]
  simp only [p.2, true_and, isBreakpoint_iff_prefixHeight_pfToLuk_eq_zero p]
  constructor
  · intro h k hk0 hkn
    have hne := h ⟨k - 1, by omega⟩ (by dsimp; omega)
    have hkeq : (⟨k - 1, by omega⟩ : Fin n).1 + 1 = k := by dsimp; omega
    rw [hkeq] at hne
    omega
  · intro h j hjn h0
    have hpos := h (j.1 + 1) (Nat.succ_pos j.1) hjn
    omega

/-- Explicit bijection between non-decreasing prime parking functions of length `n` and prime
Łukasiewicz paths of length `n`, induced by `pfToLuk` and `lukToPF`. -/
def incPrimePFEquivPrimeLuk (n : ℕ) :
    NonDecreasingPrimeParkingFunction n ≃ PrimeLukasiewiczPath n where
  toFun p :=
    let hp : IsParkingFunction p.1 := (isPrimeParkingFunction_iff.mp p.2.1).1
    ⟨pfToLuk ⟨p.1, hp⟩,
      (isPrimeParkingFunction_iff_isPrimeLukasiewiczPath ⟨p.1, hp⟩).mp p.2.1⟩
  invFun ℓ :=
    let q := (lukToPF ℓ.1).toParkingFunction
    have hcoe : q.1 = (lukToPF ℓ.1).1 := NonDecreasingParkingFunction.toParkingFunction_coe _
    ⟨(lukToPF ℓ.1).1,
      ⟨(lukToPF ℓ.1).2.1, by
        have hpr := (isPrimeParkingFunction_iff_isPrimeLukasiewiczPath q).mpr
          (by simpa [q, pfToLuk_lukToPF] using ℓ.2)
        rw [hcoe] at hpr
        exact (isPrimeParkingFunction_iff.mp hpr).2⟩,
      (lukToPF ℓ.1).2.2⟩
  left_inv p := by
    dsimp only
    let q : NonDecreasingParkingFunction n :=
      ⟨p.1, (isPrimeParkingFunction_iff.mp p.2.1).1, p.2.2⟩
    have hcoe : q.toParkingFunction = ⟨p.1, (isPrimeParkingFunction_iff.mp p.2.1).1⟩ :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe q)
    have hval : (lukToPF (pfToLuk ⟨p.1, (isPrimeParkingFunction_iff.mp p.2.1).1⟩)).1 = p.1 := by
      rw [← hcoe]
      exact congrArg Subtype.val (lukToPF_pfToLuk q)
    exact Subtype.ext hval
  right_inv ℓ := by
    ext i
    dsimp only
    have hcoe :
        (⟨(lukToPF ℓ.1).1, (lukToPF ℓ.1).2.1⟩ : ParkingFunction n) =
          (lukToPF ℓ.1).toParkingFunction :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe (lukToPF ℓ.1)).symm
    rw [hcoe, pfToLuk_lukToPF ℓ.1]

/-- Underlying Łukasiewicz path of `incPrimePFEquivPrimeLuk n p`. -/
@[simp, grind =]
theorem incPrimePFEquivPrimeLuk_apply (n : ℕ) (p : NonDecreasingPrimeParkingFunction n) :
    (incPrimePFEquivPrimeLuk n p).1 = pfToLuk ⟨p.1, (isPrimeParkingFunction_iff.mp p.2.1).1⟩ := by
  rfl

/-- Underlying preference vector of `(incPrimePFEquivPrimeLuk n).symm ℓ`. -/
@[simp, grind =]
theorem incPrimePFEquivPrimeLuk_symm_apply_coe (n : ℕ) (ℓ : PrimeLukasiewiczPath n) :
    ((incPrimePFEquivPrimeLuk n).symm ℓ).1 = (lukToPF ℓ.1).1 := by
  rfl

private theorem monotone_apply_le_iff_lt_filter_card {n : ℕ} {f : Fin n → Fin n} (hf : Monotone f)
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
    have hcard_lt : (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < i.1).card = i.1 := by
      conv_rhs => rw [← Finset.card_range i.1]
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hcard_lt] at hle
    omega

/-- A non-decreasing sequence `p : Fin n → Fin n` is a prime parking function if and only if
`p i < i` for every `i : Fin n` with `0 < i.1` (which also forces `p 0 = 0` when `0 < n`). -/
theorem isPrimeParkingFunction_of_monotone_iff {n : ℕ} {p : Fin n → Fin n} (hmono : Monotone p) :
    IsPrimeParkingFunction p ↔ ∀ i : Fin n, 0 < i.1 → p i < i := by
  constructor
  · rintro ⟨hpf, hprime⟩ i hi
    let j : Fin n := ⟨i.1 - 1, by omega⟩
    have hjval : j.1 = i.1 - 1 := rfl
    have hjlt : j.1 + 1 < n := by omega
    have hge : j.1 + 1 ≤ (Finset.univ.filter fun k : Fin n ↦ p k ≤ j).card :=
      isParkingFunction_iff.mp hpf j
    have hne : (Finset.univ.filter fun k : Fin n ↦ p k ≤ j).card ≠ j.1 + 1 := hprime j hjlt
    have hle : p i ≤ j := (monotone_apply_le_iff_lt_filter_card hmono i j).mpr (by omega)
    have hval := Fin.le_iff_val_le_val.mp hle
    exact Fin.lt_def.mpr (by omega)
  · intro hlt
    have hpf : IsParkingFunction p := by
      refine (isParkingFunction_of_monotone_iff hmono).mpr fun i ↦ ?_
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi0_eq : i.1 = 0 := hi0
        have hn_pos : 1 ≤ n := by omega
        rcases eq_or_lt_of_le hn_pos with hn1 | hn2
        · have hlt1 : (p i : ℕ) < 1 := hn1.symm ▸ (p i).isLt
          exact Fin.le_iff_val_le_val.mpr (by omega)
        · have h1 := Fin.lt_def.mp (hlt ⟨1, hn2⟩ (by dsimp; omega))
          have hle1 := Fin.le_iff_val_le_val.mp
            (hmono (show i ≤ ⟨1, hn2⟩ from Fin.le_iff_val_le_val.mpr (by omega)))
          dsimp at h1
          exact Fin.le_iff_val_le_val.mpr (by omega)
      · exact (hlt i hipos).le
    refine ⟨hpf, fun j hjn hbp ↦ ?_⟩
    let i : Fin n := ⟨j.1 + 1, hjn⟩
    have hival : i.1 = j.1 + 1 := rfl
    have hlt_val : (p i : ℕ) < i.1 := Fin.lt_def.mp (hlt i (by omega))
    have hpi_le : p i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
    have hcard_gt := (monotone_apply_le_iff_lt_filter_card hmono i j).mp hpi_le
    rw [isBreakpoint_iff] at hbp
    omega

/-- Dropping the first coordinate `(p_1, …, p_n) ↦ (p_2, …, p_n)` gives an explicit bijection
from non-decreasing prime parking functions of length `n > 0` to non-decreasing parking functions
of length `n - 1`. -/
def incPrimePFEquivPredIncPF {n : ℕ} (hn : 0 < n) :
    NonDecreasingPrimeParkingFunction n ≃ NonDecreasingParkingFunction (n - 1) where
  toFun p :=
    let hlt := (isPrimeParkingFunction_of_monotone_iff p.2.2).mp p.2.1
    let q : Fin (n - 1) → Fin (n - 1) := fun i ↦
      ⟨(p.1 ⟨i.1 + 1, by omega⟩).1, by
        have hi := Fin.lt_def.mp (hlt ⟨i.1 + 1, by omega⟩ (by dsimp; omega))
        dsimp at hi
        omega⟩
    have hq_mono : Monotone q := fun i j hij ↦ Fin.mk_le_mk.mpr
      (Fin.le_iff_val_le_val.mp (p.2.2 (Fin.mk_le_mk.mpr (Nat.add_le_add_right hij 1))))
    ⟨q,
      (isParkingFunction_of_monotone_iff hq_mono).mpr fun i ↦ by
        have hi := Fin.lt_def.mp (hlt ⟨i.1 + 1, by omega⟩ (by dsimp; omega))
        dsimp at hi
        exact Fin.mk_le_mk.mpr (by omega),
      hq_mono⟩
  invFun q :=
    let p : Fin n → Fin n := fun i ↦
      if h : i.1 = 0 then ⟨0, hn⟩ else ⟨(q.1 ⟨i.1 - 1, by omega⟩).1, by omega⟩
    have hp_mono : Monotone p := by
      intro i j hij
      dsimp [p]
      split_ifs with hi0 hj0 hj0
      · exact le_rfl
      · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
      · omega
      · exact Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (q.2.2 (Fin.mk_le_mk.mpr (by omega))))
    ⟨p,
      ⟨(isPrimeParkingFunction_of_monotone_iff hp_mono).mpr fun i hipos ↦ by
        dsimp [p]
        simp only [Nat.ne_of_gt hipos, ↓reduceDIte]
        have hqi := Fin.le_iff_val_le_val.mp
          ((isParkingFunction_of_monotone_iff q.2.2).mp q.2.1 ⟨i.1 - 1, by omega⟩)
        exact Fin.lt_def.mpr (by dsimp at hqi ⊢; omega),
       hp_mono⟩⟩
  left_inv p := by
    ext i
    dsimp only
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · simp only [hi0, ↓reduceDIte]
      have hle := Fin.le_iff_val_le_val.mp
        ((isParkingFunction_of_monotone_iff p.2.2).mp
          (isPrimeParkingFunction_iff.mp p.2.1).1 i)
      omega
    · simp only [Nat.ne_of_gt hipos, ↓reduceDIte]
      have hi_succ : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hi_succ]
  right_inv q := by
    ext i
    dsimp only
    simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceDIte]
    congr 1

/-- Coordinate evaluation of `incPrimePFEquivPredIncPF`. -/
@[simp, grind =]
theorem incPrimePFEquivPredIncPF_apply {n : ℕ} (hn : 0 < n)
    (p : NonDecreasingPrimeParkingFunction n) (i : Fin (n - 1)) :
    ((incPrimePFEquivPredIncPF hn p).1 i : ℕ) = (p.1 ⟨i.1 + 1, by omega⟩ : ℕ) := by
  rfl

/-- For `n > 0`, the number of non-decreasing prime parking functions of length `n` equals
`catalan (n - 1)`. -/
theorem card_nonDecreasingPrimeParkingFunction {n : ℕ} (hn : 0 < n) :
    Fintype.card (NonDecreasingPrimeParkingFunction n) = catalan (n - 1) := by
  rw [Fintype.card_congr (incPrimePFEquivPredIncPF hn), card_nonDecreasingParkingFunction (n - 1)]

/-- For `n ≥ 2`, the bijection `incPrimePFEquivPrimeLuk` intertwines dropping the first car
preference (`incPrimePFEquivPredIncPF`) with decreasing the first step by `1` and deleting the
final `-1` step (`primeLukEquivPredLuk`). -/
theorem primeLukEquivPredLuk_comp_incPrimePFEquivPrimeLuk {n : ℕ} (hn : 2 ≤ n)
    (p : NonDecreasingPrimeParkingFunction n) :
    primeLukEquivPredLuk hn (incPrimePFEquivPrimeLuk n p) =
      incPFEquivLuk (n - 1) (incPrimePFEquivPredIncPF (by omega) p) := by
  have hp0 : p.1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have h0 := Fin.le_iff_val_le_val.mp
      ((isParkingFunction_of_monotone_iff p.2.2).mp
        (isPrimeParkingFunction_iff.mp p.2.1).1 ⟨0, by omega⟩)
    ext
    dsimp at h0 ⊢
    omega
  ext i
  rw [steps_primeLukEquivPredLuk, incPrimePFEquivPrimeLuk_apply, incPFEquivLuk_apply]
  simp only [steps_pfToLuk, NonDecreasingParkingFunction.toParkingFunction_coe]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simp only [hi0, ↓reduceIte]
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have hcard :
        prefCount p.1 ⟨0, by omega⟩ =
          prefCount (incPrimePFEquivPredIncPF (by omega) p).1 ⟨0, by omega⟩ + 1 := by
      rw [prefCount_def, prefCount_def]
      let emb : Fin (n - 1) ↪ Fin n :=
        ⟨fun r ↦ ⟨r.1 + 1, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h))⟩
      have hsplit :
          (Finset.univ.filter fun k : Fin n ↦ p.1 k = ⟨0, by omega⟩) =
            insert ⟨0, by omega⟩
              ((Finset.univ.filter fun r : Fin (n - 1) ↦
                  (incPrimePFEquivPredIncPF (by omega) p).1 r = ⟨0, by omega⟩).map emb) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, emb]
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk_eq]
          simp [hp0]
        · constructor
          · intro hpk
            refine Or.inr ⟨⟨k.1 - 1, by omega⟩, ?_, ?_⟩
            · ext
              rw [incPrimePFEquivPredIncPF_apply]
              have hk_succ : (⟨(k.1 - 1) + 1, by omega⟩ : Fin n) = k := by
                ext; dsimp; omega
              rw [hk_succ, hpk]
            · ext; exact Nat.sub_add_cancel hkpos
          · rintro (rfl | ⟨r, hr, rfl⟩)
            · omega
            · ext
              have hval := congrArg Fin.val hr
              rw [incPrimePFEquivPredIncPF_apply] at hval
              exact hval
      rw [hsplit, Finset.card_insert_of_notMem (by simp [emb, Fin.ext_iff]), Finset.card_map]
    omega
  · simp only [Nat.ne_of_gt hipos, ↓reduceIte]
    have hcard :
        prefCount p.1 ⟨i.1, by omega⟩ =
          prefCount (incPrimePFEquivPredIncPF (by omega) p).1 i := by
      rw [prefCount_def, prefCount_def]
      refine Finset.card_bij
        (fun k hk ↦ ⟨k.1 - 1, by
          have hpk := (Finset.mem_filter.mp hk).2
          have hk_ne : k ≠ ⟨0, by omega⟩ := fun h0 ↦ by
            rw [h0, hp0] at hpk
            have hv := Fin.mk.inj hpk
            omega
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun hk0 ↦ hk_ne (Fin.ext hk0)
          omega⟩)
        (fun k hk ↦ by
          have hpk := (Finset.mem_filter.mp hk).2
          have hk_ne : k ≠ ⟨0, by omega⟩ := fun h0 ↦ by
            rw [h0, hp0] at hpk
            have hv := Fin.mk.inj hpk
            omega
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun hk0 ↦ hk_ne (Fin.ext hk0)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext
          rw [incPrimePFEquivPredIncPF_apply]
          have hk_succ : (⟨(k.1 - 1) + 1, by omega⟩ : Fin n) = k := by
            ext; dsimp; omega
          rw [hk_succ, hpk])
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have hpk₁ := (Finset.mem_filter.mp hk₁).2
          have hpk₂ := (Finset.mem_filter.mp hk₂).2
          have hk₁_ne : k₁ ≠ ⟨0, by omega⟩ := fun h0 ↦ by
            rw [h0, hp0] at hpk₁
            have hv := Fin.mk.inj hpk₁
            omega
          have hk₂_ne : k₂ ≠ ⟨0, by omega⟩ := fun h0 ↦ by
            rw [h0, hp0] at hpk₂
            have hv := Fin.mk.inj hpk₂
            omega
          have hk₁_pos : 0 < k₁.1 := Nat.pos_of_ne_zero fun hk0 ↦ hk₁_ne (Fin.ext hk0)
          have hk₂_pos : 0 < k₂.1 := Nat.pos_of_ne_zero fun hk0 ↦ hk₂_ne (Fin.ext hk0)
          have hval := Fin.mk.inj heq
          exact Fin.ext (by omega))
        (fun r hr ↦ by
          have hpr := congrArg Fin.val (Finset.mem_filter.mp hr).2
          rw [incPrimePFEquivPredIncPF_apply] at hpr
          refine ⟨⟨r.1 + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩, ?_⟩
          ext; dsimp)
    omega

/-- Non-degenerate positive witness on `Fin 4`: `![0, 0, 1, 1]` is a prime parking function. -/
@[expose]
def primePref4 : Fin 4 → Fin 4 :=
  ![0, 0, 1, 1]

/-- Verification that `![0, 0, 1, 1]` is a prime parking function. -/
theorem isPrimeParkingFunction_primePref4 : IsPrimeParkingFunction primePref4 := by
  decide

/-- Negative witness on `Fin 3`: `![0, 1, 2]` is a parking function that is not prime. -/
@[expose]
def nonPrimePref3 : Fin 3 → Fin 3 :=
  ![0, 1, 2]

/-- Verification that `![0, 1, 2]` is a classical parking function. -/
theorem isParkingFunction_nonPrimePref3 : IsParkingFunction nonPrimePref3 := by
  decide

/-- Verification that `![0, 1, 2]` is not a prime parking function (it has breakpoints at `0`
and `1`). -/
theorem not_isPrimeParkingFunction_nonPrimePref3 :
    ¬ IsPrimeParkingFunction nonPrimePref3 := by
  decide

/-! ### 3. Unit-Interval Parking Functions -/

/-- The type of unit-interval parking functions of length `n`. -/
abbrev UnitIntervalParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsUnitIntervalParkingFunction p }

/-- The type of non-decreasing unit-interval parking functions of length `n`. -/
abbrev NonDecreasingUnitIntervalParkingFunction (n : ℕ) : Type :=
  { p : Fin n → Fin n // IsUnitIntervalParkingFunction p ∧ Monotone p }

/-- A parking function `p` is unit-interval if and only if `maxDisplacement p.2 ≤ 1`. -/
theorem isUnitIntervalParkingFunction_iff_maxDisplacement_le_one {n : ℕ} (p : ParkingFunction n) :
    IsUnitIntervalParkingFunction p.1 ↔ maxDisplacement p.2 ≤ 1 := by
  rw [isUnitIntervalParkingFunction_iff_carDisplacement_le_one p.2, maxDisplacement_le_iff]

/-- A parking function `p` is unit-interval if and only if every car `i` parks either in its
preferred spot `p i` or in `p i + 1`. -/
theorem isUnitIntervalParkingFunction_iff_outcome_mem {n : ℕ} (p : ParkingFunction n) :
    IsUnitIntervalParkingFunction p.1 ↔
      ∀ i : Fin n, (parkingOutcome p.2 i : ℕ) = (p.1 i : ℕ) ∨
        (parkingOutcome p.2 i : ℕ) = (p.1 i : ℕ) + 1 := by
  rw [isUnitIntervalParkingFunction_iff_carDisplacement_le_one p.2]
  refine forall_congr' fun i ↦ ?_
  have hle := Fin.le_iff_val_le_val.mp (le_parkingOutcome p.2 i)
  rw [carDisplacement_def]
  omega

/-- Every unit-interval parking function is a Motzkin parking function (at most two cars can
prefer any given spot). -/
theorem isMotzkinParkingFunction_of_isUnitIntervalParkingFunction {n : ℕ} {p : Fin n → Fin n}
    (hupf : IsUnitIntervalParkingFunction p) : IsMotzkinParkingFunction p :=
  ⟨hupf.isParkingFunction, prefCount_le_two_of_isUnitIntervalParkingFunction hupf⟩

/-- For any unit-interval parking function `p`, the corresponding Łukasiewicz path `pfToLuk p` has
height at most `1` (hence is a `$1$-Motzkin` path). -/
theorem lukHeight_pfToLuk_le_one_of_unitInterval {n : ℕ} (p : ParkingFunction n)
    (hupf : IsUnitIntervalParkingFunction p.1) :
    lukHeight (pfToLuk p) ≤ 1 :=
  (height_pfToLuk_le_maxDisplacement p).trans
    ((isUnitIntervalParkingFunction_iff_maxDisplacement_le_one p).mp hupf)

/-- A non-decreasing parking function `p` is unit-interval if and only if `pfToLuk` maps it to a
Łukasiewicz path of height at most `1`. -/
theorem isUnitIntervalParkingFunction_of_monotone_iff_lukHeight_le_one {n : ℕ}
    (p : NonDecreasingParkingFunction n) :
    IsUnitIntervalParkingFunction p.1 ↔ lukHeight (pfToLuk p.toParkingFunction) ≤ 1 := by
  rw [isUnitIntervalParkingFunction_iff_maxDisplacement_le_one ⟨p.1, p.2.1⟩,
    maxDisplacement_eq_height_pfToLuk p]

/-- Explicit bijection between non-decreasing unit-interval parking functions of length `n` and
`$1$-Motzkin` paths of length `n`. -/
def incUPFEquivOneMotzkin (n : ℕ) :
    NonDecreasingUnitIntervalParkingFunction n ≃ OneMotzkinPath n where
  toFun p :=
    (oneMotzkinEquivHeightLeOne n).symm
      ⟨pfToLuk ⟨p.1, p.2.1.isParkingFunction⟩,
        lukHeight_pfToLuk_le_one_of_unitInterval ⟨p.1, p.2.1.isParkingFunction⟩ p.2.1⟩
  invFun m :=
    ⟨(lukToPF m.1.1).1,
      ⟨(isUnitIntervalParkingFunction_of_monotone_iff_lukHeight_le_one (lukToPF m.1.1)).mpr
          (by simpa [pfToLuk_lukToPF] using m.2),
       (lukToPF m.1.1).2.2⟩⟩
  left_inv p := by
    refine Subtype.ext ?_
    dsimp only
    rw [coe_oneMotzkinEquivHeightLeOne_symm]
    let q : NonDecreasingParkingFunction n := ⟨p.1, p.2.1.isParkingFunction, p.2.2⟩
    have hcoe : (⟨p.1, p.2.1.isParkingFunction⟩ : ParkingFunction n) = q.toParkingFunction :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe q).symm
    change (lukToPF (pfToLuk ⟨p.1, p.2.1.isParkingFunction⟩)).1 = p.1
    rw [hcoe]
    exact congrArg Subtype.val (lukToPF_pfToLuk q)
  right_inv m := by
    ext i
    dsimp only
    rw [coe_oneMotzkinEquivHeightLeOne_symm]
    let q := lukToPF m.1.1
    have hcoe : (⟨q.1, q.2.1⟩ : ParkingFunction n) = q.toParkingFunction :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe q).symm
    have hpf : pfToLuk ⟨q.1, q.2.1⟩ = m.1.1 := by
      rw [hcoe]
      exact pfToLuk_lukToPF m.1.1
    exact congrFun (congrArg LukasiewiczPath.steps hpf) i

/-- Underlying Łukasiewicz path of `incUPFEquivOneMotzkin n p`. -/
@[simp, grind =]
theorem incUPFEquivOneMotzkin_apply (n : ℕ) (p : NonDecreasingUnitIntervalParkingFunction n) :
    (incUPFEquivOneMotzkin n p).1.1 = pfToLuk ⟨p.1, p.2.1.isParkingFunction⟩ := by
  dsimp [incUPFEquivOneMotzkin]
  rw [coe_oneMotzkinEquivHeightLeOne_symm]

/-- Underlying preference vector of `(incUPFEquivOneMotzkin n).symm m`. -/
@[simp, grind =]
theorem incUPFEquivOneMotzkin_symm_apply_coe (n : ℕ) (m : OneMotzkinPath n) :
    ((incUPFEquivOneMotzkin n).symm m).1 = (lukToPF m.1.1).1 := by
  rfl

/-- A non-decreasing sequence `p : Fin n → Fin n` is a unit-interval parking function if and only
if `p 0 = 0` and `(p i : ℕ) ∈ {i.1 - 1, i.1}` for every `i : Fin n`. -/
theorem isUnitIntervalParkingFunction_of_monotone_iff {n : ℕ} {p : Fin n → Fin n}
    (hmono : Monotone p) :
    IsUnitIntervalParkingFunction p ↔
      ∀ i : Fin n, (p i : ℕ) = i.1 ∨ (p i : ℕ) + 1 = i.1 := by
  rw [Combinatorics.isUnitIntervalParkingFunction_iff_of_monotone hmono]
  refine forall_congr' fun i ↦ ?_
  have hle : p i ≤ i ↔ (p i : ℕ) ≤ i.1 := Fin.le_iff_val_le_val
  omega

/-- For `n > 0`, the number of non-decreasing unit-interval parking functions of length `n`
equals `2 ^ (n - 1)`. -/
theorem card_nonDecreasingUnitIntervalParkingFunction {n : ℕ} (hn : 0 < n) :
    Fintype.card (NonDecreasingUnitIntervalParkingFunction n) = 2 ^ (n - 1) := by
  rw [Fintype.card_congr (incUPFEquivOneMotzkin n), card_oneMotzkinPath hn]

/-! ### 4. Non-Permutation-Invariance Counterexample on `Fin 3` -/

/-- Zero-indexed preference vector `![0, 0, 1]` representing the 1-indexed unit-interval parking
function `(1, 1, 2) ∈ UPF_3`. -/
@[expose]
def unitIntervalMotzkinPref3 : Fin 3 → Fin 3 :=
  ![0, 0, 1]

/-- Verification that `![0, 0, 1]` is a unit-interval parking function. -/
theorem isUnitIntervalParkingFunction_unitIntervalMotzkinPref3 :
    IsUnitIntervalParkingFunction unitIntervalMotzkinPref3 := by
  decide

/-- Zero-indexed preference vector `![0, 1, 0]` representing the 1-indexed parking function
`p = (1, 2, 1) ∈ PF_3` which is not unit-interval yet maps to a `$1$-Motzkin` path. -/
@[expose]
def nonUnitIntervalMotzkinPref3 : Fin 3 → Fin 3 :=
  ![0, 1, 0]

/-- Definitional unfolding of `nonUnitIntervalMotzkinPref3`. -/
theorem nonUnitIntervalMotzkinPref3_def : nonUnitIntervalMotzkinPref3 = ![0, 1, 0] :=
  rfl

/-- Verification that `![0, 1, 0]` is a parking function. -/
theorem isParkingFunction_nonUnitIntervalMotzkinPref3 :
    IsParkingFunction nonUnitIntervalMotzkinPref3 := by
  decide

/-- Bundled parking function for `(1, 2, 1) ∈ PF_3`. -/
@[expose]
def nonUnitIntervalMotzkinPF3 : ParkingFunction 3 :=
  ⟨nonUnitIntervalMotzkinPref3, isParkingFunction_nonUnitIntervalMotzkinPref3⟩

/-- Definitional unfolding of `nonUnitIntervalMotzkinPF3`. -/
theorem nonUnitIntervalMotzkinPF3_def :
    nonUnitIntervalMotzkinPF3 =
      ⟨nonUnitIntervalMotzkinPref3, isParkingFunction_nonUnitIntervalMotzkinPref3⟩ :=
  rfl

/-- Swapping cars `1` and `2` turns `unitIntervalMotzkinPref3 = ![0, 0, 1]` into
`nonUnitIntervalMotzkinPref3 = ![0, 1, 0]`. -/
theorem unitIntervalMotzkinPref3_comp_swap :
    unitIntervalMotzkinPref3 ∘ Equiv.swap (1 : Fin 3) 2 = nonUnitIntervalMotzkinPref3 := by
  ext i
  fin_cases i <;> decide

/-- Pointwise sequential parking outcome for `nonUnitIntervalMotzkinPref3`: `(0, 1, 2)`. -/
@[simp, grind =]
theorem parkingOutcome_nonUnitIntervalMotzkinPref3_apply (i : Fin 3) :
    parkingOutcome isParkingFunction_nonUnitIntervalMotzkinPref3 i =
      (![0, 1, 2] : Fin 3 → Fin 3) i := by
  fin_cases i <;>
    exact parkingOutcome_eq_of_parkCar?_eq_some isParkingFunction_nonUnitIntervalMotzkinPref3
      (by decide)

/-- Car `3` (index `2`) in `![0, 1, 0]` has displacement `2`, so the displacement vector is
`![0, 0, 2]`. -/
theorem carDisplacement_nonUnitIntervalMotzkinPref3 :
    carDisplacement isParkingFunction_nonUnitIntervalMotzkinPref3 = ![0, 0, 2] := by
  ext i
  rw [carDisplacement_def, parkingOutcome_nonUnitIntervalMotzkinPref3_apply]
  fin_cases i <;> decide

/-- Verification that `![0, 1, 0]` is not a unit-interval parking function. -/
theorem not_isUnitIntervalParkingFunction_nonUnitIntervalMotzkinPref3 :
    ¬ IsUnitIntervalParkingFunction nonUnitIntervalMotzkinPref3 := by
  decide

/-- Unit-interval parking functions are not permutation invariant on `Fin 3`. -/
theorem not_perm_invariant_unitIntervalParkingFunction :
    ∃ (p : Fin 3 → Fin 3) (σ : Equiv.Perm (Fin 3)),
      IsUnitIntervalParkingFunction p ∧ ¬ IsUnitIntervalParkingFunction (p ∘ σ) :=
  ⟨unitIntervalMotzkinPref3, Equiv.swap (1 : Fin 3) 2,
    isUnitIntervalParkingFunction_unitIntervalMotzkinPref3,
    unitIntervalMotzkinPref3_comp_swap ▸
      not_isUnitIntervalParkingFunction_nonUnitIntervalMotzkinPref3⟩

/-- Verification that `pfToLuk` maps `(1, 2, 1)` to the Łukasiewicz path with step word
`(1, 0, -1)`. -/
theorem steps_pfToLuk_nonUnitIntervalMotzkinPF3 :
    (pfToLuk nonUnitIntervalMotzkinPF3).steps = ![1, 0, -1] := by
  ext i
  fin_cases i <;> (rw [steps_pfToLuk, prefCount_def]; decide)

/-- The `$1$-Motzkin` path of length `3` with step word `(1, 0, -1)`. -/
@[expose]
def nonUnitIntervalOneMotzkin3 : OneMotzkinPath 3 :=
  let ℓ : LukasiewiczPath 3 :=
    { steps := ![1, 0, -1]
      step_ge := by decide
      prefix_nonneg := fun k hk ↦ by
        revert hk
        revert k
        decide
      final_zero := by decide }
  ⟨⟨ℓ, by decide⟩, (lukHeight_le_iff ℓ 1).mpr fun k hk ↦ by revert hk k; decide⟩

/-- `pfToLuk nonUnitIntervalMotzkinPF3` equals the underlying Łukasiewicz path of
`nonUnitIntervalOneMotzkin3`. -/
@[simp]
theorem pfToLuk_nonUnitIntervalMotzkinPF3 :
    pfToLuk nonUnitIntervalMotzkinPF3 = nonUnitIntervalOneMotzkin3.1.1 := by
  ext i
  rw [steps_pfToLuk_nonUnitIntervalMotzkinPF3]
  rfl

/-- Verification that `pfToLuk (1, 2, 1)` has height at most `1` (making it a `$1$-Motzkin` path),
demonstrating that unit-interval parking functions are not permutation invariant. -/
theorem lukHeight_pfToLuk_nonUnitIntervalMotzkinPF3_le_one :
    lukHeight (pfToLuk nonUnitIntervalMotzkinPF3) ≤ 1 := by
  rw [pfToLuk_nonUnitIntervalMotzkinPF3]
  exact nonUnitIntervalOneMotzkin3.2

/-- Explicit step labelling of `nonUnitIntervalOneMotzkin3` assigning `{0, 2}` to step `0`,
`{1}` to step `1`, and `∅` to step `2`. -/
@[expose]
def nonUnitIntervalStepLabelling3 : LukasiewiczStepLabelling nonUnitIntervalOneMotzkin3.1.1 where
  label := ![{0, 2}, {1}, ∅]
  card_label := by decide
  pairwise_disjoint := by decide
  biUnion_eq_univ := by decide

/-- `lukasiewiczStepLabellingEquivFiber` maps `nonUnitIntervalStepLabelling3` to
`nonUnitIntervalMotzkinPF3`. -/
theorem lukasiewiczStepLabellingEquivFiber_nonUnitIntervalStepLabelling3 :
    (lukasiewiczStepLabellingEquivFiber nonUnitIntervalOneMotzkin3.1.1
      nonUnitIntervalStepLabelling3).1 = nonUnitIntervalMotzkinPF3 := by
  have h :
      lukasiewiczStepLabellingEquivFiber nonUnitIntervalOneMotzkin3.1.1
        nonUnitIntervalStepLabelling3 =
        ⟨nonUnitIntervalMotzkinPF3, pfToLuk_nonUnitIntervalMotzkinPF3⟩ := by
    rw [← Equiv.eq_symm_apply]
    refine LukasiewiczStepLabelling.ext (funext fun j ↦ ?_)
    fin_cases j <;> (rw [lukasiewiczStepLabellingEquivFiber_symm_apply_label]; decide)
  exact congrArg Subtype.val h

/-- The step labelling `nonUnitIntervalStepLabelling3` of the `$1$-Motzkin` path `(1, 0, -1)`
produces a parking function that is not unit-interval. -/
theorem not_isUnitInterval_of_nonUnitIntervalStepLabelling3 :
    ¬ IsUnitIntervalParkingFunction
      (lukasiewiczStepLabellingEquivFiber nonUnitIntervalOneMotzkin3.1.1
        nonUnitIntervalStepLabelling3).1.1 := by
  rw [lukasiewiczStepLabellingEquivFiber_nonUnitIntervalStepLabelling3]
  exact not_isUnitIntervalParkingFunction_nonUnitIntervalMotzkinPref3

end Papers.arxiv_2403_17438
