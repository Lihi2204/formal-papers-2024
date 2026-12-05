module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences in several variables with congruence restrictions", arXiv:2403.01914,
   https://arxiv.org/abs/2403.01914, DOI: https://doi.org/10.1007/s00605-026-02221-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01914.IntCongruences
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Worked Integer Examples (Sections 4.2 and 4.4)

This module formalizes the three worked integer examples from Babu, Bera, and Sury
(Sections 4.2 and 4.4), under standard Lean axioms:

1. **Section 4.2 Example (i)**: the 2-variable, 2-equation system `2x₁ + 2x₂ ≡ 2 (mod 12)`,
   `5x₁ + 7x₂ ≡ 1 (mod 35)` (`ex1Mod`, `ex1Coeff`, `ex1Rhs`), comparing the Theorem 2 count
   (`ex1_card_via_thm2`) with the scaled system (`ex1_scaled_iff`) and Smith normal form
   (`ex1U_det`, `ex1V_det`, `ex1_snf`, `ex1_inv_dvd`, `ex1_butson_stewart_count`).
2. **Section 4.2 Example (ii)**: the 3-variable, 3-equation system modulo `9, 16, 5` (`ex2Mod`,
   `ex2Coeff`, `ex2Rhs`), comparing the Theorem 2 count `3110400` (`ex2_card_via_thm2`) with the
   scaled system (`ex2_scaled_iff`) and Smith normal form (`ex2U_det`, `ex2V_det`, `ex2_snf`,
   `ex2_inv_dvd`, `ex2_butson_stewart_count`).
3. **Section 4.4 Example**: the restricted system `X₁ + 2X₂ ≡ 7 (mod 15)`,
   `3X₁ + X₂ ≡ 9 (mod 14)` with `(X₁, 15) = 5`, `(X₁, 14) = 2`, `(X₂, 15) = 3`, `(X₂, 14) = 7`
   (`ex3Mod`, `ex3Coeff`, `ex3Rhs`, `ex3Restr`), verifying all 16 rows of the Ramanujan-sum
   table modulo `210` (`ex3_ramanujan_sum_table`), uniqueness from Theorem 3 (`ex3_card_via_thm3`),
   and the first-principles algebraic derivation (`ex3_first_principles_eq`).
-/

public section

namespace Papers.arxiv_2403_01914

open scoped ArithmeticFunction.Moebius BigOperators

private lemma zmod_mul_eq_iff {c m : ℕ} (hc : c ≠ 0) (u v : ℤ) :
    (((c : ℤ) * u : ℤ) : ZMod (c * m)) = (((c : ℤ) * v : ℤ) : ZMod (c * m)) ↔
      (u : ZMod m) = (v : ZMod m) := by
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd,
    Int.modEq_iff_dvd, Nat.cast_mul, ← mul_sub]
  exact Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hc)

private lemma intRamanujanSum_prime {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ZMod.intRamanujanSum p a = if (p : ℤ) ∣ a then (p : ℤ) - 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := ZMod.ramanujanSum_prime (p := p) (a : ZMod p)
  rw [ZMod.ramanujanSum_intCast_eq_intRamanujanSum] at h
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  apply Int.cast_injective (α := ℂ)
  rw [h]
  split_ifs
  · simp [Nat.cast_sub hp.pos]
  · simp

private lemma intRamanujanSum_two (a : ℤ) :
    ZMod.intRamanujanSum 2 a = if (2 : ℤ) ∣ a then 1 else -1 := by
  rw [intRamanujanSum_prime Nat.prime_two a]; norm_num

private lemma intRamanujanSum_three (a : ℤ) :
    ZMod.intRamanujanSum 3 a = if (3 : ℤ) ∣ a then 2 else -1 := by
  rw [intRamanujanSum_prime Nat.prime_three a]; norm_num

private lemma intRamanujanSum_five (a : ℤ) :
    ZMod.intRamanujanSum 5 a = if (5 : ℤ) ∣ a then 4 else -1 := by
  rw [intRamanujanSum_prime (by decide) a]; norm_num

private lemma intRamanujanSum_seven (a : ℤ) :
    ZMod.intRamanujanSum 7 a = if (7 : ℤ) ∣ a then 6 else -1 := by
  rw [intRamanujanSum_prime (by decide) a]; norm_num

/-! ### Section 4.2, Example (i) -/

/-- Moduli `![12, 35]` for Section 4.2 Example (i). -/
@[expose] def ex1Mod : Fin 2 → ℕ := ![12, 35]

/-- Unfolded definition of `ex1Mod`. -/
theorem ex1Mod_def : ex1Mod = ![12, 35] := by rfl

/-- Pointwise evaluation of `ex1Mod`. -/
@[simp] theorem ex1Mod_apply (i : Fin 2) : ex1Mod i = ![12, 35] i := by rfl

/-- Product of the moduli in Section 4.2 Example (i) equals `420`. -/
theorem ex1Mod_prod : ∏ i, ex1Mod i = 420 := by decide

/-- Nonzero instance for `∏ i, ex1Mod i`. -/
instance instNeZeroProdEx1Mod : NeZero (∏ i, ex1Mod i) := ⟨by decide⟩

/-- Coefficient matrix `![![2, 2], ![5, 7]]` for Section 4.2 Example (i). -/
def ex1Coeff : Fin 2 → Fin 2 → ℤ := ![![2, 2], ![5, 7]]

/-- Unfolded definition of `ex1Coeff`. -/
theorem ex1Coeff_def : ex1Coeff = ![![2, 2], ![5, 7]] := by rfl

/-- Pointwise evaluation of `ex1Coeff`. -/
@[simp] theorem ex1Coeff_apply (i j : Fin 2) : ex1Coeff i j = ![![2, 2], ![5, 7]] i j := by rfl

/-- Right-hand side vector `![2, 1]` for Section 4.2 Example (i). -/
def ex1Rhs : Fin 2 → ℤ := ![2, 1]

/-- Unfolded definition of `ex1Rhs`. -/
theorem ex1Rhs_def : ex1Rhs = ![2, 1] := by rfl

/-- Pointwise evaluation of `ex1Rhs`. -/
@[simp] theorem ex1Rhs_apply (i : Fin 2) : ex1Rhs i = ![2, 1] i := by rfl

/-- Exact solution count `840` for Section 4.2 Example (i) via Theorem 2
(`card_linearCongSysFinset`). -/
theorem ex1_card_via_thm2 : (linearCongSysFinset ex1Mod ex1Coeff ex1Rhs).card = 840 := by
  have hcop : Pairwise (Function.onFun Nat.Coprime ex1Mod) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hb : ∀ i,
      (Nat.gcd (Finset.univ.gcd fun j ↦ (ex1Coeff i j).natAbs) (ex1Mod i) : ℤ) ∣
        ex1Rhs i := fun i ↦ by fin_cases i <;> decide
  rw [card_linearCongSysFinset (by decide) ex1Mod hcop ex1Coeff ex1Rhs hb]
  decide

/-- Scaled matrix `!![70, 70; 60, 84]` modulo `420` for Section 4.2 Example (i). -/
def ex1Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![70, 70; 60, 84]

/-- Unfolded definition of `ex1Matrix`. -/
theorem ex1Matrix_def : ex1Matrix = !![70, 70; 60, 84] := by rfl

/-- Pointwise evaluation of `ex1Matrix`. -/
@[simp] theorem ex1Matrix_apply (i j : Fin 2) : ex1Matrix i j = ![![70, 70], ![60, 84]] i j := by
  rfl

/-- Scaled right-hand side `![70, 12]` modulo `420` for Section 4.2 Example (i). -/
def ex1ScaledRhs : Fin 2 → ℤ := ![70, 12]

/-- Unfolded definition of `ex1ScaledRhs`. -/
theorem ex1ScaledRhs_def : ex1ScaledRhs = ![70, 12] := by rfl

/-- Pointwise evaluation of `ex1ScaledRhs`. -/
@[simp] theorem ex1ScaledRhs_apply (i : Fin 2) : ex1ScaledRhs i = ![70, 12] i := by rfl

/-- Equivalence between the original system modulo `(12, 35)` and the scaled matrix congruence
modulo `420` in Section 4.2 Example (i). -/
theorem ex1_scaled_iff (x : Fin 2 → ZMod 420) :
    x ∈ linearCongSysFinset ex1Mod ex1Coeff ex1Rhs ↔
      ∀ i, ((ex1Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) i : ℤ) : ZMod 420) =
        (ex1ScaledRhs i : ZMod 420) := by
  have hmem : x ∈ linearCongSysFinset ex1Mod ex1Coeff ex1Rhs ↔
      ∀ i, ((∑ j, ex1Coeff i j * ((x j).val : ℤ) : ℤ) : ZMod (ex1Mod i)) =
        (ex1Rhs i : ZMod (ex1Mod i)) :=
    mem_linearCongSysFinset
  rw [hmem]
  refine forall_congr' fun i ↦ ?_
  fin_cases i <;> dsimp
  · have hmul : ex1Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) 0 =
        (35 : ℤ) * (∑ j : Fin 2, ex1Coeff 0 j * ((x j).val : ℤ)) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex1Matrix, ex1Coeff]; ring
    have hrhs : ex1ScaledRhs 0 = (35 : ℤ) * ex1Rhs 0 := by decide
    rw [hmul, hrhs]
    exact (zmod_mul_eq_iff (c := 35) (m := 12) (by decide) _ _).symm
  · have hmul : ex1Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) 1 =
        (12 : ℤ) * (∑ j : Fin 2, ex1Coeff 1 j * ((x j).val : ℤ)) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex1Matrix, ex1Coeff]; ring
    have hrhs : ex1ScaledRhs 1 = (12 : ℤ) * ex1Rhs 1 := by decide
    rw [hmul, hrhs]
    exact (zmod_mul_eq_iff (c := 12) (m := 35) (by decide) _ _).symm

/-- Left unimodular Smith normal form multiplier `U` for Section 4.2 Example (i). -/
def ex1U : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 174, -175]

/-- Unfolded definition of `ex1U`. -/
theorem ex1U_def : ex1U = !![1, -1; 174, -175] := by rfl

/-- Pointwise evaluation of `ex1U`. -/
@[simp] theorem ex1U_apply (i j : Fin 2) : ex1U i j = ![![1, -1], ![174, -175]] i j := by rfl

/-- Right unimodular Smith normal form multiplier `V` for Section 4.2 Example (i). -/
def ex1V : Matrix (Fin 2) (Fin 2) ℤ := !![3, -7; 2, -5]

/-- Unfolded definition of `ex1V`. -/
theorem ex1V_def : ex1V = !![3, -7; 2, -5] := by rfl

/-- Pointwise evaluation of `ex1V`. -/
@[simp] theorem ex1V_apply (i j : Fin 2) : ex1V i j = ![![3, -7], ![2, -5]] i j := by rfl

/-- `ex1U` is unimodular with determinant `-1`. -/
theorem ex1U_det : ex1U.det = -1 := by rw [Matrix.det_fin_two]; simp

/-- `ex1V` is unimodular with determinant `-1`. -/
theorem ex1V_det : ex1V.det = -1 := by rw [Matrix.det_fin_two]; simp

/-- Smith normal form factorization `ex1U * ex1Matrix * ex1V = diag(2, 840)`. -/
theorem ex1_snf : ex1U * ex1Matrix * ex1V = Matrix.diagonal ![2, 840] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Divisibility of invariant factors `2 ∣ 840` in Section 4.2 Example (i). -/
theorem ex1_inv_dvd : 2 ∣ 840 := by decide

/-- Butson–Stewart solution count `gcd(2, 420) * gcd(840, 420) = 840`. -/
theorem ex1_butson_stewart_count : Nat.gcd 2 420 * Nat.gcd 840 420 = 840 := by decide

/-- Agreement between Butson–Stewart's Smith normal form count and Theorem 2 in Example (i). -/
theorem ex1_counts_agree :
    Nat.gcd 2 (∏ i, ex1Mod i) * Nat.gcd 840 (∏ i, ex1Mod i) =
      (linearCongSysFinset ex1Mod ex1Coeff ex1Rhs).card := by
  conv_lhs => rw [ex1Mod_prod]
  rw [ex1_butson_stewart_count, ex1_card_via_thm2]

/-! ### Section 4.2, Example (ii) -/

/-- Moduli `![9, 16, 5]` for Section 4.2 Example (ii). -/
@[expose] def ex2Mod : Fin 3 → ℕ := ![9, 16, 5]

/-- Unfolded definition of `ex2Mod`. -/
theorem ex2Mod_def : ex2Mod = ![9, 16, 5] := by rfl

/-- Pointwise evaluation of `ex2Mod`. -/
@[simp] theorem ex2Mod_apply (i : Fin 3) : ex2Mod i = ![9, 16, 5] i := by rfl

/-- Product of the moduli in Section 4.2 Example (ii) equals `720`. -/
theorem ex2Mod_prod : ∏ i, ex2Mod i = 720 := by decide

/-- Nonzero instance for `∏ i, ex2Mod i`. -/
instance instNeZeroProdEx2Mod : NeZero (∏ i, ex2Mod i) := ⟨by decide⟩

/-- Coefficient matrix `![![3, 6, 3], ![4, 2, 8], ![2, 3, 1]]` for Section 4.2 Example (ii). -/
def ex2Coeff : Fin 3 → Fin 3 → ℤ := ![![3, 6, 3], ![4, 2, 8], ![2, 3, 1]]

/-- Unfolded definition of `ex2Coeff`. -/
theorem ex2Coeff_def : ex2Coeff = ![![3, 6, 3], ![4, 2, 8], ![2, 3, 1]] := by rfl

/-- Pointwise evaluation of `ex2Coeff`. -/
@[simp] theorem ex2Coeff_apply (i j : Fin 3) :
    ex2Coeff i j = ![![3, 6, 3], ![4, 2, 8], ![2, 3, 1]] i j := by rfl

/-- Right-hand side vector `![3, 4, 2]` for Section 4.2 Example (ii). -/
def ex2Rhs : Fin 3 → ℤ := ![3, 4, 2]

/-- Unfolded definition of `ex2Rhs`. -/
theorem ex2Rhs_def : ex2Rhs = ![3, 4, 2] := by rfl

/-- Pointwise evaluation of `ex2Rhs`. -/
@[simp] theorem ex2Rhs_apply (i : Fin 3) : ex2Rhs i = ![3, 4, 2] i := by rfl

/-- Exact solution count `3110400` for Section 4.2 Example (ii) via Theorem 2
(`card_linearCongSysFinset`). -/
theorem ex2_card_via_thm2 : (linearCongSysFinset ex2Mod ex2Coeff ex2Rhs).card = 3110400 := by
  have hcop : Pairwise (Function.onFun Nat.Coprime ex2Mod) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hb : ∀ i,
      (Nat.gcd (Finset.univ.gcd fun j ↦ (ex2Coeff i j).natAbs) (ex2Mod i) : ℤ) ∣
        ex2Rhs i := fun i ↦ by fin_cases i <;> decide
  rw [card_linearCongSysFinset (by decide) ex2Mod hcop ex2Coeff ex2Rhs hb]
  decide

/-- Scaled matrix `!![240, 480, 240; 180, 90, 360; 288, 432, 144]` modulo `720` for
Section 4.2 Example (ii). -/
def ex2Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![240, 480, 240; 180, 90, 360; 288, 432, 144]

/-- Unfolded definition of `ex2Matrix`. -/
theorem ex2Matrix_def : ex2Matrix = !![240, 480, 240; 180, 90, 360; 288, 432, 144] := by rfl

/-- Pointwise evaluation of `ex2Matrix`. -/
@[simp] theorem ex2Matrix_apply (i j : Fin 3) :
    ex2Matrix i j = ![![240, 480, 240], ![180, 90, 360], ![288, 432, 144]] i j := by rfl

/-- Scaled right-hand side `![240, 180, 288]` modulo `720` for Section 4.2 Example (ii). -/
def ex2ScaledRhs : Fin 3 → ℤ := ![240, 180, 288]

/-- Unfolded definition of `ex2ScaledRhs`. -/
theorem ex2ScaledRhs_def : ex2ScaledRhs = ![240, 180, 288] := by rfl

/-- Pointwise evaluation of `ex2ScaledRhs`. -/
@[simp] theorem ex2ScaledRhs_apply (i : Fin 3) : ex2ScaledRhs i = ![240, 180, 288] i := by rfl

/-- Equivalence between the original system modulo `(9, 16, 5)` and the scaled matrix congruence
modulo `720` in Section 4.2 Example (ii). -/
theorem ex2_scaled_iff (x : Fin 3 → ZMod 720) :
    x ∈ linearCongSysFinset ex2Mod ex2Coeff ex2Rhs ↔
      ∀ i, ((ex2Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) i : ℤ) : ZMod 720) =
        (ex2ScaledRhs i : ZMod 720) := by
  have hmem : x ∈ linearCongSysFinset ex2Mod ex2Coeff ex2Rhs ↔
      ∀ i, ((∑ j, ex2Coeff i j * ((x j).val : ℤ) : ℤ) : ZMod (ex2Mod i)) =
        (ex2Rhs i : ZMod (ex2Mod i)) :=
    mem_linearCongSysFinset
  rw [hmem]
  refine forall_congr' fun i ↦ ?_
  fin_cases i <;> dsimp
  · have hmul : ex2Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) 0 =
        (80 : ℤ) * (∑ j : Fin 3, ex2Coeff 0 j * ((x j).val : ℤ)) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex2Matrix, ex2Coeff]; ring
    have hrhs : ex2ScaledRhs 0 = (80 : ℤ) * ex2Rhs 0 := by decide
    rw [hmul, hrhs]
    exact (zmod_mul_eq_iff (c := 80) (m := 9) (by decide) _ _).symm
  · have hmul : ex2Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) 1 =
        (45 : ℤ) * (∑ j : Fin 3, ex2Coeff 1 j * ((x j).val : ℤ)) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex2Matrix, ex2Coeff]; ring
    have hrhs : ex2ScaledRhs 1 = (45 : ℤ) * ex2Rhs 1 := by decide
    rw [hmul, hrhs]
    exact (zmod_mul_eq_iff (c := 45) (m := 16) (by decide) _ _).symm
  · have hmul : ex2Matrix.mulVec (fun j ↦ ((x j).val : ℤ)) 2 =
        (144 : ℤ) * (∑ j : Fin 3, ex2Coeff 2 j * ((x j).val : ℤ)) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ex2Matrix, ex2Coeff]; ring
    have hrhs : ex2ScaledRhs 2 = (144 : ℤ) * ex2Rhs 2 := by decide
    rw [hmul, hrhs]
    exact (zmod_mul_eq_iff (c := 144) (m := 5) (by decide) _ _).symm

/-- Left unimodular Smith normal form multiplier `U` for Section 4.2 Example (ii). -/
def ex2U : Matrix (Fin 3) (Fin 3) ℤ := !![5, -5, -1; 303, -296, -65; 12, 8, -15]

/-- Unfolded definition of `ex2U`. -/
theorem ex2U_def : ex2U = !![5, -5, -1; 303, -296, -65; 12, 8, -15] := by rfl

/-- Pointwise evaluation of `ex2U`. -/
@[simp] theorem ex2U_apply (i j : Fin 3) :
    ex2U i j = ![![5, -5, -1], ![303, -296, -65], ![12, 8, -15]] i j := by rfl

/-- Right unimodular Smith normal form multiplier `V` for Section 4.2 Example (ii). -/
def ex2V : Matrix (Fin 3) (Fin 3) ℤ := !![-126, 253, -444; 1, -2, 4; 0, 0, 1]

/-- Unfolded definition of `ex2V`. -/
theorem ex2V_def : ex2V = !![-126, 253, -444; 1, -2, 4; 0, 0, 1] := by rfl

/-- Pointwise evaluation of `ex2V`. -/
@[simp] theorem ex2V_apply (i j : Fin 3) :
    ex2V i j = ![![-126, 253, -444], ![1, -2, 4], ![0, 0, 1]] i j := by rfl

/-- `ex2U` is unimodular with determinant `-1`. -/
theorem ex2U_det : ex2U.det = -1 := by rw [Matrix.det_fin_three]; simp

/-- `ex2V` is unimodular with determinant `-1`. -/
theorem ex2V_det : ex2V.det = -1 := by rw [Matrix.det_fin_three]; simp

/-- Smith normal form factorization `ex2U * ex2Matrix * ex2V = diag(6, 720, 3600)`. -/
theorem ex2_snf : ex2U * ex2Matrix * ex2V = Matrix.diagonal ![6, 720, 3600] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Divisibility of invariant factors `6 ∣ 720` and `720 ∣ 3600` in Section 4.2 Example (ii). -/
theorem ex2_inv_dvd : 6 ∣ 720 ∧ 720 ∣ 3600 := by decide

/-- Butson–Stewart solution count `gcd(6, 720) * gcd(720, 720) * gcd(3600, 720) = 3110400`. -/
theorem ex2_butson_stewart_count :
    Nat.gcd 6 720 * Nat.gcd 720 720 * Nat.gcd 3600 720 = 3110400 := by decide

/-- Agreement between Butson–Stewart's Smith normal form count and Theorem 2 in Example (ii). -/
theorem ex2_counts_agree :
    Nat.gcd 6 (∏ i, ex2Mod i) * Nat.gcd 720 (∏ i, ex2Mod i) *
        Nat.gcd 3600 (∏ i, ex2Mod i) =
      (linearCongSysFinset ex2Mod ex2Coeff ex2Rhs).card := by
  conv_lhs => rw [ex2Mod_prod]
  rw [ex2_butson_stewart_count, ex2_card_via_thm2]

/-! ### Section 4.4, Restricted Congruence Example -/

/-- Moduli `![15, 14]` for the Section 4.4 restricted example. -/
@[expose] def ex3Mod : Fin 2 → ℕ := ![15, 14]

/-- Unfolded definition of `ex3Mod`. -/
theorem ex3Mod_def : ex3Mod = ![15, 14] := by rfl

/-- Pointwise evaluation of `ex3Mod`. -/
@[simp] theorem ex3Mod_apply (i : Fin 2) : ex3Mod i = ![15, 14] i := by rfl

/-- Product of the moduli in Section 4.4 equals `210`. -/
theorem ex3Mod_prod : ∏ i, ex3Mod i = 210 := by decide

/-- Nonzero instance for `∏ i, ex3Mod i`. -/
instance instNeZeroProdEx3Mod : NeZero (∏ i, ex3Mod i) := ⟨by decide⟩

/-- Coefficient matrix `![![1, 2], ![3, 1]]` for Section 4.4. -/
def ex3Coeff : Fin 2 → Fin 2 → ℤ := ![![1, 2], ![3, 1]]

/-- Unfolded definition of `ex3Coeff`. -/
theorem ex3Coeff_def : ex3Coeff = ![![1, 2], ![3, 1]] := by rfl

/-- Pointwise evaluation of `ex3Coeff`. -/
@[simp] theorem ex3Coeff_apply (i j : Fin 2) : ex3Coeff i j = ![![1, 2], ![3, 1]] i j := by rfl

/-- Right-hand side vector `![7, 9]` for Section 4.4. -/
def ex3Rhs : Fin 2 → ℤ := ![7, 9]

/-- Unfolded definition of `ex3Rhs`. -/
theorem ex3Rhs_def : ex3Rhs = ![7, 9] := by rfl

/-- Pointwise evaluation of `ex3Rhs`. -/
@[simp] theorem ex3Rhs_apply (i : Fin 2) : ex3Rhs i = ![7, 9] i := by rfl

/-- GCD restriction matrix `t_{11}=5, t_{12}=3, t_{21}=2, t_{22}=7` for Section 4.4. -/
def ex3Restr : Fin 2 → Fin 2 → ℕ := ![![5, 3], ![2, 7]]

/-- Unfolded definition of `ex3Restr`. -/
theorem ex3Restr_def : ex3Restr = ![![5, 3], ![2, 7]] := by rfl

/-- Pointwise evaluation of `ex3Restr`. -/
@[simp] theorem ex3Restr_apply (i j : Fin 2) : ex3Restr i j = ![![5, 3], ![2, 7]] i j := by rfl

private lemma intRamanujanSum_21 (a : ℤ) :
    ZMod.intRamanujanSum 21 a =
      (if (3 : ℤ) ∣ a then 2 else -1) * (if (7 : ℤ) ∣ a then 6 else -1) := by
  rw [show (21 : ℕ) = 3 * 7 by rfl, ZMod.intRamanujanSum_mul_of_coprime (by decide),
    intRamanujanSum_three, intRamanujanSum_seven]

private lemma intRamanujanSum_10 (a : ℤ) :
    ZMod.intRamanujanSum 10 a =
      (if (2 : ℤ) ∣ a then 1 else -1) * (if (5 : ℤ) ∣ a then 4 else -1) := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, ZMod.intRamanujanSum_mul_of_coprime (by decide),
    intRamanujanSum_two, intRamanujanSum_five]

private lemma intRamanujanSum_37_eval :
    ZMod.intRamanujanSum 1 37 = 1 ∧ ZMod.intRamanujanSum 2 37 = -1 ∧
    ZMod.intRamanujanSum 3 37 = -1 ∧ ZMod.intRamanujanSum 5 37 = -1 ∧
    ZMod.intRamanujanSum 7 37 = -1 ∧ ZMod.intRamanujanSum 6 37 = 1 ∧
    ZMod.intRamanujanSum 10 37 = 1 ∧ ZMod.intRamanujanSum 14 37 = 1 ∧
    ZMod.intRamanujanSum 15 37 = 1 ∧ ZMod.intRamanujanSum 21 37 = 1 ∧
    ZMod.intRamanujanSum 35 37 = 1 ∧ ZMod.intRamanujanSum 30 37 = -1 ∧
    ZMod.intRamanujanSum 42 37 = -1 ∧ ZMod.intRamanujanSum 70 37 = -1 ∧
    ZMod.intRamanujanSum 105 37 = -1 ∧ ZMod.intRamanujanSum 210 37 = 1 := by
  have h2 : ZMod.intRamanujanSum 2 37 = -1 := by rw [intRamanujanSum_two]; decide
  have h3 : ZMod.intRamanujanSum 3 37 = -1 := by rw [intRamanujanSum_three]; decide
  have h5 : ZMod.intRamanujanSum 5 37 = -1 := by rw [intRamanujanSum_five]; decide
  have h7 : ZMod.intRamanujanSum 7 37 = -1 := by rw [intRamanujanSum_seven]; decide
  have mul_eval : ∀ {m n : ℕ}, m.Coprime n → ∀ a b,
      ZMod.intRamanujanSum m 37 = a → ZMod.intRamanujanSum n 37 = b →
      ZMod.intRamanujanSum (m * n) 37 = a * b := fun h _ _ ha hb ↦ by
    rw [ZMod.intRamanujanSum_mul_of_coprime h, ha, hb]
  have h6 := mul_eval (m := 2) (n := 3) (by decide) _ _ h2 h3
  have h10 := mul_eval (m := 2) (n := 5) (by decide) _ _ h2 h5
  have h14 := mul_eval (m := 2) (n := 7) (by decide) _ _ h2 h7
  have h15 := mul_eval (m := 3) (n := 5) (by decide) _ _ h3 h5
  have h21 := mul_eval (m := 3) (n := 7) (by decide) _ _ h3 h7
  have h35 := mul_eval (m := 5) (n := 7) (by decide) _ _ h5 h7
  have h30 := mul_eval (m := 2) (n := 15) (by decide) _ _ h2 h15
  have h42 := mul_eval (m := 2) (n := 21) (by decide) _ _ h2 h21
  have h70 := mul_eval (m := 2) (n := 35) (by decide) _ _ h2 h35
  have h105 := mul_eval (m := 3) (n := 35) (by decide) _ _ h3 h35
  have h210 := mul_eval (m := 2) (n := 105) (by decide) _ _ h2 h105
  norm_num at h6 h10 h14 h15 h21 h35 h30 h42 h70 h105 h210
  exact ⟨ZMod.intRamanujanSum_one_left 37, h2, h3, h5, h7, h6, h10, h14, h15, h21, h35,
    h30, h42, h70, h105, h210⟩

/-- Exact 16-row Ramanujan-sum table for all divisors `d ∈ Nat.divisors 210` in Section 4.4,
together with its total sum `210`. -/
theorem ex3_ramanujan_sum_table :
    ([1, 2, 3, 5, 7, 6, 10, 14, 15, 21, 35, 30, 42, 70, 105, 210] : List ℕ).toFinset =
        (210 : ℕ).divisors ∧
      ([1, 2, 3, 5, 7, 6, 10, 14, 15, 21, 35, 30, 42, 70, 105, 210] : List ℕ).map (fun d ↦
          (d, ZMod.intRamanujanSum d 37, ZMod.intRamanujanSum 21 (210 / d : ℕ),
            ZMod.intRamanujanSum 10 (210 / d : ℕ),
            ZMod.intRamanujanSum d 37 * ZMod.intRamanujanSum 21 (210 / d : ℕ) *
              ZMod.intRamanujanSum 10 (210 / d : ℕ))) =
        [(1, 1, 12, 4, 48), (2, -1, 12, -4, 48), (3, -1, -6, 4, 24), (5, -1, 12, -1, 12),
         (7, -1, -2, 4, 8), (6, 1, -6, -4, 24), (10, 1, 12, 1, 12), (14, 1, -2, -4, 8),
         (15, 1, -6, -1, 6), (21, 1, 1, 4, 4), (35, 1, -2, -1, 2), (30, -1, -6, 1, 6),
         (42, -1, 1, -4, 4), (70, -1, -2, 1, 2), (105, -1, 1, -1, 1), (210, 1, 1, 1, 1)] ∧
      ∑ d ∈ (210 : ℕ).divisors,
        ZMod.intRamanujanSum d 37 * ZMod.intRamanujanSum 21 (210 / d : ℕ) *
          ZMod.intRamanujanSum 10 (210 / d : ℕ) = 210 := by
  have hdiv : ([1, 2, 3, 5, 7, 6, 10, 14, 15, 21, 35, 30, 42, 70, 105, 210] : List ℕ).toFinset =
      (210 : ℕ).divisors := by decide
  obtain ⟨h1, h2, h3, h5, h7, h6, h10, h14, h15, h21, h35, h30, h42, h70, h105, h210⟩ :=
    intRamanujanSum_37_eval
  have htable :
      ([1, 2, 3, 5, 7, 6, 10, 14, 15, 21, 35, 30, 42, 70, 105, 210] : List ℕ).map (fun d ↦
          (d, ZMod.intRamanujanSum d 37, ZMod.intRamanujanSum 21 (210 / d : ℕ),
            ZMod.intRamanujanSum 10 (210 / d : ℕ),
            ZMod.intRamanujanSum d 37 * ZMod.intRamanujanSum 21 (210 / d : ℕ) *
              ZMod.intRamanujanSum 10 (210 / d : ℕ))) =
        [(1, 1, 12, 4, 48), (2, -1, 12, -4, 48), (3, -1, -6, 4, 24), (5, -1, 12, -1, 12),
         (7, -1, -2, 4, 8), (6, 1, -6, -4, 24), (10, 1, 12, 1, 12), (14, 1, -2, -4, 8),
         (15, 1, -6, -1, 6), (21, 1, 1, 4, 4), (35, 1, -2, -1, 2), (30, -1, -6, 1, 6),
         (42, -1, 1, -4, 4), (70, -1, -2, 1, 2), (105, -1, 1, -1, 1), (210, 1, 1, 1, 1)] := by
    simp only [List.map_cons, List.map_nil, h1, h2, h3, h5, h7, h6, h10, h14, h15, h21, h35,
      h30, h42, h70, h105, h210, intRamanujanSum_21, intRamanujanSum_10]
    decide
  have hsum :
      ∑ d ∈ (210 : ℕ).divisors,
        ZMod.intRamanujanSum d 37 * ZMod.intRamanujanSum 21 (210 / d : ℕ) *
          ZMod.intRamanujanSum 10 (210 / d : ℕ) = 210 := by
    rw [← hdiv, List.sum_toFinset _ (by decide)]
    have hprod := congrArg (List.sum ∘ List.map fun r : ℕ × ℤ × ℤ × ℤ × ℤ ↦ r.2.2.2.2) htable
    simp only [Function.comp_def, List.map_map] at hprod
    exact hprod.trans (by decide)
  exact ⟨hdiv, htable, hsum⟩

/-- Solution count `1` for the restricted congruence system in Section 4.4 via Theorem 3
(`card_restrictedLinearCongSysFinset`). -/
theorem ex3_card_via_thm3 :
    (restrictedLinearCongSysFinset ex3Mod ex3Coeff ex3Rhs ex3Restr).card = 1 := by
  have ht : ∀ i j, ex3Restr i j ∣ ex3Mod i := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hb : ∀ i, ((37 : ℤ) : ZMod (ex3Mod i)) = (ex3Rhs i : ZMod (ex3Mod i)) := fun i ↦ by
    fin_cases i <;> decide
  have hcop : Pairwise (Function.onFun Nat.Coprime ex3Mod) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hC := card_restrictedLinearCongSysFinset ex3Mod hcop ex3Coeff ex3Rhs ht hb
  have hM : ex3Mod 0 * ex3Mod 1 = 210 := by decide
  have hT0 : ex3Restr 0 0 * ex3Restr 1 0 = 10 := by decide
  have hT1 : ex3Restr 0 1 * ex3Restr 1 1 = 21 := by decide
  have hD0 : Int.gcd (ex3Coeff 0 0) ((ex3Mod 0 / ex3Restr 0 0 : ℕ) : ℤ) *
      Int.gcd (ex3Coeff 1 0) ((ex3Mod 1 / ex3Restr 1 0 : ℕ) : ℤ) = 1 := by decide
  have hD1 : Int.gcd (ex3Coeff 0 1) ((ex3Mod 0 / ex3Restr 0 1 : ℕ) : ℤ) *
      Int.gcd (ex3Coeff 1 1) ((ex3Mod 1 / ex3Restr 1 1 : ℕ) : ℤ) = 1 := by decide
  conv_rhs at hC => simp only [Fin.prod_univ_two, hM, hT0, hT1, hD0, hD1]
  have hsum :
      ∑ d ∈ (210 : ℕ).divisors, (ZMod.intRamanujanSum d 37 : ℂ) *
        (ZMod.intRamanujanSum (210 / (10 * 1)) (210 / d : ℕ) *
          ZMod.intRamanujanSum (210 / (21 * 1)) (210 / d : ℕ) : ℂ) = (210 : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) ex3_ramanujan_sum_table.2.2
    push_cast at this
    simpa [mul_assoc] using this
  apply Nat.cast_injective (R := ℂ)
  rw [hC, hsum]
  norm_num

/-- First-principles verification of Section 4.4: the unique solution modulo `210` is
`(10, 21)`. -/
theorem ex3_first_principles_eq :
    restrictedLinearCongSysFinset ex3Mod ex3Coeff ex3Rhs ex3Restr =
      { ![(10 : ZMod 210), (21 : ZMod 210)] } := by
  change restrictedLinearCongSysFinset ex3Mod ex3Coeff ex3Rhs ex3Restr =
    { ![(10 : ZMod (∏ i, ex3Mod i)), (21 : ZMod (∏ i, ex3Mod i))] }
  ext x
  rw [Finset.mem_singleton, mem_restrictedLinearCongSysFinset, mem_linearCongSysFinset]
  constructor
  · rintro ⟨hcong, hgcd⟩
    set u : ℤ := ((x 0).val : ℤ)
    set v : ℤ := ((x 1).val : ℤ)
    have h1 : ((u + 2 * v : ℤ) : ZMod 15) = ((7 : ℤ) : ZMod 15) := by
      have h0 : ((∑ j : Fin 2, ex3Coeff 0 j * ((x j).val : ℤ) : ℤ) : ZMod 15) =
          ((ex3Rhs 0 : ℤ) : ZMod 15) := hcong 0
      rw [Fin.sum_univ_two] at h0
      change ((1 * u + 2 * v : ℤ) : ZMod 15) = ((7 : ℤ) : ZMod 15) at h0
      simpa [one_mul] using h0
    have h2 : ((3 * u + v : ℤ) : ZMod 14) = ((9 : ℤ) : ZMod 14) := by
      have h1' : ((∑ j : Fin 2, ex3Coeff 1 j * ((x j).val : ℤ) : ℤ) : ZMod 14) =
          ((ex3Rhs 1 : ℤ) : ZMod 14) := hcong 1
      rw [Fin.sum_univ_two] at h1'
      change ((3 * u + 1 * v : ℤ) : ZMod 14) = ((9 : ℤ) : ZMod 14) at h1'
      simpa [one_mul] using h1'
    set s : ℤ := 10 - u
    set t : ℤ := 21 - v
    have hs1 : (15 : ℤ) ∣ s + 2 * t := by
      have hd : (15 : ℤ) ∣ 7 - (u + 2 * v) := by
        rw [← Int.modEq_iff_dvd]
        exact (ZMod.intCast_eq_intCast_iff (u + 2 * v) 7 15).mp h1
      simpa [s, t, show s + 2 * t = 45 + (7 - (u + 2 * v)) by ring] using
        dvd_add (show (15 : ℤ) ∣ 45 by decide) hd
    have hs2 : (14 : ℤ) ∣ 3 * s + t := by
      have hd : (14 : ℤ) ∣ 9 - (3 * u + v) := by
        rw [← Int.modEq_iff_dvd]
        exact (ZMod.intCast_eq_intCast_iff (3 * u + v) 9 14).mp h2
      simpa [s, t, show 3 * s + t = 42 + (9 - (3 * u + v)) by ring] using
        dvd_add (show (14 : ℤ) ∣ 42 by decide) hd
    rcases hs1 with ⟨k, hk⟩
    rcases hs2 with ⟨l, hl⟩
    have h5s : 5 * s = -15 * k + 28 * l := by linarith
    have h5t : 5 * t = 45 * k - 14 * l := by linarith
    have h5_28l : (5 : ℤ) ∣ 28 * l := ⟨s + 3 * k, by linarith⟩
    have h5_l : (5 : ℤ) ∣ l := (show IsCoprime (5 : ℤ) 28 by decide).dvd_of_dvd_mul_left h5_28l
    rcases h5_l with ⟨m, rfl⟩
    have hs_eq : s = -3 * k + 28 * m := by linarith
    have ht_eq : t = 9 * k - 14 * m := by linarith
    have hu_eq : u = 10 + 3 * k - 28 * m := by rw [show u = 10 - s by ring, hs_eq]; ring
    have hv_eq : v = 21 - 9 * k + 14 * m := by rw [show v = 21 - t by ring, ht_eq]; ring
    have h5_u : (5 : ℤ) ∣ u := by
      have h : Int.gcd u 15 = 5 := hgcd 0 0
      exact (show (Int.gcd u 15 : ℤ) = 5 from by exact_mod_cast h) ▸ Int.gcd_dvd_left u 15
    have h2_u : (2 : ℤ) ∣ u := by
      have h : Int.gcd u 14 = 2 := hgcd 1 0
      exact (show (Int.gcd u 14 : ℤ) = 2 from by exact_mod_cast h) ▸ Int.gcd_dvd_left u 14
    have h10_u : (10 : ℤ) ∣ u := (show IsCoprime (5 : ℤ) 2 by decide).mul_dvd h5_u h2_u
    have h3_v : (3 : ℤ) ∣ v := by
      have h : Int.gcd v 15 = 3 := hgcd 0 1
      exact (show (Int.gcd v 15 : ℤ) = 3 from by exact_mod_cast h) ▸ Int.gcd_dvd_left v 15
    have h7_v : (7 : ℤ) ∣ v := by
      have h : Int.gcd v 14 = 7 := hgcd 1 1
      exact (show (Int.gcd v 14 : ℤ) = 7 from by exact_mod_cast h) ▸ Int.gcd_dvd_left v 14
    have h21_v : (21 : ℤ) ∣ v := (show IsCoprime (3 : ℤ) 7 by decide).mul_dvd h3_v h7_v
    have h7_9k : (7 : ℤ) ∣ 9 * k := by
      have h7v : (7 : ℤ) ∣ v := dvd_trans (by decide) h21_v
      rw [hv_eq, show 21 - 9 * k + 14 * m = 7 * (3 + 2 * m) - 9 * k by ring] at h7v
      exact (dvd_sub_right (dvd_mul_right 7 _)).mp h7v
    have h7_k : (7 : ℤ) ∣ k := (show IsCoprime (7 : ℤ) 9 by decide).dvd_of_dvd_mul_left h7_9k
    rcases h7_k with ⟨K, rfl⟩
    have hu_K : u = 10 + 21 * K - 28 * m := by rw [hu_eq]; ring
    have hv_K : v = 21 - 63 * K + 14 * m := by rw [hv_eq]; ring
    have h3_14m : (3 : ℤ) ∣ 14 * m := by
      have h3v : (3 : ℤ) ∣ v := dvd_trans (by decide) h21_v
      rw [hv_K, show 21 - 63 * K + 14 * m = 3 * (7 - 21 * K) + 14 * m by ring] at h3v
      exact (dvd_add_right (dvd_mul_right 3 _)).mp h3v
    have h3_m : (3 : ℤ) ∣ m := (show IsCoprime (3 : ℤ) 14 by decide).dvd_of_dvd_mul_left h3_14m
    rcases h3_m with ⟨M, rfl⟩
    have hu_M : u = 10 + 21 * (K - 4 * M) := by rw [hu_K]; ring
    have h10_21KM : (10 : ℤ) ∣ 21 * (K - 4 * M) := by
      rw [hu_M] at h10_u
      exact (dvd_add_right (by decide)).mp h10_u
    have h10_KM : (10 : ℤ) ∣ K - 4 * M :=
      (show IsCoprime (10 : ℤ) 21 by decide).dvd_of_dvd_mul_left h10_21KM
    rcases h10_KM with ⟨N, hN⟩
    have hu_210 : u = 10 + 210 * N := by rw [hu_M, hN]; ring
    have hv_210 : v = 21 - 630 * N - 210 * M := by
      rw [hv_K, show K = 10 * N + 4 * M by linarith]; ring
    have hx0 : x 0 = (10 : ZMod (∏ i, ex3Mod i)) := by
      have hmod : (u : ZMod (∏ i, ex3Mod i)) = (10 : ZMod (∏ i, ex3Mod i)) := by
        rw [hu_210]; push_cast
        simp [show (210 : ZMod (∏ i, ex3Mod i)) = 0 by decide]
      simpa [u, Int.cast_natCast, ZMod.natCast_zmod_val] using hmod
    have hx1 : x 1 = (21 : ZMod (∏ i, ex3Mod i)) := by
      have hmod : (v : ZMod (∏ i, ex3Mod i)) = (21 : ZMod (∏ i, ex3Mod i)) := by
        rw [hv_210]; push_cast
        simp [show (630 : ZMod (∏ i, ex3Mod i)) = 0 by decide,
          show (210 : ZMod (∏ i, ex3Mod i)) = 0 by decide]
      simpa [v, Int.cast_natCast, ZMod.natCast_zmod_val] using hmod
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide

end Papers.arxiv_2403_01914
