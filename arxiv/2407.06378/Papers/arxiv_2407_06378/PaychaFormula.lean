module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v2),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ZPow

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter

/-!
# Paycha's Noncommutative Taylor Formula, Spohn's Formula, and Iterated Commutators

Formalization of Section 4 (`main.tex`, ll. 553–619, Proposition 4 and Section 4.1) and Section 5
commutator/trace identities (`main.tex`, ll. 681–696) of John E. Gough and Nina H. Amini,
*An Exact Formula for Quantum Entropy Production along Quantum Trajectories* (`arXiv:2407.06378v2`).

## Formalization Notes

- `main.tex`, ll. 564–571 (Proposition 4): Placing $f^{(K)}(\rho)$ on the left with
  $+\mathrm{ad}_\rho$ and $(k_1+1)\cdots(k_1+\cdots+k_n+n)$ yields $\rho^2 + 3\rho\varepsilon -
  \varepsilon\rho + \varepsilon^2 \neq (\rho + \varepsilon)^2$ for $f(z) = z^2$ when
  $[\rho, \varepsilon] \neq 0$ (`exists_paychaPrintedTerm_ne_sq`). Putting $f^{(K)}(\rho)$ on the
  right (`paychaRightTerm`) is operator-exact, and `Matrix.trace` equates both orderings
  (`trace_paychaPrintedTerm_eq_trace_paychaRightTerm`).
-/

public section
noncomputable section
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2407_06378

/-! ### Section 1: Iterated Commutators and Section 5 Trace Identities -/

section IteratedCommutator

/-- Left commutator operator $\mathrm{ad}_\rho(X) = [\rho, X] = \rho X - X \rho$. -/
def adOp {R : Type*} [NonUnitalRing R] (ρ X : R) : R := ρ * X - X * ρ
theorem adOp_def {R : Type*} [NonUnitalRing R] (ρ X : R) : adOp ρ X = ρ * X - X * ρ := by rfl
@[simp, grind =] theorem adOp_zero_right {R : Type*} [NonUnitalRing R] (ρ : R) :
    adOp ρ 0 = 0 := by simp [adOp_def]
@[simp, grind =] theorem adOp_zero_left {R : Type*} [NonUnitalRing R] (X : R) :
    adOp 0 X = 0 := by simp [adOp_def]
@[simp, grind =] theorem adOp_self {R : Type*} [NonUnitalRing R] (ρ : R) :
    adOp ρ ρ = 0 := sub_self _
theorem adOp_mul {R : Type*} [NonUnitalRing R] (ρ X Y : R) :
    adOp ρ (X * Y) = adOp ρ X * Y + X * adOp ρ Y := by
  simp only [adOp_def, sub_mul, mul_sub, mul_assoc]; abel

/-- Iterated commutator $\mathrm{ad}_\rho^k(X) = [\rho, [\rho, \dots, [\rho, X]\dots]]$. -/
def adIter {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X : R) : R := (adOp ρ)^[k] X
theorem adIter_def {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X : R) :
    adIter k ρ X = (adOp ρ)^[k] X := by rfl
@[simp, grind =] theorem adIter_zero {R : Type*} [NonUnitalRing R] (ρ X : R) :
    adIter 0 ρ X = X := by rfl
@[simp, grind =] theorem adIter_succ_apply {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X : R) :
    adIter (k + 1) ρ X = adOp ρ (adIter k ρ X) := by
  rw [adIter_def, Function.iterate_succ_apply', ← adIter_def]
theorem adIter_succ_apply' {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X : R) :
    adIter (k + 1) ρ X = adIter k ρ (adOp ρ X) := by
  rw [adIter_def, Function.iterate_succ_apply, ← adIter_def]
@[simp, grind =] theorem adIter_zero_right {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ : R) :
    adIter k ρ 0 = 0 := by induction k with | zero => simp | succ _ ih => simp [ih]
theorem adIter_add {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X Y : R) :
    adIter k ρ (X + Y) = adIter k ρ X + adIter k ρ Y := by
  induction k with
  | zero => simp
  | succ _ ih => simp only [adIter_succ_apply, ih, adOp_def, mul_add, add_mul]; abel
theorem adIter_smul {𝕜 R : Type*} [Semiring 𝕜] [NonUnitalRing R] [Module 𝕜 R]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] (k : ℕ) (ρ : R) (c : 𝕜) (X : R) :
    adIter k ρ (c • X) = c • adIter k ρ X := by
  induction k with
  | zero => simp
  | succ _ ih =>
    simp only [adIter_succ_apply, ih, adOp_def, mul_smul_comm, smul_mul_assoc, smul_sub]
theorem adIter_self_of_pos {R : Type*} [Ring R] {k : ℕ} (ρ : R) (hk : 1 ≤ k) :
    adIter k ρ ρ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [adIter_succ_apply', adOp_self, adIter_zero_right]
theorem adIter_sub_smul_one {𝕜 R : Type*} [Semiring 𝕜] [Ring R] [Module 𝕜 R]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] (k : ℕ) (ρ : R) (c : 𝕜) (X : R) :
    adIter k (ρ - c • 1) X = adIter k ρ X := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [adIter_succ_apply, adIter_succ_apply, ih]
    simp [adOp_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
theorem adIter_mul_self {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X : R) :
    adIter k ρ (X * ρ) = adIter k ρ X * ρ := by
  induction k with | zero => simp | succ _ ih => simp [ih, adOp_mul]
theorem adIter_self_mul {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ X : R) :
    adIter k ρ (ρ * X) = ρ * adIter k ρ X := by
  induction k with | zero => simp | succ _ ih => simp [ih, adOp_mul]
/-- Section 5 commutator distribution identity (`main.tex`, l. 681). -/
theorem adIter_mul_self_add_self_mul {R : Type*} [NonUnitalRing R] (k : ℕ) (ρ L A : R) :
    adIter k ρ (L * ρ + ρ * A) = adIter k ρ L * ρ + ρ * adIter k ρ A := by
  rw [adIter_add, adIter_mul_self, adIter_self_mul]
theorem adIter_mul_self_add_self_mul_conjTranspose {s : Type*} [Fintype s]
    (k : ℕ) (ρ L : Matrix s s ℂ) :
    adIter k ρ (L * ρ + ρ * Lᴴ) = adIter k ρ L * ρ + ρ * adIter k ρ Lᴴ :=
  adIter_mul_self_add_self_mul k ρ L Lᴴ

/-- Right-moving power commutation $\rho^m X = \sum_{j=0}^m \binom{m}{j}
\mathrm{ad}_\rho^j(X)\,\rho^{m - j}$. -/
theorem pow_mul_eq_sum_adIter_mul_pow {R : Type*} [Ring R] (m : ℕ) (ρ X : R) :
    ρ ^ m * X = ∑ j ∈ Finset.range (m + 1), m.choose j • (adIter j ρ X * ρ ^ (m - j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep (j : ℕ) : ρ * (m.choose j • (adIter j ρ X * ρ ^ (m - j))) =
        m.choose j • (adIter j ρ X * ρ ^ (m - j + 1)) +
        m.choose j • (adIter (j + 1) ρ X * ρ ^ (m - j)) := by
      have hc : ρ * ρ ^ (m - j) - ρ ^ (m - j) * ρ = 0 :=
        sub_eq_zero.mpr (Commute.pow_self ρ (m - j)).symm.eq
      rw [mul_smul_comm, show ρ * (adIter j ρ X * ρ ^ (m - j)) =
        (adIter j ρ X * ρ ^ (m - j)) * ρ + adOp ρ (adIter j ρ X * ρ ^ (m - j)) by simp [adOp_def],
        adOp_mul, mul_assoc, adOp_def ρ (ρ ^ (m - j)), hc, mul_zero, add_zero, ← pow_succ,
        smul_add, adIter_succ_apply]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    have hterm : ∑ j ∈ Finset.range m,
          (m.choose (j + 1) • (adIter (j + 1) ρ X * ρ ^ (m - (j + 1) + 1)) +
            m.choose j • (adIter (j + 1) ρ X * ρ ^ (m - j))) =
        ∑ j ∈ Finset.range m, (m + 1).choose (j + 1) •
          (adIter (j + 1) ρ X * ρ ^ (m + 1 - (j + 1))) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hle : j + 1 ≤ m := Finset.mem_range.mp hj
        rw [show m - (j + 1) + 1 = m - j by omega, show m + 1 - (j + 1) = m - j by omega,
          ← add_nsmul, add_comm (m.choose (j + 1)), Nat.choose_succ_succ]
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_smul, Nat.choose_self, Nat.sub_self,
      pow_zero, mul_one, adIter_zero]
    rw [← hterm, Finset.sum_add_distrib]; abel

section MatrixTrace
variable {s : Type*} [Fintype s]

theorem trace_mul_adIter_of_commute {k : ℕ} {M ρ : Matrix s s ℂ}
    (hM : Commute M ρ) (X : Matrix s s ℂ) (hk : 1 ≤ k) : (M * adIter k ρ X).trace = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [adIter_succ_apply, adOp_def, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc M ρ, hM.eq,
    Matrix.mul_assoc ρ M, ← Matrix.mul_assoc M _ ρ, Matrix.trace_mul_comm (M * _) ρ, sub_self]

theorem commute_cfc_self [DecidableEq s] (g : ℝ → ℝ) (ρ : Matrix s s ℂ) :
    Commute (cfc g ρ) ρ := by
  by_cases h : IsSelfAdjoint ρ
  · calc cfc g ρ * ρ = cfc g ρ * cfc (id : ℝ → ℝ) ρ := by rw [cfc_id ℝ ρ]
      _ = cfc (fun x ↦ g x * x) ρ := (cfc_mul g id ρ
          (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)).symm
      _ = cfc (fun x ↦ x * g x) ρ := by congr 1; ext x; ring
      _ = cfc (id : ℝ → ℝ) ρ * cfc g ρ := cfc_mul id g ρ
          (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)
      _ = ρ * cfc g ρ := by rw [cfc_id ℝ ρ]
  · simp [cfc_apply_of_not_predicate ρ h, Commute, SemiconjBy]

theorem trace_cfc_mul_adIter [DecidableEq s] {k : ℕ} (g : ℝ → ℝ) (ρ X : Matrix s s ℂ)
    (hk : 1 ≤ k) : (cfc g ρ * adIter k ρ X).trace = 0 :=
  trace_mul_adIter_of_commute (commute_cfc_self g ρ) X hk

/-- Section 5 four-term trace expansion (`main.tex`, ll. 683–695) for invertible `ρ`. -/
theorem trace_inv_pow_mul_adIter_symm_eq [DecidableEq s] {ρ : Matrix s s ℂ} (hρ : IsUnit ρ)
    (L : Matrix s s ℂ) (k₁ k₂ : ℕ) :
    ((ρ⁻¹) ^ (k₁ + k₂ + 1) * adIter k₁ ρ (L * ρ + ρ * Lᴴ) *
        adIter k₂ ρ (L * ρ + ρ * Lᴴ)).trace =
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) - 1) * adIter k₁ ρ L * ρ ^ 2 * adIter k₂ ρ Lᴴ).trace +
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) *
        (adIter k₁ ρ L * ρ * adIter k₂ ρ L + adIter k₁ ρ Lᴴ * ρ * adIter k₂ ρ Lᴴ)).trace +
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) + 1) * adIter k₁ ρ Lᴴ * adIter k₂ ρ L).trace := by
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ
  let m : ℤ := -(k₁ : ℤ) - (k₂ : ℤ) - 1
  have hmp : (ρ⁻¹) ^ (k₁ + k₂ + 1) = ρ ^ m := by
    rw [Matrix.inv_pow', ← Matrix.zpow_neg_natCast]; congr 1; dsimp [m]; omega
  have hm1 : ρ ^ m * ρ = ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) := by
    rw [← Matrix.zpow_add_one hdet]; congr 1; dsimp [m]; omega
  have hm1' : ρ * ρ ^ m = ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) := by
    rw [(Matrix.Commute.self_zpow ρ m).eq, hm1]
  have hm2 : ρ * ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) = ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) + 1) := by
    rw [(Matrix.Commute.self_zpow ρ _).eq, ← Matrix.zpow_add_one hdet]
  rw [hmp, adIter_mul_self_add_self_mul_conjTranspose, adIter_mul_self_add_self_mul_conjTranspose]
  set A₁ := adIter k₁ ρ L; set B₁ := adIter k₁ ρ Lᴴ
  set A₂ := adIter k₂ ρ L; set B₂ := adIter k₂ ρ Lᴴ
  have hexp : ρ ^ m * (A₁ * ρ + ρ * B₁) * (A₂ * ρ + ρ * B₂) =
      ρ ^ m * A₁ * ρ ^ 2 * B₂ + (ρ ^ m * A₁ * ρ * A₂) * ρ +
      (ρ ^ m * ρ) * B₁ * ρ * B₂ + ((ρ ^ m * ρ) * B₁ * A₂) * ρ := by
    simp only [sq, mul_add, add_mul, Matrix.mul_assoc]; abel
  have ht2 : (ρ ^ m * A₁ * ρ * A₂ * ρ).trace =
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * A₁ * ρ * A₂).trace := by
    rw [Matrix.trace_mul_comm (ρ ^ m * A₁ * ρ * A₂) ρ]; simp only [← Matrix.mul_assoc, hm1']
  have ht4 : (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * B₁ * A₂ * ρ).trace =
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) + 1) * B₁ * A₂).trace := by
    rw [Matrix.trace_mul_comm (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * B₁ * A₂) ρ]
    simp only [← Matrix.mul_assoc, hm2]
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, ht2, hm1, ht4, mul_add,
    Matrix.trace_add]
  simp only [m, Matrix.mul_assoc]; ring

theorem posDef_trace_inv_pow_mul_adIter_symm_eq [DecidableEq s] {ρ : Matrix s s ℂ}
    (hρ : ρ.PosDef) (L : Matrix s s ℂ) (k₁ k₂ : ℕ) :
    ((ρ⁻¹) ^ (k₁ + k₂ + 1) * adIter k₁ ρ (L * ρ + ρ * Lᴴ) *
        adIter k₂ ρ (L * ρ + ρ * Lᴴ)).trace =
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) - 1) * adIter k₁ ρ L * ρ ^ 2 * adIter k₂ ρ Lᴴ).trace +
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) *
        (adIter k₁ ρ L * ρ * adIter k₂ ρ L + adIter k₁ ρ Lᴴ * ρ * adIter k₂ ρ Lᴴ)).trace +
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) + 1) * adIter k₁ ρ Lᴴ * adIter k₂ ρ L).trace :=
  trace_inv_pow_mul_adIter_symm_eq hρ.isUnit L k₁ k₂

end MatrixTrace
end IteratedCommutator

/-! ### Section 2: Proposition 4 — Paycha's Noncommutative Taylor Formula -/

section PaychaFormula

/-- Total derivative order $K = k_1 + \cdots + k_n + n$. -/
def paychaDeg (n : ℕ) (k : Fin n → ℕ) : ℕ := (∑ i : Fin n, k i) + n
theorem paychaDeg_def (n : ℕ) (k : Fin n → ℕ) : paychaDeg n k = (∑ i : Fin n, k i) + n := by rfl
@[simp, grind =] theorem paychaDeg_zero (k : Fin 0 → ℕ) : paychaDeg 0 k = 0 := by
  simp [paychaDeg_def]
theorem paychaDeg_snoc {m : ℕ} (k : Fin m → ℕ) (j : ℕ) :
    paychaDeg (m + 1) (Fin.snoc k j) = paychaDeg m k + j + 1 := by
  simp only [paychaDeg_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; omega

/-- Cumulative denominator $(k_1 + 1)(k_1 + k_2 + 2)\cdots(k_1 + \cdots + k_n + n)$. -/
def paychaCumDenom (n : ℕ) (k : Fin n → ℕ) : ℕ :=
  ∏ r : Fin n, ((∑ j : Fin (r.1 + 1), k ⟨j.1, Nat.lt_of_lt_of_le j.2 r.2⟩) + (r.1 + 1))
theorem paychaCumDenom_def (n : ℕ) (k : Fin n → ℕ) : paychaCumDenom n k =
    ∏ r : Fin n, ((∑ j : Fin (r.1 + 1), k ⟨j.1, Nat.lt_of_lt_of_le j.2 r.2⟩) + (r.1 + 1)) := by rfl
@[simp, grind =] theorem paychaCumDenom_zero (k : Fin 0 → ℕ) :
    paychaCumDenom 0 k = 1 := by simp [paychaCumDenom_def]
theorem paychaCumDenom_snoc {m : ℕ} (k : Fin m → ℕ) (j : ℕ) :
    paychaCumDenom (m + 1) (Fin.snoc k j) =
      paychaCumDenom m k * paychaDeg (m + 1) (Fin.snoc k j) := by
  rw [paychaCumDenom_def, Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ congrArg (· + (r.1 + 1))
    (Finset.sum_congr rfl fun i _ ↦ by simp [Fin.snoc, Nat.lt_of_lt_of_le i.2 r.2])) rfl
theorem factorial_le_paychaCumDenom (n : ℕ) (k : Fin n → ℕ) :
    n.factorial ≤ paychaCumDenom n k := by
  rw [← Finset.prod_range_add_one_eq_factorial n, ← Fin.prod_univ_eq_prod_range, paychaCumDenom_def]
  exact Finset.prod_le_prod fun r _ ↦ Nat.le_add_left _ _

/-- Combined Paycha denominator $(k_1 + 1)\cdots(k_1 + \cdots + k_n + n)\,k_1!\cdots k_n!$. -/
def paychaDenom (n : ℕ) (k : Fin n → ℕ) : ℕ := paychaCumDenom n k * ∏ i : Fin n, (k i).factorial
theorem paychaDenom_def (n : ℕ) (k : Fin n → ℕ) :
    paychaDenom n k = paychaCumDenom n k * ∏ i : Fin n, (k i).factorial := by rfl
@[simp, grind =] theorem paychaDenom_zero (k : Fin 0 → ℕ) :
    paychaDenom 0 k = 1 := by simp [paychaDenom_def]
theorem paychaDenom_one (k : Fin 1 → ℕ) : paychaDenom 1 k = (k 0 + 1).factorial := by
  simp [paychaDenom_def, paychaCumDenom_def, Nat.factorial_succ]
theorem paychaDenom_two (k : Fin 2 → ℕ) :
    paychaDenom 2 k = (k 0 + 1) * (k 0 + k 1 + 2) * ((k 0).factorial * (k 1).factorial) := by
  simp [paychaDenom_def, paychaCumDenom_def, Fin.prod_univ_two, Fin.sum_univ_two, add_assoc]
theorem paychaDenom_snoc {m : ℕ} (k : Fin m → ℕ) (j : ℕ) :
    paychaDenom (m + 1) (Fin.snoc k j) =
      paychaDenom m k * paychaDeg (m + 1) (Fin.snoc k j) * j.factorial := by
  simp only [paychaDenom_def, paychaCumDenom_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]; ring
theorem paychaDenom_pos (n : ℕ) (k : Fin n → ℕ) : 0 < paychaDenom n k :=
  Nat.mul_pos (lt_of_lt_of_le (Nat.factorial_pos n) (factorial_le_paychaCumDenom n k))
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)

/-- Ordered product $\mathrm{ad}_\rho^{k_1}(\varepsilon) \cdots
\mathrm{ad}_\rho^{k_n}(\varepsilon)$. -/
def adIterProd {R : Type*} [Ring R] (n : ℕ) (k : Fin n → ℕ) (ρ ε : R) : R :=
  (List.ofFn fun i : Fin n ↦ adIter (k i) ρ ε).prod
theorem adIterProd_def {R : Type*} [Ring R] (n : ℕ) (k : Fin n → ℕ) (ρ ε : R) :
    adIterProd n k ρ ε = (List.ofFn fun i : Fin n ↦ adIter (k i) ρ ε).prod := by rfl
@[simp, grind =] theorem adIterProd_zero {R : Type*} [Ring R] (k : Fin 0 → ℕ) (ρ ε : R) :
    adIterProd 0 k ρ ε = 1 := by simp [adIterProd_def]
theorem adIterProd_one {R : Type*} [Ring R] (k : Fin 1 → ℕ) (ρ ε : R) :
    adIterProd 1 k ρ ε = adIter (k 0) ρ ε := by simp [adIterProd_def]
theorem adIterProd_two {R : Type*} [Ring R] (k : Fin 2 → ℕ) (ρ ε : R) :
    adIterProd 2 k ρ ε = adIter (k 0) ρ ε * adIter (k 1) ρ ε := by
  simp [adIterProd_def, List.ofFn_succ]
theorem adIterProd_snoc {R : Type*} [Ring R] {m : ℕ} (k : Fin m → ℕ) (j : ℕ) (ρ ε : R) :
    adIterProd (m + 1) (Fin.snoc k j) ρ ε = adIterProd m k ρ ε * adIter j ρ ε := by
  rw [adIterProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp [adIterProd_def]
theorem adIterProd_sub_smul_one {R : Type*} [Ring R] [Algebra ℂ R] (n : ℕ) (k : Fin n → ℕ)
    (ρ : R) (z₀ : ℂ) (ε : R) : adIterProd n k (ρ - z₀ • 1) ε = adIterProd n k ρ ε := by
  simp_rw [adIterProd_def, adIter_sub_smul_one]
theorem adIterProd_smul_right {R : Type*} [Ring R] [Algebra ℂ R] (n : ℕ) (k : Fin n → ℕ)
    (ρ : R) (t : ℂ) (ε : R) : adIterProd n k ρ (t • ε) = t ^ n • adIterProd n k ρ ε := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [(Fin.snoc_init_self k).symm, adIterProd_snoc, adIterProd_snoc, ih, adIter_smul,
      smul_mul_smul_comm, pow_succ]

/-- Multi-index set $\{k : \mathrm{Fin}\,n \to \mathbb{N} \mid \mathrm{paychaDeg}\,n\,k \le N\}$. -/
def paychaIndexSet (N n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 1)).filter fun k ↦ paychaDeg n k ≤ N
@[simp, grind =] theorem mem_paychaIndexSet {N n : ℕ} {k : Fin n → ℕ} :
    k ∈ paychaIndexSet N n ↔ paychaDeg n k ≤ N := by
  simp only [paychaIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hk i
  have := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have := paychaDeg_def n k; omega

/-- Monomial Paycha scalar coefficient $\frac{N!}{(N - K)!\,\mathrm{paychaDenom}(n, k)}$. -/
def paychaMonomialCoeff (N n : ℕ) (k : Fin n → ℕ) : ℂ :=
  (N.descFactorial (paychaDeg n k) : ℂ) / (paychaDenom n k : ℂ)
theorem paychaMonomialCoeff_def (N n : ℕ) (k : Fin n → ℕ) :
    paychaMonomialCoeff N n k =
      (N.descFactorial (paychaDeg n k) : ℂ) / (paychaDenom n k : ℂ) := by rfl

private lemma descFactorial_add_eq_mul {N a b : ℕ} (hab : a + b ≤ N) :
    N.descFactorial (a + b) = N.descFactorial a * (N - a).descFactorial b := by
  have h1 := Nat.factorial_mul_descFactorial hab
  have h2 := Nat.factorial_mul_descFactorial (show a ≤ N by omega)
  have h3 := Nat.factorial_mul_descFactorial (show b ≤ N - a by omega)
  rw [Nat.sub_sub] at h3
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (by rw [h1, ← h2, ← h3]; ring)

private lemma paychaMonomialCoeff_snoc_rec {N m j : ℕ} {k : Fin m → ℕ}
    (hkj : paychaDeg m k + j ≤ N) :
    paychaMonomialCoeff (N + 1) (m + 1) (Fin.snoc k j) =
      paychaMonomialCoeff N (m + 1) (Fin.snoc k j) +
      paychaMonomialCoeff N m k * ((N - paychaDeg m k).choose j : ℂ) := by
  set r := paychaDeg m k + j
  have hnat : (N + 1).descFactorial (r + 1) = N.descFactorial (r + 1) +
      (r + 1) * (N.descFactorial (paychaDeg m k) * (N - paychaDeg m k).descFactorial j) := by
    rw [← descFactorial_add_eq_mul hkj, Nat.descFactorial_succ N r,
      Nat.succ_descFactorial_succ N r, ← Nat.add_mul]; congr 1; omega
  have hD : (paychaDenom m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (paychaDenom_pos m k).ne'
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
  have hch : ((N - paychaDeg m k).choose j : ℂ) =
      ((N - paychaDeg m k).descFactorial j : ℂ) / (j.factorial : ℂ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hjf]
  rw [paychaMonomialCoeff_def, paychaMonomialCoeff_def, paychaMonomialCoeff_def,
    paychaDenom_snoc, paychaDeg_snoc k j, hch]
  have hcast : ((N + 1).descFactorial (paychaDeg m k + j + 1) : ℂ) =
      (N.descFactorial (paychaDeg m k + j + 1) : ℂ) +
      ((r + 1 : ℕ) : ℂ) * ((N.descFactorial (paychaDeg m k) : ℂ) *
        ((N - paychaDeg m k).descFactorial j : ℂ)) := by exact_mod_cast hnat
  have hr_eq : ((r + 1 : ℕ) : ℂ) = (paychaDeg m k : ℂ) + (j : ℂ) + 1 := by push_cast [r]; ring
  rw [hcast, hr_eq]; field_simp [hD, hr1, hjf]; push_cast; ring

private lemma sum_paychaIndexSet_succ {M : Type*} [AddCommMonoid M] (N m : ℕ)
    (F : (Fin (m + 1) → ℕ) → M) :
    ∑ k' ∈ paychaIndexSet (N + 1) (m + 1), F k' =
      ∑ k ∈ paychaIndexSet N m, ∑ j ∈ Finset.range (N - paychaDeg m k + 1), F (Fin.snoc k j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun k' _ ↦ ⟨Fin.init k', k' (Fin.last m)⟩) (fun k' hk' ↦ ?_)
    (fun k₁ _ k₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun k' _ ↦ by rw [Fin.snoc_init_self])
  · rw [mem_paychaIndexSet] at hk'
    have hsnoc := (Fin.snoc_init_self k').symm; rw [hsnoc, paychaDeg_snoc] at hk'
    simp only [Finset.mem_sigma, mem_paychaIndexSet, Finset.mem_range]; omega
  · rw [Sigma.mk.inj_iff] at h
    rw [← Fin.snoc_init_self k₁, ← Fin.snoc_init_self k₂, h.1, eq_of_heq h.2]
  · simp only [Finset.mem_sigma, mem_paychaIndexSet, Finset.mem_range] at hp
    refine ⟨Fin.snoc p.1 p.2, ?_, by ext i <;> simp⟩
    rw [mem_paychaIndexSet, paychaDeg_snoc]; omega

/-- **Exact Noncommutative Monomial Paycha Identity**: in any `ℂ`-algebra `R`,
$(\rho + \varepsilon)^N$ equals the finite Paycha sum with powers of $\rho$ on the right. -/
theorem add_pow_eq_sum_paycha {R : Type*} [Ring R] [Algebra ℂ R] (N : ℕ) (ρ ε : R) :
    (ρ + ε) ^ N = ∑ n ∈ Finset.range (N + 1), ∑ k ∈ paychaIndexSet N n,
      paychaMonomialCoeff N n k • (adIterProd n k ρ ε * ρ ^ (N - paychaDeg n k)) := by
  induction N with
  | zero =>
    have h0 : paychaIndexSet 0 0 = {![]} := by ext k; simp [Subsingleton.elim k ![]]
    simp [h0, paychaMonomialCoeff_def]
  | succ N ih =>
    have h0set (M : ℕ) : paychaIndexSet M 0 = {![]} := by ext k; simp [Subsingleton.elim k ![]]
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hp1 (n : ℕ) : (∑ k ∈ paychaIndexSet N n,
          paychaMonomialCoeff N n k • (adIterProd n k ρ ε * ρ ^ (N - paychaDeg n k))) * ρ =
        ∑ k ∈ paychaIndexSet (N + 1) n,
          paychaMonomialCoeff N n k • (adIterProd n k ρ ε * ρ ^ (N + 1 - paychaDeg n k)) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (fun k hk ↦ mem_paychaIndexSet.mpr
          ((mem_paychaIndexSet.mp hk).trans (Nat.le_succ N))) fun k _ hk₀ ↦ ?_)
      · have hle := mem_paychaIndexSet.mp hk
        rw [smul_mul_assoc, mul_assoc, ← pow_succ,
          show N - paychaDeg n k + 1 = N + 1 - paychaDeg n k by omega]
      · simp [paychaMonomialCoeff_def,
          Nat.descFactorial_of_lt (not_le.mp (hk₀ ∘ mem_paychaIndexSet.mpr))]
    have hp1_top : ∑ k ∈ paychaIndexSet (N + 1) (N + 1), paychaMonomialCoeff N (N + 1) k •
        (adIterProd (N + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (N + 1) k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [paychaMonomialCoeff_def, Nat.descFactorial_of_lt (show N < paychaDeg (N + 1) k by
          rw [paychaDeg_def]; omega)]
    have hp2 (m : ℕ) : (∑ k ∈ paychaIndexSet N m,
          paychaMonomialCoeff N m k • (adIterProd m k ρ ε * ρ ^ (N - paychaDeg m k))) * ε =
        ∑ k' ∈ paychaIndexSet (N + 1) (m + 1),
          (paychaMonomialCoeff N m (Fin.init k') *
            ((N - paychaDeg m (Fin.init k')).choose (k' (Fin.last m)) : ℂ)) •
            (adIterProd (m + 1) k' ρ ε * ρ ^ (N + 1 - paychaDeg (m + 1) k')) := by
      rw [Finset.sum_mul, sum_paychaIndexSet_succ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_mul_assoc, mul_assoc, pow_mul_eq_sum_adIter_mul_pow, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : paychaDeg m k + j ≤ N := by
        have := Finset.mem_range.mp hj; have := mem_paychaIndexSet.mp hk; omega
      have hnsmul (c : ℕ) (x : R) : c • x = (c : ℂ) • x := (Nat.cast_smul_eq_nsmul ℂ c x).symm
      rw [Fin.init_snoc, Fin.snoc_last, mul_smul_comm, hnsmul, smul_smul, ← mul_assoc,
        mul_assoc (adIterProd m k ρ ε), ← mul_assoc (adIterProd m k ρ ε), ← adIterProd_snoc,
        paychaDeg_snoc, show N - paychaDeg m k - j = N + 1 - (paychaDeg m k + j + 1) by omega]
    simp_rw [hp1, hp2]
    rw [Finset.sum_range_succ' _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ' _ (N + 1),
      Finset.sum_range_succ (fun x ↦ ∑ k ∈ paychaIndexSet (N + 1) (x + 1),
        paychaMonomialCoeff (N + 1) (x + 1) k •
          (adIterProd (x + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (x + 1) k))) N]
    have htop0 : ∑ k ∈ paychaIndexSet (N + 1) 0,
        paychaMonomialCoeff N 0 k • (adIterProd 0 k ρ ε * ρ ^ (N + 1 - paychaDeg 0 k)) =
        ∑ k ∈ paychaIndexSet (N + 1) 0,
          paychaMonomialCoeff (N + 1) 0 k • (adIterProd 0 k ρ ε * ρ ^ (N + 1 - paychaDeg 0 k)) := by
      simp [h0set, paychaMonomialCoeff_def]
    have hterm (m : ℕ) : (∑ k ∈ paychaIndexSet (N + 1) (m + 1),
          (paychaMonomialCoeff N (m + 1) k + paychaMonomialCoeff N m (Fin.init k) *
            ((N - paychaDeg m (Fin.init k)).choose (k (Fin.last m)) : ℂ)) •
            (adIterProd (m + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (m + 1) k))) =
        ∑ k ∈ paychaIndexSet (N + 1) (m + 1), paychaMonomialCoeff (N + 1) (m + 1) k •
          (adIterProd (m + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (m + 1) k)) :=
      Finset.sum_congr rfl fun k' hk' ↦ by
        have hdeg := mem_paychaIndexSet.mp hk'; have hsnoc := (Fin.snoc_init_self k').symm
        rw [hsnoc, paychaDeg_snoc] at hdeg; congr 1
        simpa [← hsnoc] using (paychaMonomialCoeff_snoc_rec (N := N)
          (k := Fin.init k') (j := k' (Fin.last m)) (by omega)).symm
    have hmid : (∑ x ∈ Finset.range N, ∑ k ∈ paychaIndexSet (N + 1) (x + 1),
          paychaMonomialCoeff N (x + 1) k •
            (adIterProd (x + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (x + 1) k))) +
        ∑ x ∈ Finset.range N, ∑ k ∈ paychaIndexSet (N + 1) (x + 1),
          (paychaMonomialCoeff N x (Fin.init k) *
            ((N - paychaDeg x (Fin.init k)).choose (k (Fin.last x)) : ℂ)) •
            (adIterProd (x + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (x + 1) k)) =
        ∑ x ∈ Finset.range N, ∑ k ∈ paychaIndexSet (N + 1) (x + 1),
          paychaMonomialCoeff (N + 1) (x + 1) k •
            (adIterProd (x + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (x + 1) k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib]; simp_rw [← add_smul, hterm m]
    have htop : (∑ k ∈ paychaIndexSet (N + 1) (N + 1),
          (paychaMonomialCoeff N N (Fin.init k) *
            ((N - paychaDeg N (Fin.init k)).choose (k (Fin.last N)) : ℂ)) •
            (adIterProd (N + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (N + 1) k))) =
        ∑ k ∈ paychaIndexSet (N + 1) (N + 1), paychaMonomialCoeff (N + 1) (N + 1) k •
          (adIterProd (N + 1) k ρ ε * ρ ^ (N + 1 - paychaDeg (N + 1) k)) := by
      rw [← hterm N]; simp_rw [add_smul, Finset.sum_add_distrib, hp1_top, zero_add]
    rw [← hmid, ← htop, ← htop0]; abel

section AnalyticPaycha
variable {s : Type*} [Fintype s] [DecidableEq s]

/-- Matrix power series $f^{(m)}(X) = \sum_{K=0}^\infty \frac{(K+m)!}{K!}\,c_{K+m}\,(X - z_0 I)^K$
for scalar Taylor coefficients `c : ℕ → ℂ` centered at `z₀`. -/
def holomorphicDeriv (m : ℕ) (c : ℕ → ℂ) (z₀ : ℂ) (X : Matrix s s ℂ) : Matrix s s ℂ :=
  ∑' K : ℕ, (((K + m).descFactorial m : ℂ) * c (K + m)) • (X - z₀ • 1) ^ K

/-- Matrix functional evaluation $f(X) = \sum_{N=0}^\infty c_N (X - z_0 I)^N$. -/
def holomorphicFun (c : ℕ → ℂ) (z₀ : ℂ) (X : Matrix s s ℂ) : Matrix s s ℂ :=
  holomorphicDeriv 0 c z₀ X

theorem holomorphicDeriv_def (m : ℕ) (c : ℕ → ℂ) (z₀ : ℂ) (X : Matrix s s ℂ) :
    holomorphicDeriv m c z₀ X =
      ∑' K : ℕ, (((K + m).descFactorial m : ℂ) * c (K + m)) • (X - z₀ • 1) ^ K := by rfl

@[simp, grind =] theorem holomorphicFun_eq_holomorphicDeriv_zero (c : ℕ → ℂ) (z₀ : ℂ)
    (X : Matrix s s ℂ) : holomorphicFun c z₀ X = holomorphicDeriv 0 c z₀ X := by rfl

theorem holomorphicFun_def (c : ℕ → ℂ) (z₀ : ℂ) (X : Matrix s s ℂ) :
    holomorphicFun c z₀ X = ∑' N : ℕ, c N • (X - z₀ • 1) ^ N := by
  simp [holomorphicFun, holomorphicDeriv_def]

/-- Repaired operator-level Paycha $(n, k)$-term with $f^{(K)}(\rho)$ on the **right**. -/
def paychaRightTerm (c : ℕ → ℂ) (z₀ : ℂ) (n : ℕ) (k : Fin n → ℕ)
    (ρ ε : Matrix s s ℂ) : Matrix s s ℂ :=
  ((paychaDenom n k : ℂ)⁻¹) • (adIterProd n k ρ ε * holomorphicDeriv (paychaDeg n k) c z₀ ρ)

/-- Printed operator-level Paycha $(n, k)$-term (`main.tex`, l. 568) with $f^{(K)}(\rho)$ on the
**left**. -/
def paychaPrintedTerm (c : ℕ → ℂ) (z₀ : ℂ) (n : ℕ) (k : Fin n → ℕ)
    (ρ ε : Matrix s s ℂ) : Matrix s s ℂ :=
  ((paychaDenom n k : ℂ)⁻¹) • (holomorphicDeriv (paychaDeg n k) c z₀ ρ * adIterProd n k ρ ε)

/-- Homogeneous degree-$n$ polynomial Paycha block for $(A + \varepsilon)^N$. -/
def paychaHomogPoly {R : Type*} [Ring R] [Algebra ℂ R] (N n : ℕ) (A ε : R) : R :=
  ∑ k ∈ paychaIndexSet N n,
    paychaMonomialCoeff N n k • (adIterProd n k A ε * A ^ (N - paychaDeg n k))

/-- Homogeneous degree-$n$ Paycha term with $f$ evaluated degree-by-degree (`right` ordering). -/
def paychaHomogRight (c : ℕ → ℂ) (z₀ : ℂ) (n : ℕ) (ρ ε : Matrix s s ℂ) : Matrix s s ℂ :=
  ∑' N : ℕ, c N • paychaHomogPoly N n (ρ - z₀ • 1) ε

/-- Homogeneous degree-$n$ printed Paycha term (`left` ordering). -/
def paychaHomogPrinted (c : ℕ → ℂ) (z₀ : ℂ) (n : ℕ) (ρ ε : Matrix s s ℂ) : Matrix s s ℂ :=
  ∑' N : ℕ, c N • ∑ k ∈ paychaIndexSet N n,
    paychaMonomialCoeff N n k • ((ρ - z₀ • 1) ^ (N - paychaDeg n k) * adIterProd n k ρ ε)

theorem trace_paychaPrintedTerm_eq_trace_paychaRightTerm (c : ℕ → ℂ) (z₀ : ℂ) (n : ℕ)
    (k : Fin n → ℕ) (ρ ε : Matrix s s ℂ) :
    (paychaPrintedTerm c z₀ n k ρ ε).trace = (paychaRightTerm c z₀ n k ρ ε).trace := by
  simp only [paychaPrintedTerm, paychaRightTerm, Matrix.trace_smul,
    Matrix.trace_mul_comm (holomorphicDeriv _ c z₀ ρ)]

theorem trace_paychaHomogPrinted_eq_trace_paychaHomogRight (c : ℕ → ℂ) (z₀ : ℂ) (n : ℕ)
    (ρ ε : Matrix s s ℂ)
    (hs : Summable fun N ↦ c N • paychaHomogPoly N n (ρ - z₀ • 1) ε)
    (hs' : Summable fun N ↦ c N • ∑ k ∈ paychaIndexSet N n,
      paychaMonomialCoeff N n k • ((ρ - z₀ • 1) ^ (N - paychaDeg n k) * adIterProd n k ρ ε)) :
    (paychaHomogPrinted c z₀ n ρ ε).trace = (paychaHomogRight c z₀ n ρ ε).trace := by
  let trCLM : Matrix s s ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap s ℂ ℂ)
  change trCLM (paychaHomogPrinted c z₀ n ρ ε) = trCLM (paychaHomogRight c z₀ n ρ ε)
  rw [paychaHomogPrinted, paychaHomogRight, trCLM.map_tsum hs', trCLM.map_tsum hs]
  refine tsum_congr fun N ↦ ?_
  change (c N • ∑ k ∈ paychaIndexSet N n, paychaMonomialCoeff N n k •
      ((ρ - z₀ • 1) ^ (N - paychaDeg n k) * adIterProd n k ρ ε)).trace =
    (c N • paychaHomogPoly N n (ρ - z₀ • 1) ε).trace
  simp only [paychaHomogPoly, adIterProd_sub_smul_one, Matrix.trace_smul, Matrix.trace_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.trace_mul_comm ((ρ - z₀ • 1) ^ (N - paychaDeg n k))]

private noncomputable def wordBlock {R : Type*} [Ring R] [Algebra ℂ R] : ℕ → ℕ → R → R → R
  | 0, n, _, _ => if n = 0 then 1 else 0
  | N + 1, n, A, ε =>
    (if n ≤ N then wordBlock N n A ε * A else 0) +
      (if 0 < n then wordBlock N (n - 1) A ε * ε else 0)

private lemma add_smul_pow_eq_sum_wordBlock {R : Type*} [Ring R] [Algebra ℂ R]
    (N : ℕ) (t : ℂ) (A ε : R) :
    (A + t • ε) ^ N = ∑ n ∈ Finset.range (N + 1), t ^ n • wordBlock N n A ε := by
  induction N with
  | zero => simp [wordBlock]
  | succ N ih =>
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ]
    have htop : t ^ (N + 1) • (if N + 1 ≤ N then wordBlock N (N + 1) A ε * A else 0) = 0 := by
      simp [show ¬ (N + 1 ≤ N) by omega]
    have h1 : ∑ n ∈ Finset.range (N + 2), t ^ n • (if n ≤ N then wordBlock N n A ε * A else 0) =
        ∑ n ∈ Finset.range (N + 1), t ^ n • (wordBlock N n A ε * A) := by
      rw [Finset.sum_range_succ, htop, add_zero]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp [Nat.le_of_lt_succ (Finset.mem_range.mp hx)]
    have h2 : ∑ n ∈ Finset.range (N + 2),
          t ^ n • (if 0 < n then wordBlock N (n - 1) A ε * ε else 0) =
        ∑ n ∈ Finset.range (N + 1), t ^ (n + 1) • (wordBlock N n A ε * ε) := by
      rw [Finset.sum_range_succ']; simp
    simp_rw [wordBlock, smul_add, Finset.sum_add_distrib, h1, h2]

open Polynomial in
private lemma paychaHomogPoly_eq_wordBlock (N n : ℕ) (A ε : Matrix s s ℂ) :
    paychaHomogPoly N n A ε = wordBlock N n A ε := by
  by_cases hn : n ≤ N
  · ext i j
    let p : ℂ[X] := ∑ m ∈ Finset.range (N + 1), C (paychaHomogPoly N m A ε i j) * X ^ m
    let q : ℂ[X] := ∑ m ∈ Finset.range (N + 1), C (wordBlock N m A ε i j) * X ^ m
    have heval (t : ℂ) : p.eval t = q.eval t := by
      have hp1 : ((A + t • ε) ^ N) i j = p.eval t := by
        have hsum := congrArg (fun M : Matrix s s ℂ ↦ M i j) (add_pow_eq_sum_paycha N A (t • ε))
        rw [hsum]
        simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsm : ∑ k ∈ paychaIndexSet N m, paychaMonomialCoeff N m k •
            (adIterProd m k A (t • ε) * A ^ (N - paychaDeg m k)) =
            t ^ m • paychaHomogPoly N m A ε := by
          rw [paychaHomogPoly, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [adIterProd_smul_right, smul_mul_assoc, smul_comm _ (t ^ m)]
        have hij := congrArg (fun M : Matrix s s ℂ ↦ M i j) hsm
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (t ^ m)] using hij
      have hq1 : ((A + t • ε) ^ N) i j = q.eval t := by
        rw [add_smul_pow_eq_sum_wordBlock]
        simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact hp1.symm.trans hq1
    have hpq : p = q := eq_of_infinite_eval_eq p q (Set.infinite_univ.mono fun t _ ↦ heval t)
    simpa [p, q, finsetSum_coeff, coeff_C_mul_X_pow,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn)] using congrArg (fun r : ℂ[X] ↦ r.coeff n) hpq
  · have hemp : paychaIndexSet N n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := mem_paychaIndexSet.mp hk; have := paychaDeg_def n k; omega
    have hw0 : ∀ N n, N < n → wordBlock N n A ε = 0 := by
      intro N; induction N with
      | zero => intro n hn'; simp [wordBlock, Nat.ne_of_gt hn']
      | succ N ih =>
        intro n hn'; simp only [wordBlock, show ¬ n ≤ N by omega, ↓reduceIte, zero_add]
        split_ifs with h0
        · rw [ih (n - 1) (by omega), zero_mul]
        · rfl
    simp [paychaHomogPoly, hemp, hw0 N n (not_le.mp hn)]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_pow_le (A : Matrix s s ℂ) (K : ℕ) : ‖A ^ K‖ ≤ ‖A‖ ^ K := by
  cases K with
  | zero => simpa using Matrix.l2_opNorm_one_le
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_wordBlock_le (N n : ℕ) (A ε : Matrix s s ℂ) :
    ‖wordBlock N n A ε‖ ≤ (N.choose n : ℝ) * ‖A‖ ^ (N - n) * ‖ε‖ ^ n := by
  induction N generalizing n with
  | zero =>
    cases n with
    | zero => simpa [wordBlock] using Matrix.l2_opNorm_one_le
    | succ n => simp [wordBlock]
  | succ N ih =>
    simp only [wordBlock]; refine (norm_add_le _ _).trans ?_
    have h1 : ‖if n ≤ N then wordBlock N n A ε * A else 0‖ ≤
        (N.choose n : ℝ) * ‖A‖ ^ (N + 1 - n) * ‖ε‖ ^ n := by
      split_ifs with h
      · refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine (mul_le_mul_of_nonneg_right (ih n) (norm_nonneg A)).trans_eq ?_
        rw [show N + 1 - n = (N - n) + 1 by omega, pow_succ]; ring
      · rw [norm_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]; simp
    have h2 : ‖if 0 < n then wordBlock N (n - 1) A ε * ε else 0‖ ≤
        (if 0 < n then (N.choose (n - 1) : ℝ) * ‖A‖ ^ (N + 1 - n) * ‖ε‖ ^ n else 0) := by
      split_ifs with h
      · refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine (mul_le_mul_of_nonneg_right (ih (n - 1)) (norm_nonneg ε)).trans_eq ?_
        rw [show N - (n - 1) = N + 1 - n by omega, mul_assoc _ (‖ε‖ ^ (n - 1)) ‖ε‖,
          ← pow_succ, Nat.sub_add_cancel h]
      · simp
    cases n with
    | zero => simpa using h1
    | succ m =>
      have h2' : ‖if 0 < m + 1 then wordBlock N m A ε * ε else 0‖ ≤
          (N.choose m : ℝ) * ‖A‖ ^ (N + 1 - (m + 1)) * ‖ε‖ ^ (m + 1) := by simpa using h2
      refine (add_le_add h1 h2').trans_eq ?_
      rw [Nat.choose_succ_succ, add_comm (N.choose m)]; push_cast; ring

private lemma coeff_growth_of_lt_radius (c : ℕ → ℂ) {R : ℝ≥0∞}
    (hR : R ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) {x : ℝ≥0} (hx : (x : ℝ≥0∞) < R) :
    ∃ r₁ : ℝ≥0, x < r₁ ∧ 0 < (r₁ : ℝ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ‖c N‖ ≤ C / (r₁ : ℝ) ^ N := by
  obtain ⟨r₁, hr₁a, hr₁b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hx.trans_le hR)
  have hxlt : x < r₁ := ENNReal.coe_lt_coe.mp hr₁a
  have hr1_pos : (0 : ℝ) < r₁ := (NNReal.coe_nonneg x).trans_lt (NNReal.coe_lt_coe.mpr hxlt)
  obtain ⟨C, hCpos, hC⟩ := (FormalMultilinearSeries.ofScalars ℂ c).norm_mul_pow_le_of_lt_radius hr₁b
  refine ⟨r₁, hxlt, hr1_pos, C, hCpos, fun N ↦ (le_div_iff₀ (pow_pos hr1_pos N)).mpr ?_⟩
  simpa [FormalMultilinearSeries.ofScalars_norm_eq_mul,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin] using hC N

open scoped Matrix.Norms.L2Operator in
/-- Analytic Paycha convergence (homogeneous grouping): for `‖ρ - z₀ • 1‖₊ + ‖ε‖₊ < R`,
$f(\rho + \varepsilon) = \sum_{n=0}^\infty f_{\mathrm{homog}}(n, \rho, \varepsilon)$. -/
theorem holomorphicFun_add_eq_tsum_paychaHomogRight (c : ℕ → ℂ) (z₀ : ℂ) {R : ℝ≥0∞}
    (hR : R ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) {ρ ε : Matrix s s ℂ}
    (hball : ((‖ρ - z₀ • 1‖₊ + ‖ε‖₊ : ℝ≥0) : ℝ≥0∞) < R) :
    holomorphicFun c z₀ (ρ + ε) = ∑' n : ℕ, paychaHomogRight c z₀ n ρ ε := by
  set A := ρ - z₀ • 1
  have hsplit : ρ + ε - z₀ • 1 = A + ε := by simp only [A]; abel
  obtain ⟨r₁, hxlt, hr1_pos, C, hCpos, hnorm_c⟩ := coeff_growth_of_lt_radius c hR hball
  have hq : (‖A‖ + ‖ε‖) / (r₁ : ℝ) < 1 := (div_lt_one hr1_pos).mpr (by exact_mod_cast hxlt)
  have hgeom : Summable fun N : ℕ ↦ C * ((‖A‖ + ‖ε‖) / (r₁ : ℝ)) ^ N :=
    (summable_geometric_of_lt_one (div_nonneg (by positivity) hr1_pos.le) hq).mul_left C
  let F : ℕ → ℕ → Matrix s s ℂ := fun N n ↦ c N • paychaHomogPoly N n A ε
  have hF_zero {N n : ℕ} (hNn : N < n) : F N n = 0 := by
    have hemp : paychaIndexSet N n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := mem_paychaIndexSet.mp hk; have := paychaDeg_def n k; omega
    simp [F, paychaHomogPoly, hemp]
  have hrow_sum (N : ℕ) : (∑ n ∈ Finset.range (N + 1), ‖F N n‖) ≤
      C * ((‖A‖ + ‖ε‖) / (r₁ : ℝ)) ^ N := by
    calc ∑ n ∈ Finset.range (N + 1), ‖F N n‖
        ≤ ∑ n ∈ Finset.range (N + 1),
            ‖c N‖ * ((N.choose n : ℝ) * ‖A‖ ^ (N - n) * ‖ε‖ ^ n) :=
          Finset.sum_le_sum fun n _ ↦ by
            have hn := l2_opNorm_wordBlock_le N n A ε; rw [← paychaHomogPoly_eq_wordBlock] at hn
            simpa [F, norm_smul] using mul_le_mul_of_nonneg_left hn (norm_nonneg (c N))
      _ = ‖c N‖ * (‖A‖ + ‖ε‖) ^ N := by
          rw [← Finset.mul_sum, add_comm ‖A‖ ‖ε‖, add_pow]
          exact congrArg (‖c N‖ * ·) (Finset.sum_congr rfl fun n _ ↦ by ring)
      _ ≤ (C / (r₁ : ℝ) ^ N) * (‖A‖ + ‖ε‖) ^ N :=
          mul_le_mul_of_nonneg_right (hnorm_c N) (by positivity)
      _ = C * ((‖A‖ + ‖ε‖) / (r₁ : ℝ)) ^ N := by rw [div_pow]; ring
  have hrow_summable (N : ℕ) : Summable fun n ↦ ‖F N n‖ :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by
      rw [hF_zero (not_le.mp (by simpa using hn))]; simp
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow_summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
    rw [(hasSum_sum_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by
      rw [hF_zero (not_le.mp (by simpa using hn))]; simp).tsum_eq]
    exact hrow_sum N
  have hprod : Summable (Function.uncurry F) := hprod_norm.of_norm
  have h1 : ∀ N, Summable (F N) := fun N ↦ hprod.comp_injective (Prod.mk_right_injective N)
  have h2 : ∀ n, Summable fun N ↦ F N n := fun n ↦ hprod.comp_injective (Prod.mk_left_injective n)
  rw [holomorphicFun_def, hsplit]
  calc ∑' N : ℕ, c N • (A + ε) ^ N
      = ∑' N : ℕ, ∑' n : ℕ, F N n := tsum_congr fun N ↦ by
        rw [add_pow_eq_sum_paycha, Finset.smul_sum]
        change (∑ n ∈ Finset.range (N + 1), F N n) = ∑' n : ℕ, F N n
        exact (hasSum_sum_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦
          hF_zero (not_le.mp (by simpa using hn))).tsum_eq.symm
    _ = ∑' n : ℕ, ∑' N : ℕ, F N n := (hprod.tsum_comm' h1 h2).symm
    _ = ∑' n : ℕ, paychaHomogRight c z₀ n ρ ε := rfl

@[simp, grind =] theorem paychaHomogRight_zero (c : ℕ → ℂ) (z₀ : ℂ) (ρ ε : Matrix s s ℂ) :
    paychaHomogRight c z₀ 0 ρ ε = holomorphicFun c z₀ ρ := by
  have h0 (N : ℕ) : paychaIndexSet N 0 = {![]} := by ext k; simp [Subsingleton.elim k ![]]
  simp only [paychaHomogRight, paychaHomogPoly, h0, Finset.sum_singleton, paychaMonomialCoeff_def,
    paychaDeg_zero, Nat.descFactorial_zero, paychaDenom_zero, Nat.cast_one, div_one,
    adIterProd_zero, one_smul, one_mul, Nat.sub_zero, holomorphicFun_def]

@[simp, grind =] theorem paychaRightTerm_zero (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 0 → ℕ)
    (ρ ε : Matrix s s ℂ) : paychaRightTerm c z₀ 0 k ρ ε = holomorphicFun c z₀ ρ := by
  simp [paychaRightTerm, holomorphicFun_eq_holomorphicDeriv_zero]

@[simp, grind =] theorem paychaPrintedTerm_zero (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 0 → ℕ)
    (ρ ε : Matrix s s ℂ) : paychaPrintedTerm c z₀ 0 k ρ ε = holomorphicFun c z₀ ρ := by
  simp [paychaPrintedTerm, holomorphicFun_eq_holomorphicDeriv_zero]

theorem paychaRightTerm_one (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 1 → ℕ) (ρ ε : Matrix s s ℂ) :
    paychaRightTerm c z₀ 1 k ρ ε =
      (((k 0 + 1).factorial : ℂ)⁻¹) •
        (adIter (k 0) ρ ε * holomorphicDeriv (k 0 + 1) c z₀ ρ) := by
  simp [paychaRightTerm, paychaDenom_one, paychaDeg_def, adIterProd_one]

theorem paychaPrintedTerm_one (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 1 → ℕ) (ρ ε : Matrix s s ℂ) :
    paychaPrintedTerm c z₀ 1 k ρ ε =
      (((k 0 + 1).factorial : ℂ)⁻¹) •
        (holomorphicDeriv (k 0 + 1) c z₀ ρ * adIter (k 0) ρ ε) := by
  simp [paychaPrintedTerm, paychaDenom_one, paychaDeg_def, adIterProd_one]

theorem paychaRightTerm_two (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 2 → ℕ) (ρ ε : Matrix s s ℂ) :
    paychaRightTerm c z₀ 2 k ρ ε =
      ((((k 0 + 1) * (k 0 + k 1 + 2) * ((k 0).factorial * (k 1).factorial) : ℕ) : ℂ)⁻¹) •
        ((adIter (k 0) ρ ε * adIter (k 1) ρ ε) *
          holomorphicDeriv (k 0 + k 1 + 2) c z₀ ρ) := by
  simp [paychaRightTerm, paychaDenom_two, paychaDeg_def, adIterProd_two, Fin.sum_univ_two]

theorem paychaPrintedTerm_two (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 2 → ℕ) (ρ ε : Matrix s s ℂ) :
    paychaPrintedTerm c z₀ 2 k ρ ε =
      ((((k 0 + 1) * (k 0 + k 1 + 2) * ((k 0).factorial * (k 1).factorial) : ℕ) : ℂ)⁻¹) •
        (holomorphicDeriv (k 0 + k 1 + 2) c z₀ ρ *
          (adIter (k 0) ρ ε * adIter (k 1) ρ ε)) := by
  simp [paychaPrintedTerm, paychaDenom_two, paychaDeg_def, adIterProd_two, Fin.sum_univ_two]

private lemma descFactorial_le_pow (n m : ℕ) : n.descFactorial m ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n m) ih

open scoped Matrix.Norms.L2Operator in
theorem summable_holomorphicDeriv_of_lt_radius (m : ℕ) (c : ℕ → ℂ) (z₀ : ℂ) {R : ℝ≥0∞}
    (hR : R ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) {ρ : Matrix s s ℂ}
    (hball : ((‖ρ - z₀ • 1‖₊ : ℝ≥0) : ℝ≥0∞) < R) :
    Summable fun K : ℕ ↦
      (((K + m).descFactorial m : ℂ) * c (K + m)) • (ρ - z₀ • 1) ^ K := by
  by_cases hzero : ρ - z₀ • 1 = 0
  · refine summable_of_ne_finset_zero (s := {0}) fun K hK ↦ ?_
    simp [hzero, zero_pow (Finset.notMem_singleton.mp hK)]
  obtain ⟨r₁, hxlt, hr1_pos, C, hCpos, hnorm_c⟩ := coeff_growth_of_lt_radius c hR hball
  set x : ℝ := (‖ρ - z₀ • 1‖₊ : ℝ)
  have hx_pos : 0 < x := norm_pos_iff.mpr hzero
  have hq_pos : 0 < x / (r₁ : ℝ) := div_pos hx_pos hr1_pos
  have hq_lt : x / (r₁ : ℝ) < 1 := (div_lt_one hr1_pos).mpr (by exact_mod_cast hxlt)
  have hpow_sum : Summable fun K : ℕ ↦ ((K + m : ℝ) ^ m) * (x / (r₁ : ℝ)) ^ K := by
    have hshift : Summable fun N : ℕ ↦ (N : ℝ) ^ m * (x / (r₁ : ℝ)) ^ N := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one m
        (by simpa [Real.norm_of_nonneg hq_pos.le] using hq_lt : ‖x / (r₁ : ℝ)‖ < 1)
    refine (((summable_nat_add_iff m).mpr hshift).mul_left (((x / (r₁ : ℝ))⁻¹) ^ m)).congr
      fun K ↦ ?_
    rw [pow_add, ← mul_assoc, mul_comm (((x / (r₁ : ℝ))⁻¹) ^ m), mul_assoc, inv_pow, ← mul_assoc,
      mul_comm ((x / (r₁ : ℝ)) ^ K), ← mul_assoc]
    push_cast; field_simp [hq_pos.ne']
  refine Summable.of_norm_bounded (hpow_sum.mul_left (C / (r₁ : ℝ) ^ m)) fun K ↦ ?_
  rw [norm_smul, Complex.norm_mul, Complex.norm_natCast]
  have hdesc : ((K + m).descFactorial m : ℝ) ≤ (K + m : ℝ) ^ m := by
    exact_mod_cast descFactorial_le_pow (K + m) m
  have hpow_le : ‖(ρ - z₀ • 1) ^ K‖ ≤ x ^ K := by
    refine (l2_opNorm_pow_le _ K).trans_eq rfl
  have hc_le := hnorm_c (K + m)
  rw [pow_add] at hc_le
  calc ((K + m).descFactorial m : ℝ) * ‖c (K + m)‖ * ‖(ρ - z₀ • 1) ^ K‖
      ≤ ((K + m : ℝ) ^ m) * (C / ((r₁ : ℝ) ^ K * (r₁ : ℝ) ^ m)) * x ^ K :=
        mul_le_mul (mul_le_mul hdesc hc_le (norm_nonneg _) (by positivity)) hpow_le
          (norm_nonneg _) (by positivity)
    _ = (C / (r₁ : ℝ) ^ m) * (((K + m : ℝ) ^ m) * (x / (r₁ : ℝ)) ^ K) := by
        rw [div_pow]; ring

theorem trace_holomorphicDeriv_mul_adIter_eq_zero (m j : ℕ) (c : ℕ → ℂ) (z₀ : ℂ)
    {ρ ε : Matrix s s ℂ} (hj : 1 ≤ j)
    (hs : Summable fun K : ℕ ↦ (((K + m).descFactorial m : ℂ) * c (K + m)) • (ρ - z₀ • 1) ^ K) :
    (holomorphicDeriv m c z₀ ρ * adIter j ρ ε).trace = 0 := by
  let L : Matrix s s ℂ →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap s ℂ ℂ)).comp
      (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ (adIter j ρ ε)))
  change L (holomorphicDeriv m c z₀ ρ) = 0
  rw [holomorphicDeriv_def, L.map_tsum hs]
  have hcomm : Commute (ρ - z₀ • 1) ρ :=
    Commute.sub_left (Commute.refl ρ) ((Commute.one_left ρ).smul_left z₀)
  have hterm (K : ℕ) :
      L ((((K + m).descFactorial m : ℂ) * c (K + m)) • (ρ - z₀ • 1) ^ K) = 0 := by
    change (((((K + m).descFactorial m : ℂ) * c (K + m)) • (ρ - z₀ • 1) ^ K) *
      adIter j ρ ε).trace = 0
    rw [Matrix.smul_mul, Matrix.trace_smul,
      trace_mul_adIter_of_commute (hcomm.pow_left K) ε hj, smul_zero]
  simp_rw [hterm, tsum_zero]

theorem trace_paychaRightTerm_one_eq_zero_of_pos (c : ℕ → ℂ) (z₀ : ℂ) (k : Fin 1 → ℕ)
    (ρ ε : Matrix s s ℂ) (hk : 1 ≤ k 0)
    (hs : Summable fun K : ℕ ↦
      (((K + (k 0 + 1)).descFactorial (k 0 + 1) : ℂ) * c (K + (k 0 + 1))) • (ρ - z₀ • 1) ^ K) :
    (paychaRightTerm c z₀ 1 k ρ ε).trace = 0 := by
  rw [← trace_paychaPrintedTerm_eq_trace_paychaRightTerm, paychaPrintedTerm_one,
    Matrix.trace_smul, trace_holomorphicDeriv_mul_adIter_eq_zero _ _ c z₀ hk hs, smul_zero]

open scoped Matrix.Norms.L2Operator in
theorem trace_paychaRightTerm_one_eq_zero_of_lt_radius (c : ℕ → ℂ) (z₀ : ℂ) {R : ℝ≥0∞}
    (hR : R ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius) (k : Fin 1 → ℕ)
    {ρ : Matrix s s ℂ} (ε : Matrix s s ℂ) (hk : 1 ≤ k 0)
    (hball : ((‖ρ - z₀ • 1‖₊ : ℝ≥0) : ℝ≥0∞) < R) :
    (paychaRightTerm c z₀ 1 k ρ ε).trace = 0 :=
  trace_paychaRightTerm_one_eq_zero_of_pos c z₀ k ρ ε hk
    (summable_holomorphicDeriv_of_lt_radius (k 0 + 1) c z₀ hR hball)

/-- **Proposition 4 Erratum Counterexample** (`main.tex`, ll. 564–571): For $f(z) = z^2$ and
non-commuting `Fin 2` matrices $\rho = \mathrm{diag}(1, 2)$, $\varepsilon = E_{01}$, the
printed operator-level Paycha series with $f^{(K)}(\rho)$ on the left evaluates to
$\rho^2 + 3\rho\varepsilon - \varepsilon\rho + \varepsilon^2 \neq (\rho + \varepsilon)^2$,
whereas placing $f^{(K)}(\rho)$ on the right (`paychaRightTerm`) recovers $(\rho + \varepsilon)^2$.
-/
theorem exists_paychaPrintedTerm_ne_sq :
    ∃ (ρ ε : Matrix (Fin 2) (Fin 2) ℂ),
      let c : ℕ → ℂ := fun N ↦ if N = 2 then 1 else 0
      holomorphicFun c 0 (ρ + ε) = (ρ + ε) ^ 2 ∧
      (∑' k : Fin 0 → ℕ, paychaPrintedTerm c 0 0 k ρ ε) +
        (∑' k : Fin 1 → ℕ, paychaPrintedTerm c 0 1 k ρ ε) +
        (∑' k : Fin 2 → ℕ, paychaPrintedTerm c 0 2 k ρ ε) =
        ρ ^ 2 + (3 : ℂ) • (ρ * ε) - ε * ρ + ε ^ 2 ∧
      (∑' k : Fin 0 → ℕ, paychaPrintedTerm c 0 0 k ρ ε) +
        (∑' k : Fin 1 → ℕ, paychaPrintedTerm c 0 1 k ρ ε) +
        (∑' k : Fin 2 → ℕ, paychaPrintedTerm c 0 2 k ρ ε) ≠ (ρ + ε) ^ 2 ∧
      (∑' k : Fin 0 → ℕ, paychaRightTerm c 0 0 k ρ ε) +
        (∑' k : Fin 1 → ℕ, paychaRightTerm c 0 1 k ρ ε) +
        (∑' k : Fin 2 → ℕ, paychaRightTerm c 0 2 k ρ ε) = (ρ + ε) ^ 2 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
  let ε : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let c : ℕ → ℂ := fun N ↦ if N = 2 then 1 else 0
  refine ⟨ρ, ε, ?_⟩
  have hfun (X : Matrix (Fin 2) (Fin 2) ℂ) : holomorphicFun c 0 X = X ^ 2 := by
    rw [holomorphicFun_def, tsum_eq_single 2]
    · simp [c]
    · intro N hN; simp [c, hN]
  have hderiv1 : holomorphicDeriv 1 c 0 ρ = (2 : ℂ) • ρ := by
    rw [holomorphicDeriv_def, tsum_eq_single 1]
    · simp [c]
    · intro K hK; simp [c, show K + 1 ≠ 2 by omega]
  have hderiv2 : holomorphicDeriv 2 c 0 ρ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [holomorphicDeriv_def, tsum_eq_single 0]
    · simp [c]
    · intro K hK; simp [c, hK]
  have hderiv_ge (m : ℕ) (hm : 3 ≤ m) : holomorphicDeriv m c 0 ρ = 0 := by
    rw [holomorphicDeriv_def]
    simp [c, show ∀ K, K + m ≠ 2 by omega]
  have h0_pr : (∑' k : Fin 0 → ℕ, paychaPrintedTerm c 0 0 k ρ ε) = ρ ^ 2 := by
    rw [tsum_eq_single (![] : Fin 0 → ℕ) fun k hk ↦ absurd (Subsingleton.elim k ![]) hk,
      paychaPrintedTerm_zero, hfun ρ]
  have h0_rt : (∑' k : Fin 0 → ℕ, paychaRightTerm c 0 0 k ρ ε) = ρ ^ 2 := by
    rw [tsum_eq_single (![] : Fin 0 → ℕ) fun k hk ↦ absurd (Subsingleton.elim k ![]) hk,
      paychaRightTerm_zero, hfun ρ]
  have h1_supp (k : Fin 1 → ℕ) (hk : k ∉ ({![0], ![1]} : Finset (Fin 1 → ℕ))) : 3 ≤ k 0 + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_contra hlt
    have hk2 : k 0 = 0 ∨ k 0 = 1 := by omega
    rcases hk2 with h0 | h1
    · exact hk.1 (by ext i; fin_cases i; exact h0)
    · exact hk.2 (by ext i; fin_cases i; exact h1)
  have h1_ne : (![0] : Fin 1 → ℕ) ≠ ![1] := fun h ↦ by
    have := congrFun h 0; simp at this
  have h1_pr : (∑' k : Fin 1 → ℕ, paychaPrintedTerm c 0 1 k ρ ε) =
      (3 : ℂ) • (ρ * ε) - ε * ρ := by
    rw [tsum_eq_sum (s := {![0], ![1]}) fun k hk ↦ by
      rw [paychaPrintedTerm_one, hderiv_ge (k 0 + 1) (h1_supp k hk), Matrix.zero_mul, smul_zero],
      Finset.sum_pair h1_ne]
    simp only [paychaPrintedTerm_one, Matrix.cons_val_zero, zero_add, hderiv1, hderiv2,
      Nat.factorial_one, Nat.cast_one, inv_one, adIter_zero, adIter_succ_apply, adOp_def,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num; module
  have h1_rt : (∑' k : Fin 1 → ℕ, paychaRightTerm c 0 1 k ρ ε) = ρ * ε + ε * ρ := by
    rw [tsum_eq_sum (s := {![0], ![1]}) fun k hk ↦ by
      rw [paychaRightTerm_one, hderiv_ge (k 0 + 1) (h1_supp k hk), Matrix.mul_zero, smul_zero],
      Finset.sum_pair h1_ne]
    simp only [paychaRightTerm_one, Matrix.cons_val_zero, zero_add, hderiv1, hderiv2,
      Nat.factorial_one, Nat.cast_one, inv_one, adIter_zero, adIter_succ_apply, adOp_def,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num; module
  have h2_supp (k : Fin 2 → ℕ) (hk : k ≠ ![0, 0]) : 3 ≤ k 0 + k 1 + 2 := by
    by_contra hlt
    exact hk (by ext i; fin_cases i <;> dsimp <;> omega)
  have h2_pr : (∑' k : Fin 2 → ℕ, paychaPrintedTerm c 0 2 k ρ ε) = ε ^ 2 := by
    rw [tsum_eq_single (![0, 0] : Fin 2 → ℕ) fun k hk ↦ by
      rw [paychaPrintedTerm_two, hderiv_ge (k 0 + k 1 + 2) (h2_supp k hk), Matrix.zero_mul,
        smul_zero]]
    simp [paychaPrintedTerm_two, hderiv2, smul_smul, sq]
  have h2_rt : (∑' k : Fin 2 → ℕ, paychaRightTerm c 0 2 k ρ ε) = ε ^ 2 := by
    rw [tsum_eq_single (![0, 0] : Fin 2 → ℕ) fun k hk ↦ by
      rw [paychaRightTerm_two, hderiv_ge (k 0 + k 1 + 2) (h2_supp k hk), Matrix.mul_zero,
        smul_zero]]
    simp [paychaRightTerm_two, hderiv2, smul_smul, sq]
  refine ⟨hfun (ρ + ε), ?_, ?_, ?_⟩
  · rw [h0_pr, h1_pr, h2_pr]; abel
  · rw [h0_pr, h1_pr, h2_pr]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    norm_num [ρ, ε, sq, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [h0_rt, h1_rt, h2_rt]; simp only [sq, add_mul, mul_add]; abel

end AnalyticPaycha
end PaychaFormula
end Papers.arxiv_2407_06378
