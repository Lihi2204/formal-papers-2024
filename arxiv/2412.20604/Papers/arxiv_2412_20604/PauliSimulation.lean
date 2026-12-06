module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrea Delgado, Shuzhou
   Wang, Zhenhua Wang, "Error estimates and higher order Trotter product formulas in
   Jordan-Banach algebras", arXiv:2412.20604, https://arxiv.org/abs/2412.20604, DOI:
   https://doi.org/10.1016/j.laa.2025.10.032. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20604.TaylorSeries
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Pauli Matrix Simulation, Error Scaling, and State Fidelity

Formalization of Section 5 (`\label{sec:example}`, Subsections 5.1–5.2) of Chehade, Delgado,
S. Wang, and Z. Wang (`arXiv:2412.20604`) under standard Lean axioms:

1. **Associative product formulas**: `assocExactEvol`, `assocJ1`, `assocS2Ham`,
   `suzukiOrder3Param`, `assocS3`, and `assocQ3Ham`, time-reversal symmetry, and `O(t^2)`–`O(t^5)`
   asymptotic error scalings in any unital Banach `ℂ`-algebra.
2. **Pauli exponentials & Frobenius error**: sinusoidal
   exponentials for `TauCeti.pauli v`, $2\pi$/$4\pi$-periodicity of `assocJ1`, `assocS2Ham`, and
   `assocQ3Ham`, and axis exactness when `t * d₁ = 0` or `t * d₂ = 0`.
3. **State fidelity (`\label{sec:statefidelity}`, Eq (5.7))**:
   closed-form evolution for `H = α Z + β X`, `ketZero`, `stateError` bounds and scalings on
   general states and `|0⟩`, and strict separation at `α = β = 1`.

Source correspondence: `main_20251030.tex` Section 5. Errata: none.
-/

public section

noncomputable section

open Complex Filter Matrix Topology
open scoped ComplexConjugate Matrix Nat

namespace Papers.arxiv_2412_20604

/-! ### 1. Associative Hamiltonian Trotter Approximants and Error Scaling -/

section AssociativeTrotterDefs

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Module ℂ 𝔸]

/-- Exact unitary time evolution `exp (-i t (A + B))` in a topological `ℂ`-algebra. -/
def assocExactEvol (A B : 𝔸) (t : ℝ) : 𝔸 :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B))

theorem assocExactEvol_def (A B : 𝔸) (t : ℝ) :
    assocExactEvol A B t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + B)) := by
  rw [assocExactEvol]

@[simp] theorem assocExactEvol_at_zero (A B : 𝔸) : assocExactEvol A B 0 = 1 := by
  simp [assocExactEvol_def]

/-- First-order Lie–Trotter product formula `J_1(t) = exp(-i t A) * exp(-i t B)`. -/
def assocJ1 (A B : 𝔸) (t : ℝ) : 𝔸 :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) * NormedSpace.exp ((-Complex.I * (t : ℂ)) • B)

theorem assocJ1_def (A B : 𝔸) (t : ℝ) :
    assocJ1 A B t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • B) := by rw [assocJ1]

@[simp] theorem assocJ1_at_zero (A B : 𝔸) : assocJ1 A B 0 = 1 := by simp [assocJ1_def]

/-- Second-order symmetric Strang / Trotter–Suzuki product formula
`S_2(t) = exp(-i t A / 2) * exp(-i t B) * exp(-i t A / 2)`. -/
def assocS2Ham (A B : 𝔸) (t : ℝ) : 𝔸 :=
  NormedSpace.exp ((-Complex.I * (t : ℂ) / 2) • A) *
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • B) *
    NormedSpace.exp ((-Complex.I * (t : ℂ) / 2) • A)

theorem assocS2Ham_def (A B : 𝔸) (t : ℝ) :
    assocS2Ham A B t = NormedSpace.exp ((-Complex.I * (t : ℂ) / 2) • A) *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • B) *
      NormedSpace.exp ((-Complex.I * (t : ℂ) / 2) • A) := by rw [assocS2Ham]

@[simp] theorem assocS2Ham_at_zero (A B : 𝔸) : assocS2Ham A B 0 = 1 := by simp [assocS2Ham_def]

/-- Suzuki's third/fourth-order splitting parameter `(2 - 2 ^ (1 / 3))⁻¹`. -/
def suzukiOrder3Param : ℝ := (2 - (2 : ℝ) ^ ((3 : ℝ)⁻¹))⁻¹

theorem suzukiOrder3Param_def : suzukiOrder3Param = (2 - (2 : ℝ) ^ ((3 : ℝ)⁻¹))⁻¹ := by
  rw [suzukiOrder3Param]

private lemma two_rpow_inv_three_cubed : ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma two_sub_two_rpow_inv_three_pos : 0 < 2 - (2 : ℝ) ^ ((3 : ℝ)⁻¹) := by
  by_contra hle; push Not at hle
  have hp : (2 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 := by gcongr; linarith
  rw [two_rpow_inv_three_cubed] at hp; norm_num at hp

theorem suzukiOrder3Param_pos : 0 < suzukiOrder3Param := by
  rw [suzukiOrder3Param_def]; exact inv_pos.mpr two_sub_two_rpow_inv_three_pos

theorem suzukiOrder3Param_sum_eq_one :
    2 * suzukiOrder3Param + (1 - 2 * suzukiOrder3Param) = 1 := by ring

theorem suzukiOrder3Param_cube_sum_eq_zero :
    2 * suzukiOrder3Param ^ 3 + (1 - 2 * suzukiOrder3Param) ^ 3 = 0 := by
  rw [suzukiOrder3Param_def]; set q : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)
  have hne : 2 - q ≠ 0 := two_sub_two_rpow_inv_three_pos.ne'
  field_simp [hne]
  rw [show (2 + (2 - q - 2) ^ 3 : ℝ) = 2 - q ^ 3 by ring, two_rpow_inv_three_cubed, sub_self,
    mul_zero]

/-- Third/fourth-order symmetric Trotter–Suzuki product formula
`S_3(t) = S_2(p t) * S_2((1 - 2 p) t) * S_2(p t)`. -/
def assocS3 (A B : 𝔸) (t : ℝ) : 𝔸 :=
  let p := suzukiOrder3Param
  assocS2Ham A B (p * t) * assocS2Ham A B ((1 - 2 * p) * t) * assocS2Ham A B (p * t)

theorem assocS3_def (A B : 𝔸) (t : ℝ) :
    assocS3 A B t = let p := suzukiOrder3Param
      assocS2Ham A B (p * t) * assocS2Ham A B ((1 - 2 * p) * t) * assocS2Ham A B (p * t) := by
  rw [assocS3]

@[simp] theorem assocS3_at_zero (A B : 𝔸) : assocS3 A B 0 = 1 := by simp [assocS3_def]

/-- Third-order associative Jordan–Trotter linear combination of unitaries
`Q_3(t) = (2 / 3) S_2(A, B, t) + (2 / 3) S_2(B, A, t) - (1 / 6) (J_1(A, B, t) + J_1(B, A, t))`. -/
def assocQ3Ham (A B : 𝔸) (t : ℝ) : 𝔸 :=
  (2 / 3 : ℂ) • assocS2Ham A B t + (2 / 3 : ℂ) • assocS2Ham B A t -
    (1 / 6 : ℂ) • (assocJ1 A B t + assocJ1 B A t)

theorem assocQ3Ham_def (A B : 𝔸) (t : ℝ) :
    assocQ3Ham A B t = (2 / 3 : ℂ) • assocS2Ham A B t + (2 / 3 : ℂ) • assocS2Ham B A t -
      (1 / 6 : ℂ) • (assocJ1 A B t + assocJ1 B A t) := by rw [assocQ3Ham]

@[simp] theorem assocQ3Ham_at_zero (A B : 𝔸) : assocQ3Ham A B 0 = 1 := by
  rw [assocQ3Ham_def, assocS2Ham_at_zero, assocS2Ham_at_zero, assocJ1_at_zero, assocJ1_at_zero,
    ← two_smul ℂ (1 : 𝔸), smul_smul, ← add_smul, ← sub_smul]; norm_num

end AssociativeTrotterDefs

section AssociativeTrotterAsymptotics

section CoeffHelpers

private lemma cauchyMulCoeff_zero {J : Type*} [Mul J] [AddCommMonoid J] (a b : ℕ → J) :
    cauchyMulCoeff a b 0 = a 0 * b 0 := by simp [cauchyMulCoeff_def]
private lemma cauchyMulCoeff_one {J : Type*} [Mul J] [AddCommMonoid J] (a b : ℕ → J) :
    cauchyMulCoeff a b 1 = a 0 * b 1 + a 1 * b 0 := by
  simp [cauchyMulCoeff_def, Finset.sum_range_succ]
private lemma cauchyMulCoeff_two {J : Type*} [Mul J] [AddCommMonoid J] (a b : ℕ → J) :
    cauchyMulCoeff a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := by
  simp [cauchyMulCoeff_def, Finset.sum_range_succ]
private lemma cauchyMulCoeff_three {J : Type*} [Mul J] [AddCommMonoid J] (a b : ℕ → J) :
    cauchyMulCoeff a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := by
  simp [cauchyMulCoeff_def, Finset.sum_range_succ]

private lemma palindrome_inv {M : Type*} [Monoid M] {a b a' b' : M}
    (ha : a' * a = 1) (hb : b' * b = 1) : (a' * b' * a') * (a * b * a) = 1 := by
  simp only [mul_assoc]; rw [← mul_assoc a' a, ha, one_mul, ← mul_assoc b' b, hb, one_mul, ha]

private lemma real_ofReal_pow_isBigO (N : ℕ) :
    (fun t : ℝ ↦ (t : ℂ) ^ N) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N :=
  Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun t ↦ by
    rw [one_mul, norm_pow, Complex.norm_real, norm_pow]⟩

private lemma isBigO_pow_le {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} {m n : ℕ}
    (hmn : m ≤ n) (hu : u =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n) :
    u =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
  refine hu.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) m) (pow_le_one₀ (abs_nonneg t) ht.le)

private lemma isBigO_const_mul_pow (c : ℝ) (n : ℕ) :
    (fun t : ℝ ↦ c * t ^ n) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n :=
  (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ n) (𝓝 (0 : ℝ))).const_mul_left c

private lemma isBigO_pow_scale (c : ℝ) (n : ℕ) :
    (fun t : ℝ ↦ (c * t) ^ n) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ n :=
  (isBigO_const_mul_pow (c ^ n) n).congr (fun t ↦ by rw [mul_pow]) (fun _ ↦ rfl)

private lemma isBigO_real_of_hasEntireCoeffSeries_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : ℂ → E} {a b : ℕ → E}
    (hf : HasEntireCoeffSeries ℂ f a) (hg : HasEntireCoeffSeries ℂ g b) {N : ℕ}
    (hcoeff : ∀ k < N, a k = b k) :
    (fun t : ℝ ↦ f (t : ℂ) - g (t : ℂ)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N := by
  have hsub : (fun z : ℂ ↦ f z - g z) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ N :=
    ((hf.isBigO_sub_sum N).sub (hg.isBigO_sub_sum N)).congr (fun z ↦ by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k (Finset.mem_range.mp hk)]]; abel)
      (fun _ ↦ rfl)
  exact (hsub.comp_tendsto (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero)).trans
    (real_ofReal_pow_isBigO N)

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

private def expSmulSeries (X : 𝔸) (n : ℕ) : 𝔸 := ((n ! : ℂ)⁻¹) • X ^ n
private lemma expSmulSeries_zero (X : 𝔸) : expSmulSeries X 0 = 1 := by simp [expSmulSeries]
private lemma expSmulSeries_one (X : 𝔸) : expSmulSeries X 1 = X := by simp [expSmulSeries]
private lemma expSmulSeries_two (X : 𝔸) : expSmulSeries X 2 = (2⁻¹ : ℂ) • X ^ 2 := by
  simp [expSmulSeries]
private lemma expSmulSeries_three (X : 𝔸) : expSmulSeries X 3 = (6⁻¹ : ℂ) • X ^ 3 := by
  rw [expSmulSeries, show ((Nat.factorial 3 : ℕ) : ℂ)⁻¹ = 6⁻¹ by norm_num]

private def complexS2Coeff (X Y : 𝔸) : ℕ → 𝔸 :=
  cauchyMulCoeff (cauchyMulCoeff (fun n ↦ (2⁻¹ : ℂ) ^ n • expSmulSeries X n) (expSmulSeries Y))
    (fun n ↦ (2⁻¹ : ℂ) ^ n • expSmulSeries X n)

private lemma complexS2Coeff_zero (X Y : 𝔸) : complexS2Coeff X Y 0 = 1 := by
  simp [complexS2Coeff, cauchyMulCoeff_zero, expSmulSeries_zero]
private lemma complexS2Coeff_one (X Y : 𝔸) : complexS2Coeff X Y 1 = X + Y := by
  rw [complexS2Coeff, cauchyMulCoeff_one, cauchyMulCoeff_zero, cauchyMulCoeff_one]
  simp only [pow_zero, one_smul, pow_one, expSmulSeries_zero, expSmulSeries_one, one_mul, mul_one]
  module
private lemma complexS2Coeff_two (X Y : 𝔸) : complexS2Coeff X Y 2 = (2⁻¹ : ℂ) • (X + Y) ^ 2 := by
  rw [complexS2Coeff, cauchyMulCoeff_two, cauchyMulCoeff_zero, cauchyMulCoeff_one,
    cauchyMulCoeff_two]
  simp only [pow_zero, one_smul, pow_one, expSmulSeries_zero, expSmulSeries_one,
    expSmulSeries_two, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    pow_two, add_mul, mul_add]; module
private lemma complexS2Coeff_three (X Y : 𝔸) :
    complexS2Coeff X Y 3 = (6⁻¹ : ℂ) • (X ^ 3 + Y ^ 3) + (4⁻¹ : ℂ) • (X * Y ^ 2 + Y ^ 2 * X) +
      (8⁻¹ : ℂ) • (X ^ 2 * Y + Y * X ^ 2) + (4⁻¹ : ℂ) • (X * Y * X) := by
  rw [complexS2Coeff, cauchyMulCoeff_three, cauchyMulCoeff_zero, cauchyMulCoeff_one,
    cauchyMulCoeff_two, cauchyMulCoeff_three]
  simp only [expSmulSeries_zero, expSmulSeries_one, expSmulSeries_two, expSmulSeries_three,
    pow_zero, one_smul, one_mul, mul_one, add_mul, smul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, pow_succ, mul_assoc]; module

private lemma real_smul_negI (A : 𝔸) (t : ℝ) :
    (t : ℂ) • ((-Complex.I) • A) = (-Complex.I * (t : ℂ)) • A := by rw [smul_smul, mul_comm]
private lemma real_half_smul_negI (A : 𝔸) (t : ℝ) :
    ((t : ℂ) / 2) • ((-Complex.I) • A) = (-Complex.I * (t : ℂ) / 2) • A := by
  rw [smul_smul]; congr 1; ring

end CoeffHelpers

variable {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra ℂ 𝔸]

private lemma exp_neg_mul_exp (x : 𝔸) : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
  let _instQ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl x)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem assocExactEvol_neg_mul_self (A B : 𝔸) (t : ℝ) :
    assocExactEvol A B (-t) * assocExactEvol A B t = 1 := by
  rw [assocExactEvol_def, assocExactEvol_def, Complex.ofReal_neg, mul_neg, neg_smul]
  exact exp_neg_mul_exp _

theorem assocS2Ham_neg_mul_self (A B : 𝔸) (t : ℝ) :
    assocS2Ham A B (-t) * assocS2Ham A B t = 1 := by
  rw [assocS2Ham_def, assocS2Ham_def, Complex.ofReal_neg, mul_neg, neg_div, neg_smul, neg_smul]
  exact palindrome_inv (exp_neg_mul_exp _) (exp_neg_mul_exp _)

theorem assocS3_neg_mul_self (A B : 𝔸) (t : ℝ) :
    assocS3 A B (-t) * assocS3 A B t = 1 := by
  rw [assocS3_def, assocS3_def]; dsimp only; set p := suzukiOrder3Param
  rw [show p * (-t) = -(p * t) by ring, show (1 - 2 * p) * (-t) = -((1 - 2 * p) * t) by ring]
  exact palindrome_inv (assocS2Ham_neg_mul_self A B (p * t))
    (assocS2Ham_neg_mul_self A B ((1 - 2 * p) * t))

private lemma hasEntireCoeffSeries_normedExp (X : 𝔸) :
    HasEntireCoeffSeries ℂ (fun z : ℂ ↦ NormedSpace.exp (z • X)) (expSmulSeries X) := by
  rw [hasEntireCoeffSeries_iff]; intro z
  have hterm (n : ℕ) : z ^ n • expSmulSeries X n = ((n ! : ℂ)⁻¹) • (z • X) ^ n := by
    rw [expSmulSeries, smul_pow, smul_smul, smul_smul, mul_comm (z ^ n)]
  simp_rw [hterm]
  exact ⟨NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (z • X),
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • X)⟩

private lemma hasEntireCoeffSeries_assocMul {f g : ℂ → 𝔸} {a b : ℕ → 𝔸}
    (hf : HasEntireCoeffSeries ℂ f a) (hg : HasEntireCoeffSeries ℂ g b) :
    HasEntireCoeffSeries ℂ (fun z ↦ f z * g z) (cauchyMulCoeff a b) := by
  rw [hasEntireCoeffSeries_iff]; intro z
  have hterm (n : ℕ) : z ^ n • cauchyMulCoeff a b n =
      ∑ k ∈ Finset.range (n + 1), (z ^ k • a k) * (z ^ (n - k) • b (n - k)) := by
    rw [cauchyMulCoeff_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_mul_smul_comm, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp_rw [hterm]
  refine ⟨@summable_norm_sum_mul_range_of_summable_norm 𝔸 _
    (fun k ↦ z ^ k • a k) (fun k ↦ z ^ k • b k) (hf.summable_norm z) (hg.summable_norm z), ?_⟩
  rw [← (hf.hasSum z).tsum_eq, ← (hg.hasSum z).tsum_eq]
  exact @hasSum_sum_range_mul_of_summable_norm 𝔸 _ _
    (fun k ↦ z ^ k • a k) (fun k ↦ z ^ k • b k) (hf.summable_norm z) (hg.summable_norm z)

omit [CompleteSpace 𝔸] in
private lemma hasEntireCoeffSeries_comp_mul {f : ℂ → 𝔸} {a : ℕ → 𝔸}
    (hf : HasEntireCoeffSeries ℂ f a) (c : ℂ) :
    HasEntireCoeffSeries ℂ (fun z ↦ f (c * z)) (fun n ↦ c ^ n • a n) := by
  rw [hasEntireCoeffSeries_iff]; intro z
  have hterm (n : ℕ) : z ^ n • (c ^ n • a n) = (c * z) ^ n • a n := by
    rw [smul_smul, mul_pow, mul_comm (z ^ n)]
  simp_rw [hterm]; exact ⟨hf.summable_norm (c * z), hf.hasSum (c * z)⟩

private def complexS2 (X Y : 𝔸) (z : ℂ) : 𝔸 :=
  NormedSpace.exp ((z / 2) • X) * NormedSpace.exp (z • Y) * NormedSpace.exp ((z / 2) • X)

private lemma hasEntireCoeffSeries_complexS2 (X Y : 𝔸) :
    HasEntireCoeffSeries ℂ (complexS2 X Y) (complexS2Coeff X Y) := by
  have hhalf : HasEntireCoeffSeries ℂ (fun z : ℂ ↦ NormedSpace.exp ((z / 2) • X))
      (fun n ↦ (2⁻¹ : ℂ) ^ n • expSmulSeries X n) := by
    simpa only [div_eq_inv_mul] using
      hasEntireCoeffSeries_comp_mul (hasEntireCoeffSeries_normedExp X) (2⁻¹ : ℂ)
  exact hasEntireCoeffSeries_assocMul
    (hasEntireCoeffSeries_assocMul hhalf (hasEntireCoeffSeries_normedExp Y)) hhalf

/-- First-order asymptotic error `assocExactEvol A B t - assocJ1 A B t = O(t ^ 2)`. -/
theorem assocExactEvol_sub_assocJ1_isBigO (A B : 𝔸) :
    (fun t : ℝ ↦ assocExactEvol A B t - assocJ1 A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  let X : 𝔸 := (-Complex.I) • A; let Y : 𝔸 := (-Complex.I) • B
  have hO := isBigO_real_of_hasEntireCoeffSeries_eq (hasEntireCoeffSeries_normedExp (X + Y))
    (hasEntireCoeffSeries_assocMul (hasEntireCoeffSeries_normedExp X)
      (hasEntireCoeffSeries_normedExp Y)) (N := 2) fun k hk ↦ by
    rcases k with _ | _ | k
    · simp [cauchyMulCoeff_zero, expSmulSeries_zero]
    · simp [cauchyMulCoeff_one, expSmulSeries_zero, expSmulSeries_one, add_comm]
    · omega
  refine hO.congr (fun t ↦ ?_) (fun _ ↦ rfl)
  rw [assocExactEvol_def, assocJ1_def, smul_add, real_smul_negI, real_smul_negI, ← smul_add]

/-- Second-order asymptotic error `assocExactEvol A B t - assocS2Ham A B t = O(t ^ 3)`. -/
theorem assocExactEvol_sub_assocS2Ham_isBigO (A B : 𝔸) :
    (fun t : ℝ ↦ assocExactEvol A B t - assocS2Ham A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
  let X : 𝔸 := (-Complex.I) • A; let Y : 𝔸 := (-Complex.I) • B
  have hO := isBigO_real_of_hasEntireCoeffSeries_eq (hasEntireCoeffSeries_normedExp (X + Y))
    (hasEntireCoeffSeries_complexS2 X Y) (N := 3) fun k hk ↦ by
    rcases k with _ | _ | _ | k
    · rw [expSmulSeries_zero, complexS2Coeff_zero]
    · rw [expSmulSeries_one, complexS2Coeff_one]
    · rw [expSmulSeries_two, complexS2Coeff_two]
    · omega
  refine hO.congr (fun t ↦ ?_) (fun _ ↦ rfl)
  dsimp only [complexS2]
  rw [assocExactEvol_def, assocS2Ham_def, smul_add, real_smul_negI, real_smul_negI,
    real_half_smul_negI, ← smul_add]

/-- Third-order asymptotic error `assocExactEvol A B t - assocQ3Ham A B t = O(t ^ 4)`. -/
theorem assocExactEvol_sub_assocQ3Ham_isBigO (A B : 𝔸) :
    (fun t : ℝ ↦ assocExactEvol A B t - assocQ3Ham A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
  let X : 𝔸 := (-Complex.I) • A; let Y : 𝔸 := (-Complex.I) • B
  let g : ℂ → 𝔸 := fun z ↦ (2 / 3 : ℂ) • complexS2 X Y z + (2 / 3 : ℂ) • complexS2 Y X z -
    (1 / 6 : ℂ) • (NormedSpace.exp (z • X) * NormedSpace.exp (z • Y) +
      NormedSpace.exp (z • Y) * NormedSpace.exp (z • X))
  let cXY := cauchyMulCoeff (expSmulSeries X) (expSmulSeries Y)
  let cYX := cauchyMulCoeff (expSmulSeries Y) (expSmulSeries X)
  let b : ℕ → 𝔸 := fun n ↦ (2 / 3 : ℂ) • complexS2Coeff X Y n +
    (2 / 3 : ℂ) • complexS2Coeff Y X n - (1 / 6 : ℂ) • (cXY n + cYX n)
  have hg : HasEntireCoeffSeries ℂ g b :=
    (((hasEntireCoeffSeries_complexS2 X Y).const_smul (2 / 3 : ℂ)).add
      ((hasEntireCoeffSeries_complexS2 Y X).const_smul (2 / 3 : ℂ))).sub
      (((hasEntireCoeffSeries_assocMul (hasEntireCoeffSeries_normedExp X)
        (hasEntireCoeffSeries_normedExp Y)).add
        (hasEntireCoeffSeries_assocMul (hasEntireCoeffSeries_normedExp Y)
          (hasEntireCoeffSeries_normedExp X))).const_smul (1 / 6 : ℂ))
  have hcJ0 : cXY 0 + cYX 0 = (2 : ℂ) • (1 : 𝔸) := by
    simp [cXY, cYX, cauchyMulCoeff_zero, expSmulSeries_zero, two_smul]
  have hcJ1 : cXY 1 + cYX 1 = (2 : ℂ) • (X + Y) := by
    simp only [cXY, cYX, cauchyMulCoeff_one, expSmulSeries_zero, expSmulSeries_one, one_mul,
      mul_one]; module
  have hcJ2 : cXY 2 + cYX 2 = (X + Y) ^ 2 := by
    simp only [cXY, cYX, cauchyMulCoeff_two, expSmulSeries_zero, expSmulSeries_one,
      expSmulSeries_two, one_mul, mul_one, pow_two, add_mul, mul_add]; module
  have hcJ3 : cXY 3 + cYX 3 = (3⁻¹ : ℂ) • (X ^ 3 + Y ^ 3) +
      (2⁻¹ : ℂ) • (X * Y ^ 2 + Y ^ 2 * X + X ^ 2 * Y + Y * X ^ 2) := by
    simp only [cXY, cYX, cauchyMulCoeff_three, expSmulSeries_zero, expSmulSeries_one,
      expSmulSeries_two, expSmulSeries_three, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have hcube : (X + Y) ^ 3 = X ^ 3 + Y ^ 3 + X * Y ^ 2 + Y ^ 2 * X + X ^ 2 * Y +
      Y * X ^ 2 + X * Y * X + Y * X * Y := by
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_assoc]; abel
  have hO := isBigO_real_of_hasEntireCoeffSeries_eq (hasEntireCoeffSeries_normedExp (X + Y)) hg
    (N := 4) fun k hk ↦ by
    dsimp only [b]; rcases k with _ | _ | _ | _ | k
    · rw [expSmulSeries_zero, complexS2Coeff_zero, complexS2Coeff_zero, hcJ0]; module
    · rw [expSmulSeries_one, complexS2Coeff_one, complexS2Coeff_one, hcJ1, add_comm Y X]; module
    · rw [expSmulSeries_two, complexS2Coeff_two, complexS2Coeff_two, hcJ2, add_comm Y X]; module
    · rw [expSmulSeries_three, complexS2Coeff_three, complexS2Coeff_three, hcJ3, hcube]; module
    · omega
  refine hO.congr (fun t ↦ ?_) (fun _ ↦ rfl)
  dsimp only [g, complexS2]
  rw [assocExactEvol_def, assocQ3Ham_def, assocS2Ham_def, assocS2Ham_def, assocJ1_def, assocJ1_def,
    smul_add, real_smul_negI, real_smul_negI, real_half_smul_negI, real_half_smul_negI,
    ← smul_add]

private def complexS3 (X Y : 𝔸) (z : ℂ) : 𝔸 :=
  let p : ℂ := (suzukiOrder3Param : ℂ)
  let q : ℂ := ((1 - 2 * suzukiOrder3Param : ℝ) : ℂ)
  complexS2 X Y (p * z) * complexS2 X Y (q * z) * complexS2 X Y (p * z)

private lemma complexS2_neg_mul_self (X Y : 𝔸) (z : ℂ) :
    complexS2 X Y (-z) * complexS2 X Y z = 1 := by
  rw [complexS2, complexS2, neg_div, neg_smul, neg_smul]
  exact palindrome_inv (exp_neg_mul_exp _) (exp_neg_mul_exp _)

private lemma complexS3_neg_mul_self (X Y : 𝔸) (z : ℂ) :
    complexS3 X Y (-z) * complexS3 X Y z = 1 := by
  rw [complexS3, complexS3]
  set p : ℂ := (suzukiOrder3Param : ℂ); set q : ℂ := ((1 - 2 * suzukiOrder3Param : ℝ) : ℂ)
  rw [show p * (-z) = -(p * z) by ring, show q * (-z) = -(q * z) by ring]
  exact palindrome_inv (complexS2_neg_mul_self X Y (p * z))
    (complexS2_neg_mul_self X Y (q * z))

private lemma hasEntireCoeffSeries_complexS3 (X Y : 𝔸) :
    ∃ c : ℕ → 𝔸, HasEntireCoeffSeries ℂ (complexS3 X Y) c ∧
      c 0 = expSmulSeries (X + Y) 0 ∧ c 1 = expSmulSeries (X + Y) 1 ∧
      c 2 = expSmulSeries (X + Y) 2 ∧ c 3 = expSmulSeries (X + Y) 3 := by
  let p : ℂ := (suzukiOrder3Param : ℂ); let q : ℂ := ((1 - 2 * suzukiOrder3Param : ℝ) : ℂ)
  let c1 : ℕ → 𝔸 := fun n ↦ p ^ n • complexS2Coeff X Y n
  let c2 : ℕ → 𝔸 := fun n ↦ q ^ n • complexS2Coeff X Y n
  let c := cauchyMulCoeff (cauchyMulCoeff c1 c2) c1
  have hpq1 : p + q + p = 1 := by dsimp only [p, q]; push_cast; ring
  have hpq3 : p ^ 3 + q ^ 3 + p ^ 3 = 0 := by
    have hcast : (2 : ℂ) * p ^ 3 + q ^ 3 = 0 := by
      dsimp only [p, q]; exact_mod_cast suzukiOrder3Param_cube_sum_eq_zero
    linear_combination hcast
  refine ⟨c, hasEntireCoeffSeries_assocMul (hasEntireCoeffSeries_assocMul
      (hasEntireCoeffSeries_comp_mul (hasEntireCoeffSeries_complexS2 X Y) p)
      (hasEntireCoeffSeries_comp_mul (hasEntireCoeffSeries_complexS2 X Y) q))
      (hasEntireCoeffSeries_comp_mul (hasEntireCoeffSeries_complexS2 X Y) p),
    by simp [c, c1, c2, cauchyMulCoeff_zero, complexS2Coeff_zero, expSmulSeries_zero], ?_, ?_, ?_⟩
  · simp only [c, c1, c2, cauchyMulCoeff_one, cauchyMulCoeff_zero, pow_zero, one_smul, pow_one,
      complexS2Coeff_zero, complexS2Coeff_one, expSmulSeries_one, one_mul, mul_one]
    rw [← add_assoc, ← add_smul, ← add_smul, hpq1, one_smul]
  · simp only [c, c1, c2, cauchyMulCoeff_two, cauchyMulCoeff_one, cauchyMulCoeff_zero, pow_zero,
      one_smul, pow_one, one_pow, complexS2Coeff_zero, complexS2Coeff_one, complexS2Coeff_two,
      expSmulSeries_two, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
    rw [show q • (X + Y) + p • (X + Y) = (q + p) • (X + Y) by rw [← add_smul],
      smul_mul_assoc, smul_smul, ← pow_two]
    simp only [← add_smul, add_assoc]
    congr 1; linear_combination (2⁻¹ : ℂ) * hpq1 * (p + q + p + 1)
  · simp only [c, c1, c2, cauchyMulCoeff_three, cauchyMulCoeff_two, cauchyMulCoeff_one,
      cauchyMulCoeff_zero, pow_zero, one_smul, pow_one, complexS2Coeff_zero, complexS2Coeff_one,
      complexS2Coeff_two, expSmulSeries_three, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    rw [← pow_two, show q • (X + Y) + p • (X + Y) = (q + p) • (X + Y) by rw [← add_smul],
      show (q ^ 2 * 2⁻¹) • (X + Y) ^ 2 + (q * p) • (X + Y) ^ 2 + (p ^ 2 * 2⁻¹) • (X + Y) ^ 2 =
        (q ^ 2 * 2⁻¹ + q * p + p ^ 2 * 2⁻¹) • (X + Y) ^ 2 by rw [← add_smul, ← add_smul]]
    simp only [smul_mul_assoc, smul_smul, ← pow_succ (X + Y) 2, ← pow_succ' (X + Y) 2,
      show (2 + 1 : ℕ) = 3 from rfl]
    have hcoeff : p ^ 2 * 2⁻¹ * (q + p) + p * (q ^ 2 * 2⁻¹ + q * p + p ^ 2 * 2⁻¹) +
        (q ^ 2 * 2⁻¹ * p + q * (p ^ 2 * 2⁻¹)) = (6⁻¹ : ℂ) := by
      linear_combination (6⁻¹ : ℂ) * ((p + q + p) ^ 2 + (p + q + p) + 1) * hpq1 -
        (6⁻¹ : ℂ) * hpq3
    trans ((p ^ 3 + q ^ 3 + p ^ 3) • complexS2Coeff X Y 3 +
      (p ^ 2 * 2⁻¹ * (q + p) + p * (q ^ 2 * 2⁻¹ + q * p + p ^ 2 * 2⁻¹) +
        (q ^ 2 * 2⁻¹ * p + q * (p ^ 2 * 2⁻¹))) • (X + Y) ^ 3)
    · simp only [add_smul]; abel
    · rw [hpq3, zero_smul, zero_add, hcoeff]

omit [CompleteSpace 𝔸] in
private lemma complexS3_real_eq_assocS3 (A B : 𝔸) (t : ℝ) :
    complexS3 ((-Complex.I) • A) ((-Complex.I) • B) (t : ℂ) = assocS3 A B t := by
  have hS2 (s : ℝ) : complexS2 ((-Complex.I) • A) ((-Complex.I) • B) ((s : ℂ) * (t : ℂ)) =
      assocS2Ham A B (s * t) := by
    have hs1 : ((s : ℂ) * (t : ℂ) / 2) * (-Complex.I) = -Complex.I * ((s : ℂ) * (t : ℂ)) / 2 := by
      ring
    have hs2 : ((s : ℂ) * (t : ℂ)) * (-Complex.I) = -Complex.I * ((s : ℂ) * (t : ℂ)) := by ring
    rw [complexS2, assocS2Ham_def, Complex.ofReal_mul]; simp only [smul_smul, hs1, hs2]
  rw [complexS3, assocS3_def, hS2 suzukiOrder3Param, hS2 (1 - 2 * suzukiOrder3Param)]

private lemma eq_zero_of_pow_four_smul_isBigO_pow_five {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : E}
    (h : (fun z : ℂ ↦ z ^ 4 • ((2 : ℂ) • v)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 5) : v = 0 := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (h.comp_tendsto (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero))
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖(2 : ℂ) • v‖ ≤ C * t := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    simp only [Function.comp_def, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0] at ht
    rw [norm_smul]; exact le_of_mul_le_mul_left (ht.trans_eq (by ring)) (pow_pos ht0 4)
  have h20 : (2 : ℂ) • v = 0 := norm_le_zero_iff.mp <| ge_of_tendsto
    (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero C)).mono_left
      nhdsWithin_le_nhds) hle
  rw [← one_smul ℂ v, show (1 : ℂ) = (2⁻¹ : ℂ) * 2 by norm_num, mul_smul, h20, smul_zero]

/-- Fourth-order asymptotic error `assocExactEvol A B t - assocS3 A B t = O(t ^ 5)` arising from
time-reversal symmetry of `assocS3`. -/
theorem assocExactEvol_sub_assocS3_isBigO_pow_five (A B : 𝔸) :
    (fun t : ℝ ↦ assocExactEvol A B t - assocS3 A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 5 := by
  let X : 𝔸 := (-Complex.I) • A; let Y : 𝔸 := (-Complex.I) • B
  let E : ℂ → 𝔸 := fun z ↦ NormedSpace.exp (z • (X + Y))
  let e : ℕ → 𝔸 := expSmulSeries (X + Y)
  have hE : HasEntireCoeffSeries ℂ E e := hasEntireCoeffSeries_normedExp (X + Y)
  obtain ⟨c, hc, hc0, hc1, hc2, hc3⟩ := hasEntireCoeffSeries_complexS3 X Y
  let Δ : ℂ → 𝔸 := fun z ↦ complexS3 X Y z - E z
  have hΔ : HasEntireCoeffSeries ℂ Δ (fun n ↦ c n - e n) := hc.sub hE
  have hc_lt4 : ∀ k < 4, c k = e k := fun k hk ↦ by
    rcases k with _ | _ | _ | _ | k <;> [exact hc0; exact hc1; exact hc2; exact hc3; omega]
  have hsum4 (z : ℂ) : (∑ k ∈ Finset.range 4, z ^ k • (c k - e k)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hc_lt4 k (Finset.mem_range.mp hk), sub_self, smul_zero]
  have hΔ4 : Δ =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 4 :=
    (hΔ.isBigO_sub_sum 4).congr (fun z ↦ by rw [hsum4, sub_zero]) (fun _ ↦ rfl)
  have htneg : Tendsto (fun z : ℂ ↦ -z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    continuous_neg.tendsto' 0 0 neg_zero
  have hΔneg4 : (fun z : ℂ ↦ Δ (-z)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 4 :=
    (hΔ4.comp_tendsto htneg).congr (fun _ ↦ rfl) fun z ↦ by dsimp only [Function.comp_def]; ring
  have hF1 : (fun z : ℂ ↦ complexS3 X Y z - 1) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 1 := by
    simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, hc0,
      expSmulSeries_zero] using hc.isBigO_sub_sum 1
  have hE1 : (fun z : ℂ ↦ E (-z) - 1) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 1 :=
    ((by simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, e,
        expSmulSeries_zero] using hE.isBigO_sub_sum 1 :
        (fun z : ℂ ↦ E z - 1) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 1).comp_tendsto htneg).trans
      (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun z ↦ by simp⟩)
  have hident (z : ℂ) :
      Δ (-z) + Δ z = -(Δ (-z) * (complexS3 X Y z - 1) + (E (-z) - 1) * Δ z) := by
    have hid : complexS3 X Y (-z) * complexS3 X Y z - E (-z) * E z = 0 := by
      rw [complexS3_neg_mul_self, show E (-z) * E z = 1 from by
        dsimp only [E]; rw [neg_smul]; exact exp_neg_mul_exp _, sub_self]
    rw [show complexS3 X Y (-z) * complexS3 X Y z - E (-z) * E z =
        Δ (-z) + Δ z + (Δ (-z) * (complexS3 X Y z - 1) + (E (-z) - 1) * Δ z) from by
      dsimp only [Δ]; simp only [mul_sub, sub_mul, one_mul, mul_one]; abel] at hid
    exact eq_neg_of_add_eq_zero_left hid
  have hsum_neg : (fun z : ℂ ↦ Δ (-z) + Δ z) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 5 :=
    (((hΔneg4.mul hF1).congr (fun _ ↦ rfl) fun z ↦ (pow_add z 4 1).symm).add
      ((hE1.mul hΔ4).congr (fun _ ↦ rfl) fun z ↦ (pow_add z 1 4).symm)).neg_left.congr
        (fun z ↦ (hident z).symm) (fun _ ↦ rfl)
  have hΔ5 : (fun z : ℂ ↦ Δ z - z ^ 4 • (c 4 - e 4)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 5 :=
    (hΔ.isBigO_sub_sum 5).congr
      (fun z ↦ by rw [Finset.sum_range_succ, hsum4, zero_add]) (fun _ ↦ rfl)
  have hΔneg5 : (fun z : ℂ ↦ Δ (-z) - z ^ 4 • (c 4 - e 4)) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ 5 :=
    (hΔ5.comp_tendsto htneg).congr_left (fun z ↦ by
      dsimp only [Function.comp_def]; rw [show (-z) ^ 4 = z ^ 4 by ring]) |>.trans
      (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_def]; rw [one_mul, show (-z) ^ 5 = -(z ^ 5) by ring, norm_neg]⟩)
  have hc4 : c 4 = e 4 := sub_eq_zero.mp <| eq_zero_of_pow_four_smul_isBigO_pow_five <|
    (hsum_neg.sub (hΔneg5.add hΔ5)).congr (fun z ↦ by rw [two_smul, smul_add]; abel) (fun _ ↦ rfl)
  have hO := isBigO_real_of_hasEntireCoeffSeries_eq hE hc (N := 5) fun k hk ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk4 | rfl
    · exact (hc_lt4 k hk4).symm
    · exact hc4.symm
  refine hO.congr (fun t ↦ ?_) (fun _ ↦ rfl)
  dsimp only [E]
  rw [assocExactEvol_def, ← complexS3_real_eq_assocS3, smul_add, real_smul_negI, real_smul_negI,
    ← smul_add]

/-- Third-order asymptotic error `assocExactEvol A B t - assocS3 A B t = O(t ^ 4)`. -/
theorem assocExactEvol_sub_assocS3_isBigO_pow_four (A B : 𝔸) :
    (fun t : ℝ ↦ assocExactEvol A B t - assocS3 A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 :=
  isBigO_pow_le (by norm_num) (assocExactEvol_sub_assocS3_isBigO_pow_five A B)

end AssociativeTrotterAsymptotics

/-! ### 2. Pauli Matrices, Sinusoidal Pauli Exponential, and Periodicity -/

section PauliMatrices

/-- Pauli-$X$ matrix `σ₁ = !![0, 1; 1, 0]` via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
/-- Pauli-$Y$ matrix `σ₂ = !![0, -i; i, 0]` via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
/-- Pauli-$Z$ matrix `σ₃ = !![1, 0; 0, -1]` via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rw [pauliX]
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rw [pauliY]
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rw [pauliZ]

theorem pauliX_entries : pauliX = !![(0 : ℂ), 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, TauCeti.pauli_apply]
theorem pauliY_entries : pauliY = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_def, TauCeti.pauli_apply]
theorem pauliZ_entries : pauliZ = !![(1 : ℂ), 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def, TauCeti.pauli_apply]

@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
@[simp] theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
@[simp] theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_entries, pauliY_entries, pauliZ_entries]
theorem pauliY_mul_pauliX : pauliY * pauliX = -Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_entries, pauliY_entries, pauliZ_entries]
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_entries, pauliX_entries, pauliY_entries]
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_entries, pauliX_entries, pauliY_entries]
theorem pauliZ_add_pauliX_anticomm : pauliZ * pauliX + pauliX * pauliZ = 0 := by
  rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, neg_smul, add_neg_cancel]

/-- Expansion of `TauCeti.pauli v` in the Pauli basis. -/
theorem pauli_eq_linComb (v : Fin 3 → ℝ) :
    TauCeti.pauli v = (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, pauliX_entries, pauliY_entries, pauliZ_entries]; ring

theorem pauli_d1_d2_eq (d₁ d₂ : ℝ) :
    (d₁ : ℂ) • pauliX + (d₂ : ℂ) • pauliY = TauCeti.pauli ![d₁, d₂, 0] := by
  rw [pauli_eq_linComb]; simp

theorem pauliZX_eq_pauli (α β : ℝ) :
    (α : ℂ) • pauliZ + (β : ℂ) • pauliX = TauCeti.pauli ![β, 0, α] := by
  rw [pauli_eq_linComb]; simp [add_comm]

/-- Nilpotent Pauli exponential when `v ⬝ᵥ v = 0`: `exp((-i t) • pauli v) = 1 - (i t) • pauli v`.
-/
theorem exp_neg_I_smul_pauli_of_dotProduct_eq_zero {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) =
      1 - (Complex.I * (t : ℂ)) • TauCeti.pauli v := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I * (t : ℂ)) • TauCeti.pauli v
  have hsq : A * A = 0 := by
    rw [smul_mul_smul_comm, TauCeti.pauli_mul_self, hv, Complex.ofReal_zero, zero_smul, smul_zero]
  have hpow : ∀ n : ℕ, 2 ≤ n → A ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [pow_add, pow_two, hsq, mul_zero]
  have hfin : HasSum (fun n : ℕ ↦ ((n ! : ℂ)⁻¹) • A ^ n) (1 + A) := by
    rw [← show (∑ n ∈ Finset.range 2, ((n ! : ℂ)⁻¹) • A ^ n) = 1 + A by
      simp [Finset.sum_range_succ]]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦
      by rw [hpow n (Nat.not_lt.mp (by simpa only [Finset.mem_range] using hn)), smul_zero]
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) A, hfin.tsum_eq]
  dsimp only [A]; rw [neg_mul, neg_smul, sub_eq_add_neg]

private lemma exp_neg_I_smul_involutive_matrix {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U * U = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • U) =
      Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (Real.sin θ : ℂ)) • U := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 + U)
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 - U)
  have hPP : P * P = P := by
    simp only [P, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hU,
      show 1 + U + (U + 1) = (2 : ℂ) • (1 + U) by rw [two_smul]; abel, smul_smul]; norm_num
  have hQQ : Q * Q = Q := by
    simp only [Q, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hU,
      show 1 - U - (U - 1) = (2 : ℂ) • (1 - U) by rw [two_smul]; abel, smul_smul]; norm_num
  have hPQ : P * Q = 0 := by
    simp only [P, Q, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hU,
      show 1 + U - (U + 1) = (0 : Matrix (Fin 2) (Fin 2) ℂ) by abel, smul_zero]
  have hQP : Q * P = 0 := by
    simp only [P, Q, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hU,
      show 1 - U + (U - 1) = (0 : Matrix (Fin 2) (Fin 2) ℂ) by abel, smul_zero]
  have hadd : P + Q = 1 := by
    simp only [P, Q, ← smul_add, show 1 + U + (1 - U) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      by rw [two_smul]; abel, smul_smul]; norm_num
  have hsub : P - Q = U := by
    simp only [P, Q, ← smul_sub, show 1 + U - (1 - U) = (2 : ℂ) • U by rw [two_smul]; abel,
      smul_smul]; norm_num
  let z : ℂ := -Complex.I * (θ : ℂ)
  have hpow : ∀ n : ℕ, (z • U) ^ n = z ^ n • P + (-z) ^ n • Q := fun n ↦ by
    induction n with
    | zero => simp [hadd]
    | succ n ih =>
      rw [pow_succ, ih, show z • U = z • P + (-z) • Q by rw [← hsub, smul_sub, neg_smul]; abel,
        add_mul, mul_add, mul_add]
      simp only [smul_mul_smul_comm, hPP, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add,
        ← pow_succ]
  have hs (w : ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ) :
      HasSum (fun n : ℕ ↦ ((n ! : ℂ)⁻¹ * w ^ n) • R) (Complex.exp w • R) := by
    simpa only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w).smul_const R
  have hsum : HasSum (fun n : ℕ ↦ ((n ! : ℂ)⁻¹) • (z • U) ^ n)
      (Complex.exp z • P + Complex.exp (-z) • Q) :=
    ((hs z P).add (hs (-z) Q)).congr_fun fun n ↦ by
      rw [hpow n, smul_add, smul_smul _ _ P, smul_smul _ _ Q]
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) (z • U), hsum.tsum_eq]
  have hz1 : -z = (θ : ℂ) * Complex.I := by dsimp only [z]; ring
  have hz2 : z = (-(θ : ℂ)) * Complex.I := by dsimp only [z]; ring
  have hcos : (Complex.exp z + Complex.exp (-z)) * 2⁻¹ = (Real.cos θ : ℂ) := by
    rw [hz1, hz2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]; ring
  have hsin : (Complex.exp z - Complex.exp (-z)) * 2⁻¹ = -(Complex.I * (Real.sin θ : ℂ)) := by
    rw [hz1, hz2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]; ring
  rw [← Complex.coe_smul, sub_eq_add_neg, ← neg_smul, ← hcos, ← hsin]
  simp only [P, Q, smul_add, smul_sub, smul_smul, add_mul, sub_mul, add_smul, sub_smul]; abel

/-- Closed-form sinusoidal Pauli exponential when `v ⬝ᵥ v ≠ 0`:
`exp((-i t) • pauli v) = cos(t √(v ⬝ᵥ v)) • 1 - (i sin(t √(v ⬝ᵥ v)) / √(v ⬝ᵥ v)) • pauli v`. -/
theorem exp_neg_I_smul_pauli_of_dotProduct_ne_zero {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v ≠ 0) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) =
      Real.cos (t * √(v ⬝ᵥ v)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (t * √(v ⬝ᵥ v)) / √(v ⬝ᵥ v) : ℝ) : ℂ)) •
          TauCeti.pauli v := by
  let r : ℝ := √(v ⬝ᵥ v)
  have hnonneg : 0 ≤ v ⬝ᵥ v := by simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (lt_of_le_of_ne hnonneg hv.symm)).ne'
  let U : Matrix (Fin 2) (Fin 2) ℂ := (r⁻¹ : ℂ) • TauCeti.pauli v
  have hU : U * U = 1 := by
    dsimp only [U]
    rw [smul_mul_smul_comm, TauCeti.pauli_mul_self, smul_smul, ← Real.sq_sqrt hnonneg]
    push_cast; rw [show (r : ℂ)⁻¹ * (r : ℂ)⁻¹ * (r : ℂ) ^ 2 = 1 by field_simp [hrC], one_smul]
  have harg :
      (-Complex.I * (t : ℂ)) • TauCeti.pauli v = (-Complex.I * ((t * r : ℝ) : ℂ)) • U := by
    dsimp only [U]; rw [smul_smul]; push_cast; congr 1; field_simp [hrC]
  rw [harg, exp_neg_I_smul_involutive_matrix hU (t * r)]
  dsimp only [U]; rw [smul_smul]; push_cast; congr 2; ring

/-- General closed-form sinusoidal Pauli exponential for any `v : Fin 3 → ℝ` and `t : ℝ`. -/
theorem exp_neg_I_smul_pauli (v : Fin 3 → ℝ) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) =
      Real.cos (t * √(v ⬝ᵥ v)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I *
          ((if v ⬝ᵥ v = 0 then t else Real.sin (t * √(v ⬝ᵥ v)) / √(v ⬝ᵥ v) : ℝ) : ℂ)) •
            TauCeti.pauli v := by
  split_ifs with hv
  · rw [hv, Real.sqrt_zero, mul_zero, Real.cos_zero, one_smul]
    exact exp_neg_I_smul_pauli_of_dotProduct_eq_zero hv t
  · exact exp_neg_I_smul_pauli_of_dotProduct_ne_zero hv t

/-- Closed-form sinusoidal exponential along any unit Pauli vector `v ⬝ᵥ v = 1`. -/
theorem exp_neg_I_smul_pauli_unit {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) =
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin t : ℂ)) • TauCeti.pauli v := by
  rw [exp_neg_I_smul_pauli_of_dotProduct_ne_zero (by rw [hv]; norm_num), hv, Real.sqrt_one,
    mul_one, div_one]

/-- Exact $2\pi$-periodicity of `t ↦ exp((-i t) • pauli v)` for any unit vector `v ⬝ᵥ v = 1`. -/
theorem exp_neg_I_smul_pauli_add_two_pi {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) • TauCeti.pauli v) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) := by
  rw [exp_neg_I_smul_pauli_unit hv, exp_neg_I_smul_pauli_unit hv, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- Half-period sign flip `exp((-i (t + π)) • pauli v) = -exp((-i t) • pauli v)` when
`v ⬝ᵥ v = 1`. -/
theorem exp_neg_I_smul_pauli_add_pi {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * ((t + Real.pi : ℝ) : ℂ)) • TauCeti.pauli v) =
      -NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) := by
  rw [exp_neg_I_smul_pauli_unit hv, exp_neg_I_smul_pauli_unit hv, Real.cos_add_pi,
    Real.sin_add_pi, Complex.ofReal_neg, neg_smul, mul_neg, neg_smul, sub_neg_eq_add, neg_sub,
    sub_eq_add_neg, add_comm]

theorem exp_neg_I_smul_pauliX (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliX) =
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (Real.sin t : ℂ)) • pauliX :=
  exp_neg_I_smul_pauli_unit (v := ![1, 0, 0]) (by simp [dotProduct, Fin.sum_univ_three]) t
theorem exp_neg_I_smul_pauliY (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliY) =
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (Real.sin t : ℂ)) • pauliY :=
  exp_neg_I_smul_pauli_unit (v := ![0, 1, 0]) (by simp [dotProduct, Fin.sum_univ_three]) t
theorem exp_neg_I_smul_pauliZ (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • pauliZ) =
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (Real.sin t : ℂ)) • pauliZ :=
  exp_neg_I_smul_pauli_unit (v := ![0, 0, 1]) (by simp [dotProduct, Fin.sum_univ_three]) t

end PauliMatrices

/-! ### 3. Frobenius Unitary Error, Periodicity, and Axis Exactness -/

section FrobeniusAndPeriodicity

/-- Frobenius-norm unitary error `‖U - V‖_F`. -/
def frobeniusUnitaryError (U V : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  ‖U - V‖

theorem frobeniusUnitaryError_def (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusUnitaryError U V =
      let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
      ‖U - V‖ := by rw [frobeniusUnitaryError]

theorem frobeniusUnitaryError_eq_sqrt (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusUnitaryError U V = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖U i j - V i j‖ ^ 2) := by
  let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [frobeniusUnitaryError_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.sub_apply, Real.rpow_two]

theorem frobeniusUnitaryError_nonneg (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ frobeniusUnitaryError U V := by
  let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [frobeniusUnitaryError_def]; exact norm_nonneg _
@[simp] theorem frobeniusUnitaryError_self (U : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusUnitaryError U U = 0 := by
  let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [frobeniusUnitaryError_def, sub_self, norm_zero]
theorem frobeniusUnitaryError_symm (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusUnitaryError U V = frobeniusUnitaryError V U := by
  let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [frobeniusUnitaryError_def, frobeniusUnitaryError_def, norm_sub_rev]
theorem frobeniusUnitaryError_eq_zero_iff (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    frobeniusUnitaryError U V = 0 ↔ U = V := by
  let _inst := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [frobeniusUnitaryError_def, norm_eq_zero, sub_eq_zero]

private lemma frobenius_of_banach {N : ℕ}
    {F : ∀ {𝔸 : Type} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Module ℂ 𝔸],
      𝔸 → 𝔸 → ℝ → 𝔸}
    (h : ∀ {𝔸 : Type} [NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra ℂ 𝔸] (A B : 𝔸),
      (fun t : ℝ ↦ assocExactEvol A B t - F A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun t : ℝ ↦ frobeniusUnitaryError (F A B t) (assocExactEvol A B t)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ N := by
  let _inst := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℂ)
  let _instA := Matrix.frobeniusNormedAlgebra (m := Fin 2) (R := ℂ) (α := ℂ)
  exact ((h A B).neg_left.norm_left).congr
    (fun t ↦ by rw [frobeniusUnitaryError_def, neg_sub]; rfl) (fun _ ↦ rfl)

theorem frobeniusUnitaryError_assocJ1_isBigO (d₁ d₂ : ℝ) :
    (fun t : ℝ ↦ frobeniusUnitaryError (assocJ1 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 2 := frobenius_of_banach assocExactEvol_sub_assocJ1_isBigO _ _
theorem frobeniusUnitaryError_assocS2Ham_isBigO (d₁ d₂ : ℝ) :
    (fun t : ℝ ↦ frobeniusUnitaryError (assocS2Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 3 := frobenius_of_banach assocExactEvol_sub_assocS2Ham_isBigO _ _
theorem frobeniusUnitaryError_assocQ3Ham_isBigO (d₁ d₂ : ℝ) :
    (fun t : ℝ ↦ frobeniusUnitaryError (assocQ3Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 4 := frobenius_of_banach assocExactEvol_sub_assocQ3Ham_isBigO _ _
theorem frobeniusUnitaryError_assocS3_isBigO_pow_four (d₁ d₂ : ℝ) :
    (fun t : ℝ ↦ frobeniusUnitaryError (assocS3 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 4 := frobenius_of_banach assocExactEvol_sub_assocS3_isBigO_pow_four _ _
theorem frobeniusUnitaryError_assocS3_isBigO_pow_five (d₁ d₂ : ℝ) :
    (fun t : ℝ ↦ frobeniusUnitaryError (assocS3 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 5 := frobenius_of_banach assocExactEvol_sub_assocS3_isBigO_pow_five _ _

private lemma exp_pauli_add_2pi {d d' t : ℝ} {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (h : t * d' = t * d + 2 * Real.pi) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((d' : ℂ) • TauCeti.pauli v)) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((d : ℂ) • TauCeti.pauli v)) := by
  have hrew (r : ℝ) : (-Complex.I * (t : ℂ)) • ((r : ℂ) • TauCeti.pauli v) =
      (-Complex.I * ((t * r : ℝ) : ℂ)) • TauCeti.pauli v := by
    rw [smul_smul]; push_cast; congr 1; ring
  rw [hrew d', hrew d, h, exp_neg_I_smul_pauli_add_two_pi hv]

private lemma exp_pauli_add_4pi {d d' t : ℝ} {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (h : t * d' = t * d + 4 * Real.pi) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((d' : ℂ) • TauCeti.pauli v)) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((d : ℂ) • TauCeti.pauli v)) := by
  by_cases ht : t = 0
  · subst ht; simp
  · exact (exp_pauli_add_2pi (d := d + 2 * Real.pi / t) (d' := d') (t := t) hv
      (by field_simp [ht]; linarith)).trans (exp_pauli_add_2pi hv (by field_simp))

private lemma exp_pauli_half_add_4pi {d d' t : ℝ} {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (h : t * d' = t * d + 4 * Real.pi) :
    NormedSpace.exp ((-Complex.I * (t : ℂ) / 2) • ((d' : ℂ) • TauCeti.pauli v)) =
      NormedSpace.exp ((-Complex.I * (t : ℂ) / 2) • ((d : ℂ) • TauCeti.pauli v)) := by
  have hrew (r : ℝ) : (-Complex.I * (t : ℂ) / 2) • ((r : ℂ) • TauCeti.pauli v) =
      (-Complex.I * ((t * r / 2 : ℝ) : ℂ)) • TauCeti.pauli v := by
    rw [smul_smul]; push_cast; congr 1; ring
  rw [hrew d', hrew d, show t * d' / 2 = t * d / 2 + 2 * Real.pi by linarith,
    exp_neg_I_smul_pauli_add_two_pi hv]

private lemma pauliX_dot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]
private lemma pauliY_dot : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem assocJ1_pauliXY_periodic_two_pi_first {d₁ d₁' d₂ t : ℝ}
    (h : t * d₁' = t * d₁ + 2 * Real.pi) : assocJ1 ((d₁' : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t =
      assocJ1 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  rw [assocJ1_def, assocJ1_def, pauliX_def, exp_pauli_add_2pi pauliX_dot h]
theorem assocJ1_pauliXY_periodic_two_pi_second {d₁ d₂ d₂' t : ℝ}
    (h : t * d₂' = t * d₂ + 2 * Real.pi) : assocJ1 ((d₁ : ℂ) • pauliX) ((d₂' : ℂ) • pauliY) t =
      assocJ1 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  rw [assocJ1_def, assocJ1_def, pauliY_def, exp_pauli_add_2pi pauliY_dot h]
theorem assocJ1_pauliXY_periodic_four_pi_first {d₁ d₁' d₂ t : ℝ}
    (h : t * d₁' = t * d₁ + 4 * Real.pi) : assocJ1 ((d₁' : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t =
      assocJ1 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  rw [assocJ1_def, assocJ1_def, pauliX_def, exp_pauli_add_4pi pauliX_dot h]
theorem assocJ1_pauliXY_periodic_four_pi_second {d₁ d₂ d₂' t : ℝ}
    (h : t * d₂' = t * d₂ + 4 * Real.pi) : assocJ1 ((d₁ : ℂ) • pauliX) ((d₂' : ℂ) • pauliY) t =
      assocJ1 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  rw [assocJ1_def, assocJ1_def, pauliY_def, exp_pauli_add_4pi pauliY_dot h]
theorem assocS2Ham_pauliXY_periodic_four_pi_first {d₁ d₁' d₂ t : ℝ}
    (h : t * d₁' = t * d₁ + 4 * Real.pi) : assocS2Ham ((d₁' : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t =
      assocS2Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  rw [assocS2Ham_def, assocS2Ham_def, pauliX_def, exp_pauli_half_add_4pi pauliX_dot h]
theorem assocS2Ham_pauliXY_periodic_four_pi_second {d₁ d₂ d₂' t : ℝ}
    (h : t * d₂' = t * d₂ + 4 * Real.pi) : assocS2Ham ((d₁ : ℂ) • pauliX) ((d₂' : ℂ) • pauliY) t =
      assocS2Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  rw [assocS2Ham_def, assocS2Ham_def, pauliY_def, exp_pauli_add_4pi pauliY_dot h]
theorem assocS2Ham_pauliYX_periodic_four_pi_first {d₁ d₁' d₂ t : ℝ}
    (h : t * d₁' = t * d₁ + 4 * Real.pi) : assocS2Ham ((d₂ : ℂ) • pauliY) ((d₁' : ℂ) • pauliX) t =
      assocS2Ham ((d₂ : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t := by
  rw [assocS2Ham_def, assocS2Ham_def, pauliX_def, exp_pauli_add_4pi pauliX_dot h]
theorem assocS2Ham_pauliYX_periodic_four_pi_second {d₁ d₂ d₂' t : ℝ}
    (h : t * d₂' = t * d₂ + 4 * Real.pi) : assocS2Ham ((d₂' : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t =
      assocS2Ham ((d₂ : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t := by
  rw [assocS2Ham_def, assocS2Ham_def, pauliY_def, exp_pauli_half_add_4pi pauliY_dot h]

theorem assocQ3Ham_pauliXY_periodic_four_pi_first {d₁ d₁' d₂ t : ℝ}
    (h : t * d₁' = t * d₁ + 4 * Real.pi) :
    assocQ3Ham ((d₁' : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t =
      assocQ3Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  have h2 : assocJ1 ((d₂ : ℂ) • pauliY) ((d₁' : ℂ) • pauliX) t =
      assocJ1 ((d₂ : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t := by
    rw [assocJ1_def, assocJ1_def, pauliX_def, exp_pauli_add_4pi pauliX_dot h]
  rw [assocQ3Ham_def, assocQ3Ham_def, assocS2Ham_pauliXY_periodic_four_pi_first h,
    assocS2Ham_pauliYX_periodic_four_pi_first h, assocJ1_pauliXY_periodic_four_pi_first h, h2]

theorem assocQ3Ham_pauliXY_periodic_four_pi_second {d₁ d₂ d₂' t : ℝ}
    (h : t * d₂' = t * d₂ + 4 * Real.pi) :
    assocQ3Ham ((d₁ : ℂ) • pauliX) ((d₂' : ℂ) • pauliY) t =
      assocQ3Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
  have h2 : assocJ1 ((d₂' : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t =
      assocJ1 ((d₂ : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t := by
    rw [assocJ1_def, assocJ1_def, pauliY_def, exp_pauli_add_4pi pauliY_dot h]
  rw [assocQ3Ham_def, assocQ3Ham_def, assocS2Ham_pauliXY_periodic_four_pi_second h,
    assocS2Ham_pauliYX_periodic_four_pi_second h, assocJ1_pauliXY_periodic_four_pi_second h, h2]

private lemma negI_smul_real_eq_zero {d t : ℝ} {M : Matrix (Fin 2) (Fin 2) ℂ} (h : t * d = 0) :
    (-Complex.I * (t : ℂ)) • ((d : ℂ) • M) = 0 := by
  rw [smul_smul, show -Complex.I * (t : ℂ) * d = -Complex.I * ↑(t * d) by push_cast; ring,
    h, Complex.ofReal_zero, mul_zero, zero_smul]

private lemma assocJ1_exact_of_axis {A B : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h : (-Complex.I * (t : ℂ)) • A = 0 ∨ (-Complex.I * (t : ℂ)) • B = 0) :
    assocJ1 A B t = assocExactEvol A B t := by
  rw [assocJ1_def, assocExactEvol_def, smul_add]
  rcases h with hA | hB
  · rw [hA, zero_add, NormedSpace.exp_zero, one_mul]
  · rw [hB, add_zero, NormedSpace.exp_zero, mul_one]

private lemma assocS2Ham_exact_of_axis {A B : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h : (-Complex.I * (t : ℂ)) • A = 0 ∨ (-Complex.I * (t : ℂ)) • B = 0) :
    assocS2Ham A B t = assocExactEvol A B t := by
  rw [assocS2Ham_def, assocExactEvol_def, smul_add]; rcases h with hA | hB
  · rw [hA, div_eq_mul_inv, mul_comm _ (2⁻¹ : ℂ), ← smul_smul, hA, smul_zero, zero_add,
      NormedSpace.exp_zero, one_mul, mul_one]
  · rw [hB, add_zero, NormedSpace.exp_zero, mul_one,
      ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul]
    congr 2; ring

private lemma axis_pair_zero {d₁ d₂ t : ℝ} (h : t * d₁ = 0 ∨ t * d₂ = 0) :
    (-Complex.I * (t : ℂ)) • ((d₁ : ℂ) • pauliX) = 0 ∨
      (-Complex.I * (t : ℂ)) • ((d₂ : ℂ) • pauliY) = 0 :=
  h.imp negI_smul_real_eq_zero negI_smul_real_eq_zero

/-- Axis exactness for `assocJ1`: `t * d₁ = 0 ∨ t * d₂ = 0` gives zero Frobenius error. -/
theorem frobeniusUnitaryError_assocJ1_eq_zero_of_axis {d₁ d₂ t : ℝ}
    (h : t * d₁ = 0 ∨ t * d₂ = 0) :
    frobeniusUnitaryError (assocJ1 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t) = 0 := by
  rw [frobeniusUnitaryError_eq_zero_iff]; exact assocJ1_exact_of_axis (axis_pair_zero h)

/-- Axis exactness for `assocS2Ham`: `t * d₁ = 0 ∨ t * d₂ = 0` gives zero Frobenius error. -/
theorem frobeniusUnitaryError_assocS2Ham_eq_zero_of_axis {d₁ d₂ t : ℝ}
    (h : t * d₁ = 0 ∨ t * d₂ = 0) :
    frobeniusUnitaryError (assocS2Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t) = 0 := by
  rw [frobeniusUnitaryError_eq_zero_iff]; exact assocS2Ham_exact_of_axis (axis_pair_zero h)

/-- Axis exactness for `assocQ3Ham`: `t * d₁ = 0 ∨ t * d₂ = 0` gives zero Frobenius error. -/
theorem frobeniusUnitaryError_assocQ3Ham_eq_zero_of_axis {d₁ d₂ t : ℝ}
    (h : t * d₁ = 0 ∨ t * d₂ = 0) :
    frobeniusUnitaryError (assocQ3Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t) = 0 := by
  have hp := axis_pair_zero h
  have hex : assocExactEvol ((d₂ : ℂ) • pauliY) ((d₁ : ℂ) • pauliX) t =
      assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t := by
    rw [assocExactEvol_def, assocExactEvol_def, add_comm]
  rw [frobeniusUnitaryError_eq_zero_iff, assocQ3Ham_def, assocS2Ham_exact_of_axis hp,
    assocS2Ham_exact_of_axis hp.symm, assocJ1_exact_of_axis hp, assocJ1_exact_of_axis hp.symm, hex]
  module

/-- Axis exactness for `assocS3`: `t * d₁ = 0 ∨ t * d₂ = 0` gives zero Frobenius error. -/
theorem frobeniusUnitaryError_assocS3_eq_zero_of_axis {d₁ d₂ t : ℝ}
    (h : t * d₁ = 0 ∨ t * d₂ = 0) :
    frobeniusUnitaryError (assocS3 ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t)
      (assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) t) = 0 := by
  rw [frobeniusUnitaryError_eq_zero_iff, assocS3_def]; dsimp only; set p := suzukiOrder3Param
  have hsub (s : ℝ) : assocS2Ham ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) (s * t) =
      assocExactEvol ((d₁ : ℂ) • pauliX) ((d₂ : ℂ) • pauliY) (s * t) :=
    assocS2Ham_exact_of_axis (axis_pair_zero (h.imp (fun h1 ↦ by rw [mul_assoc, h1, mul_zero])
      (fun h2 ↦ by rw [mul_assoc, h2, mul_zero])))
  rw [hsub p, hsub (1 - 2 * p), assocExactEvol_def, assocExactEvol_def, assocExactEvol_def,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul,
    show -Complex.I * ((p * t : ℝ) : ℂ) +
      -Complex.I * (((1 - 2 * p) * t : ℝ) : ℂ) + -Complex.I * ((p * t : ℝ) : ℂ) =
      -Complex.I * (t : ℂ) by push_cast; ring]

end FrobeniusAndPeriodicity

/-! ### 4. State Fidelity and Single-Qubit Evolution -/

section StateFidelity

/-- Closed-form matrix exponential Eq (5.7) for `H = α Z + β X` when `α ^ 2 + β ^ 2 ≠ 0`:
`exp(-i t (α Z + β X)) = cos(t √(α^2 + β^2)) I - (i sin(t √(α^2 + β^2)) / √(α^2 + β^2)) H`. -/
theorem exp_neg_I_smul_pauliZX_of_ne_zero {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((α : ℂ) • pauliZ + (β : ℂ) • pauliX)) =
      Real.cos (t * √(α ^ 2 + β ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (t * √(α ^ 2 + β ^ 2)) / √(α ^ 2 + β ^ 2) : ℝ) : ℂ)) •
          ((α : ℂ) • pauliZ + (β : ℂ) • pauliX) := by
  have hdot : (![β, 0, α] : Fin 3 → ℝ) ⬝ᵥ ![β, 0, α] = α ^ 2 + β ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [pauliZX_eq_pauli α β, exp_neg_I_smul_pauli_of_dotProduct_ne_zero (hdot ▸ h) t, hdot]

/-- General closed-form matrix exponential for `H = α Z + β X` without nonzero assumption. -/
theorem exp_neg_I_smul_pauliZX (α β t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((α : ℂ) • pauliZ + (β : ℂ) • pauliX)) =
      Real.cos (t * √(α ^ 2 + β ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((if α ^ 2 + β ^ 2 = 0 then t
          else Real.sin (t * √(α ^ 2 + β ^ 2)) / √(α ^ 2 + β ^ 2) : ℝ) : ℂ)) •
          ((α : ℂ) • pauliZ + (β : ℂ) • pauliX) := by
  have hdot : (![β, 0, α] : Fin 3 → ℝ) ⬝ᵥ ![β, 0, α] = α ^ 2 + β ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [pauliZX_eq_pauli α β, exp_neg_I_smul_pauli ![β, 0, α] t, hdot]

/-- Computational basis state `|0⟩` in `EuclideanSpace ℂ (Fin 2)`. -/
def ketZero : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Computational basis state `|1⟩` in `EuclideanSpace ℂ (Fin 2)`. -/
def ketOne : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]

theorem ketZero_def : ketZero = WithLp.toLp 2 ![1, 0] := by rw [ketZero]
theorem ketOne_def : ketOne = WithLp.toLp 2 ![0, 1] := by rw [ketOne]
@[simp] theorem ketZero_apply (i : Fin 2) : ketZero i = ![1, 0] i := by rw [ketZero]
@[simp] theorem ketOne_apply (i : Fin 2) : ketOne i = ![0, 1] i := by rw [ketOne]
@[simp] theorem norm_ketZero : ‖ketZero‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
@[simp] theorem norm_ketOne : ‖ketOne‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

theorem toEuclideanLin_pauliX_ketZero : Matrix.toEuclideanLin pauliX ketZero = ketOne := by
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, pauliX_entries, dotProduct]
theorem toEuclideanLin_pauliY_ketZero :
    Matrix.toEuclideanLin pauliY ketZero = Complex.I • ketOne := by
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, pauliY_entries, dotProduct]
theorem toEuclideanLin_pauliZ_ketZero : Matrix.toEuclideanLin pauliZ ketZero = ketZero := by
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, pauliZ_entries, dotProduct]

/-- State-evolution error `ε = ‖U ψ - V ψ‖`. -/
def stateError (U V : Matrix (Fin 2) (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖Matrix.toEuclideanLin U ψ - Matrix.toEuclideanLin V ψ‖

theorem stateError_def (U V : Matrix (Fin 2) (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    stateError U V ψ = ‖Matrix.toEuclideanLin U ψ - Matrix.toEuclideanLin V ψ‖ := by
  rw [stateError]
theorem stateError_nonneg (U V : Matrix (Fin 2) (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ stateError U V ψ := norm_nonneg _
@[simp] theorem stateError_self (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    stateError U U ψ = 0 := by simp [stateError_def]
theorem stateError_symm (U V : Matrix (Fin 2) (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    stateError U V ψ = stateError V U ψ := by rw [stateError_def, stateError_def, norm_sub_rev]

/-- State error is bounded by Frobenius unitary error times state norm:
`stateError U V ψ ≤ frobeniusUnitaryError U V * ‖ψ‖`. -/
theorem stateError_le_frobeniusUnitaryError_mul (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2)) :
    stateError U V ψ ≤ frobeniusUnitaryError U V * ‖ψ‖ := by
  have hsub : Matrix.toEuclideanLin U ψ - Matrix.toEuclideanLin V ψ =
      Matrix.toEuclideanLin (U - V) ψ := by rw [map_sub, LinearMap.sub_apply]
  rw [stateError_def, frobeniusUnitaryError_eq_sqrt, hsub]; set M := U - V
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanLin M ψ)),
    ← Real.sqrt_sq (norm_nonneg ψ), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin 2, ‖Matrix.toEuclideanLin M ψ i‖ ^ 2 ≤
      (∑ j : Fin 2, ‖M i j‖ ^ 2) * ∑ j : Fin 2, ‖ψ j‖ ^ 2 := fun i ↦ by
    have h1 : ‖Matrix.toEuclideanLin M ψ i‖ ≤ ∑ j : Fin 2, ‖M i j‖ * ‖ψ j‖ := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul (M i j) (ψ j))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖ψ j‖))
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm

private lemma stateError_of_banach {N : ℕ}
    {F : ∀ {𝔸 : Type} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Module ℂ 𝔸],
      𝔸 → 𝔸 → ℝ → 𝔸}
    (h : ∀ {𝔸 : Type} [NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra ℂ 𝔸] (A B : 𝔸),
      (fun t : ℝ ↦ assocExactEvol A B t - F A B t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    (fun t : ℝ ↦ stateError (F A B t) (assocExactEvol A B t) ψ) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ N := by
  refine (Asymptotics.isBigO_iff.mpr ⟨‖ψ‖, Eventually.of_forall fun t ↦ ?_⟩).trans
    (frobenius_of_banach h A B)
  rw [Real.norm_of_nonneg (stateError_nonneg _ _ _),
    Real.norm_of_nonneg (frobeniusUnitaryError_nonneg _ _), mul_comm]
  exact stateError_le_frobeniusUnitaryError_mul (F A B t) (assocExactEvol A B t) ψ

theorem stateError_assocJ1_pauliZX_isBigO (α β : ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    (fun t : ℝ ↦ stateError (assocJ1 ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t)
      (assocExactEvol ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t) ψ) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 2 := stateError_of_banach assocExactEvol_sub_assocJ1_isBigO _ _ ψ
theorem stateError_assocS2Ham_pauliZX_isBigO (α β : ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    (fun t : ℝ ↦ stateError (assocS2Ham ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t)
      (assocExactEvol ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t) ψ) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 3 := stateError_of_banach assocExactEvol_sub_assocS2Ham_isBigO _ _ ψ
theorem stateError_assocQ3Ham_pauliZX_isBigO (α β : ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    (fun t : ℝ ↦ stateError (assocQ3Ham ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t)
      (assocExactEvol ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t) ψ) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 4 := stateError_of_banach assocExactEvol_sub_assocQ3Ham_isBigO _ _ ψ
theorem stateError_assocS3_pauliZX_isBigO_pow_four (α β : ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    (fun t : ℝ ↦ stateError (assocS3 ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t)
      (assocExactEvol ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t) ψ) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 4 :=
  stateError_of_banach assocExactEvol_sub_assocS3_isBigO_pow_four _ _ ψ
theorem stateError_assocS3_pauliZX_isBigO_pow_five (α β : ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    (fun t : ℝ ↦ stateError (assocS3 ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t)
      (assocExactEvol ((α : ℂ) • pauliZ) ((β : ℂ) • pauliX) t) ψ) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 5 :=
  stateError_of_banach assocExactEvol_sub_assocS3_isBigO_pow_five _ _ ψ
theorem stateError_assocJ1_pauliZ_add_pauliX_ketZero_isBigO :
    (fun t : ℝ ↦ stateError (assocJ1 pauliZ pauliX t)
      (assocExactEvol pauliZ pauliX t) ketZero) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  simpa only [Complex.ofReal_one, one_smul] using stateError_assocJ1_pauliZX_isBigO 1 1 ketZero
theorem stateError_assocS2Ham_pauliZ_add_pauliX_ketZero_isBigO :
    (fun t : ℝ ↦ stateError (assocS2Ham pauliZ pauliX t)
      (assocExactEvol pauliZ pauliX t) ketZero) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
  simpa only [Complex.ofReal_one, one_smul] using stateError_assocS2Ham_pauliZX_isBigO 1 1 ketZero
theorem stateError_assocQ3Ham_pauliZ_add_pauliX_ketZero_isBigO :
    (fun t : ℝ ↦ stateError (assocQ3Ham pauliZ pauliX t)
      (assocExactEvol pauliZ pauliX t) ketZero) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
  simpa only [Complex.ofReal_one, one_smul] using stateError_assocQ3Ham_pauliZX_isBigO 1 1 ketZero
theorem stateError_assocS3_pauliZ_add_pauliX_ketZero_isBigO_pow_five :
    (fun t : ℝ ↦ stateError (assocS3 pauliZ pauliX t)
      (assocExactEvol pauliZ pauliX t) ketZero) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 5 := by
  simpa only [Complex.ofReal_one, one_smul] using
    stateError_assocS3_pauliZX_isBigO_pow_five 1 1 ketZero

/-! #### Exact Single-Qubit Leading Terms and Strict Separation Witness at `α = β = 1` -/

private lemma real_smul_isBigO_const {u : ℝ → ℝ} {N : ℕ} {v : EuclideanSpace ℂ (Fin 2)}
    (hu : u =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N) :
    (fun t : ℝ ↦ (u t : ℂ) • v) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N := by
  obtain ⟨C, _, hC⟩ := hu.exists_pos
  refine Asymptotics.isBigO_iff.mpr ⟨C * ‖v‖, ?_⟩
  filter_upwards [hC.bound] with t ht
  rw [norm_smul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (by ring)

private lemma real_cos_sin_taylor5 :
    ((fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)) =O[𝓝 (0 : ℝ)] fun x ↦ x ^ 5) ∧
      ((fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6)) =O[𝓝 (0 : ℝ)] fun x ↦ x ^ 5) := by
  let p : ℂ → ℂ := fun z ↦ 1 + Complex.I * z - z ^ 2 / 2 - Complex.I * z ^ 3 / 6 + z ^ 4 / 24
  let E : ℝ → ℂ := fun x ↦ Complex.exp ((x : ℂ) * Complex.I) - p (x : ℂ)
  have he : HasEntireCoeffSeries ℂ (fun z : ℂ ↦ Complex.exp (z * Complex.I))
      (expSmulSeries (Complex.I : ℂ)) := by
    simpa only [smul_eq_mul, Complex.exp_eq_exp_ℂ] using
      hasEntireCoeffSeries_normedExp (Complex.I : ℂ)
  have hsum5 (z : ℂ) : (∑ k ∈ Finset.range 5, z ^ k • expSmulSeries (Complex.I : ℂ) k) = p z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      expSmulSeries, smul_eq_mul, p]; norm_num [Complex.I_sq]; ring
  have hexp5 : E =O[𝓝 (0 : ℝ)] fun x ↦ x ^ 5 :=
    ((by simpa only [hsum5] using he.isBigO_sub_sum 5 :
      (fun z : ℂ ↦ Complex.exp (z * Complex.I) - p z) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ 5).comp_tendsto
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero)).trans
        (real_ofReal_pow_isBigO 5)
  have hsplit (x : ℝ) : E x = ((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) : ℝ) : ℂ) +
      ((Real.sin x - (x - x ^ 3 / 6) : ℝ) : ℂ) * Complex.I := by
    dsimp only [E, p]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  refine ⟨(Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun x ↦ ?_⟩).trans hexp5,
      (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun x ↦ ?_⟩).trans hexp5⟩
  · have hre : (E x).re = Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) := by
      rw [hsplit, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    simpa [hre] using Complex.abs_re_le_norm (E x)
  · have him : (E x).im = Real.sin x - (x - x ^ 3 / 6) := by
      rw [hsplit, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    simpa [him] using Complex.abs_im_le_norm (E x)

private lemma pauliZX_trig_taylor5 :
    ((fun t : ℝ ↦ Real.cos t ^ 2 - Real.cos (t * √2) - t ^ 4 / 6) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 5) ∧
    ((fun t : ℝ ↦ Real.sin t ^ 2 - t ^ 2) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 4) ∧
    ((fun t : ℝ ↦ Real.sin t * Real.cos t - Real.sin (t * √2) / √2 + t ^ 3 / 3) =O[𝓝 (0 : ℝ)]
      fun t ↦ t ^ 5) ∧
    ((fun t : ℝ ↦ Real.sin t - Real.sin (t * √2) / √2 - t ^ 3 / 6) =O[𝓝 (0 : ℝ)]
      fun t ↦ t ^ 5) := by
  obtain ⟨hfcos, hfsin⟩ := real_cos_sin_taylor5
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq4 : (√2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
  have hne2 : √2 ≠ 0 := by positivity
  have hs (t : ℝ) : (√2)⁻¹ * (t * √2 - (t * √2) ^ 3 / 6) = t - t ^ 3 / 3 := by
    rw [mul_pow, show (√2) ^ 3 = 2 * √2 by rw [pow_succ, hsq2]]; field_simp [hne2]; ring
  have ht2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
  have htrt2 : Tendsto (fun t : ℝ ↦ t * √2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
  have hrt2_pow : (fun t : ℝ ↦ (t * √2) ^ 5) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 5 :=
    (isBigO_pow_scale (√2) 5).congr (fun t ↦ by rw [mul_comm]) (fun _ ↦ rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((((hfcos.comp_tendsto ht2).trans (isBigO_pow_scale 2 5)).const_mul_left (2⁻¹ : ℝ)).sub
        ((hfcos.comp_tendsto htrt2).trans hrt2_pow)).congr (fun t ↦ ?_) (fun _ ↦ rfl)
    have hcos2 : Real.cos t ^ 2 = (1 + Real.cos (2 * t)) / 2 := by linarith [Real.cos_two_mul t]
    dsimp only [Function.comp_def]; simp only [hcos2, mul_pow, hsq2, hq4]; ring
  · have h1 := ((isBigO_pow_le (m := 4) (by norm_num) hfcos).comp_tendsto ht2).trans
      (isBigO_pow_scale 2 4)
    have h4 : (fun t : ℝ ↦ (2 * t) ^ 4 / 24) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 4 :=
      (isBigO_const_mul_pow (2 ^ 4 / 24) 4).congr (fun t ↦ by rw [mul_pow]; ring) (fun _ ↦ rfl)
    exact ((h1.add h4).const_mul_left (-2⁻¹ : ℝ)).congr (fun t ↦ by
      dsimp only [Function.comp_def]
      rw [show Real.sin t ^ 2 = (1 - Real.cos (2 * t)) / 2 by
        linarith [Real.cos_two_mul t, Real.sin_sq_add_cos_sq t]]; ring) (fun _ ↦ rfl)
  · refine ((((hfsin.comp_tendsto ht2).trans (isBigO_pow_scale 2 5)).const_mul_left (2⁻¹ : ℝ)).sub
        (((hfsin.comp_tendsto htrt2).trans hrt2_pow).const_mul_left (√2)⁻¹)).congr
        (fun t ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Function.comp_def]
    rw [Real.sin_two_mul t, mul_sub (√2)⁻¹, hs t, div_eq_inv_mul]; ring
  · refine (hfsin.sub (((hfsin.comp_tendsto htrt2).trans hrt2_pow).const_mul_left (√2)⁻¹)).congr
        (fun t ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Function.comp_def]; rw [mul_sub, hs t, div_eq_inv_mul]; ring

private lemma assocS2Ham_anticomm_involutive {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U * U = 1) (hV : V * V = 1) (hUV : U * V + V * U = 0) (t : ℝ) :
    assocS2Ham U V t = (Real.cos t ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)) • U -
      (Complex.I * (Real.sin t : ℂ)) • V := by
  have hVU : U * V = -V * U := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hUV
  have hconj : NormedSpace.exp ((-Complex.I * ((t / 2 : ℝ) : ℂ)) • U) * V *
      NormedSpace.exp ((-Complex.I * ((t / 2 : ℝ) : ℂ)) • U) = V := by
    rw [exp_neg_I_smul_involutive_matrix hU (t / 2), ← Complex.coe_smul]
    set c : ℂ := (Real.cos (t / 2) : ℂ); set s : ℂ := Complex.I * (Real.sin (t / 2) : ℂ)
    have hcs : c ^ 2 - s ^ 2 = 1 := by
      dsimp only [c, s]; rw [mul_pow, Complex.I_sq, neg_one_mul, sub_neg_eq_add,
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    have hleft : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • U) * V =
        V * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • U) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hVU, neg_mul,
        smul_neg, sub_neg_eq_add]
    rw [hleft, mul_assoc]; simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hU]
    rw [← mul_sub, show (c * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s * c) • U -
        ((c * s) • U + (s * s) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          (c ^ 2 - s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by rw [pow_two, pow_two]; module,
      hcs, one_smul, mul_one]
  rw [assocS2Ham_def, show (-Complex.I * (t : ℂ) / 2) = -Complex.I * ((t / 2 : ℝ) : ℂ) by
    push_cast; ring, exp_neg_I_smul_involutive_matrix hV t]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [hconj, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, show -Complex.I * ((t / 2 : ℝ) : ℂ) + -Complex.I * ((t / 2 : ℝ) : ℂ) =
      -Complex.I * (t : ℂ) by push_cast; ring, exp_neg_I_smul_involutive_matrix hU t]
  simp only [smul_sub, smul_smul, ← Complex.coe_smul]; push_cast; rw [pow_two]; module

private lemma toEuclideanLin_one_ketZero :
    Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ) ketZero = ketZero := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma exactEvol_pauliZX_ketZero_eq (t : ℝ) :
    Matrix.toEuclideanLin (assocExactEvol pauliZ pauliX t) ketZero =
      ((Real.cos (t * √2) : ℂ) - Complex.I * ((Real.sin (t * √2) / √2 : ℝ) : ℂ)) • ketZero -
        (Complex.I * ((Real.sin (t * √2) / √2 : ℝ) : ℂ)) • ketOne := by
  have hex := exp_neg_I_smul_pauliZX_of_ne_zero (α := 1) (β := 1) (by norm_num) t
  simp only [Complex.ofReal_one, one_smul, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num] at hex
  rw [assocExactEvol_def, hex, ← Complex.coe_smul, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_ketZero, map_add,
    LinearMap.add_apply, toEuclideanLin_pauliZ_ketZero, toEuclideanLin_pauliX_ketZero, smul_add,
    sub_smul]; abel

private lemma assocJ1_pauliZX_ketZero_eq (t : ℝ) :
    Matrix.toEuclideanLin (assocJ1 pauliZ pauliX t) ketZero =
      ((Real.cos t ^ 2 : ℝ) - Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)) • ketZero +
        ((Real.sin t ^ 2 : ℝ) - Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)) • ketOne := by
  have hZX : Matrix.toEuclideanLin (pauliZ * pauliX) ketZero = -ketOne := by
    rw [pauliZ_mul_pauliX, map_smul, LinearMap.smul_apply, toEuclideanLin_pauliY_ketZero,
      smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [assocJ1_def, exp_neg_I_smul_pauliZ, exp_neg_I_smul_pauliX]
  simp only [← Complex.coe_smul, sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_ketZero,
    toEuclideanLin_pauliZ_ketZero, toEuclideanLin_pauliX_ketZero, hZX]
  rw [show ((Real.cos t ^ 2 : ℝ) : ℂ) = (Real.cos t : ℂ) * Real.cos t by
      rw [Complex.ofReal_pow, sq],
    show ((Real.sin t ^ 2 : ℝ) : ℂ) = -(Complex.I * Real.sin t * (Complex.I * Real.sin t)) by
      rw [Complex.ofReal_pow]; linear_combination (Real.sin t : ℂ) ^ 2 * Complex.I_sq,
    show ((Real.sin t * Real.cos t : ℝ) : ℂ) = Real.sin t * Real.cos t by
      rw [Complex.ofReal_mul]]
  module

private lemma pauliZX_cos_diff_isBigO4 :
    (fun t : ℝ ↦ Real.cos t ^ 2 - Real.cos (t * √2)) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 4 := by
  have h4 : (fun t : ℝ ↦ t ^ 4 / 6) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 4 :=
    (isBigO_const_mul_pow 6⁻¹ 4).congr (fun t ↦ by ring) (fun _ ↦ rfl)
  exact ((isBigO_pow_le (m := 4) (by norm_num) pauliZX_trig_taylor5.1).add h4).congr
    (fun t ↦ by ring) (fun _ ↦ rfl)

private lemma assocJ1_pauliZX_leading_error_ketZero :
    (fun t : ℝ ↦
      Matrix.toEuclideanLin (assocJ1 pauliZ pauliX t - assocExactEvol pauliZ pauliX t) ketZero -
        (t ^ 2 : ℝ) • ketOne) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
  obtain ⟨_, hsin2, hsinp, _⟩ := pauliZX_trig_taylor5
  have ht3 : (fun t : ℝ ↦ t ^ 3 / 3) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 3 :=
    (isBigO_const_mul_pow 3⁻¹ 3).congr (fun t ↦ by ring) (fun _ ↦ rfl)
  have hs0 : (fun t : ℝ ↦ Real.sin t * Real.cos t - Real.sin (t * √2) / √2) =O[𝓝 (0 : ℝ)]
      fun t ↦ t ^ 3 :=
    ((isBigO_pow_le (m := 3) (by norm_num) hsinp).sub ht3).congr (fun t ↦ by ring) (fun _ ↦ rfl)
  refine (((real_smul_isBigO_const (isBigO_pow_le (m := 3) (by norm_num) pauliZX_cos_diff_isBigO4)
      (v := ketZero)).add (real_smul_isBigO_const (isBigO_pow_le (m := 3) (by norm_num) hsin2)
      (v := ketOne))).sub ((real_smul_isBigO_const hs0
      (v := ketZero + ketOne)).const_smul_left Complex.I)).congr (fun t ↦ ?_) (fun _ ↦ rfl)
  rw [map_sub, LinearMap.sub_apply, assocJ1_pauliZX_ketZero_eq, exactEvol_pauliZX_ketZero_eq]
  ext i; fin_cases i <;> simp [ketZero_apply, ketOne_apply] <;> ring

private lemma assocS2Ham_pauliZX_leading_error_ketZero :
    (fun t : ℝ ↦
      Matrix.toEuclideanLin (assocS2Ham pauliZ pauliX t - assocExactEvol pauliZ pauliX t) ketZero -
        (t ^ 3 : ℝ) • ((Complex.I / 3 : ℂ) • ketZero - (Complex.I / 6 : ℂ) • ketOne))
      =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
  obtain ⟨_, _, hsinp, hsind⟩ := pauliZX_trig_taylor5
  have hS2 (t : ℝ) : Matrix.toEuclideanLin (assocS2Ham pauliZ pauliX t) ketZero =
      ((Real.cos t ^ 2 : ℝ) - Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)) • ketZero -
        (Complex.I * (Real.sin t : ℂ)) • ketOne := by
    rw [assocS2Ham_anticomm_involutive pauliZ_mul_self pauliX_mul_self pauliZ_add_pauliX_anticomm]
    simp only [← Complex.coe_smul, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_ketZero, toEuclideanLin_pauliZ_ketZero, toEuclideanLin_pauliX_ketZero,
      sub_smul]
  refine (((real_smul_isBigO_const pauliZX_cos_diff_isBigO4 (v := ketZero)).sub
      ((real_smul_isBigO_const (isBigO_pow_le (m := 4) (by norm_num) hsinp)
        (v := ketZero)).const_smul_left Complex.I)).sub
      ((real_smul_isBigO_const (isBigO_pow_le (m := 4) (by norm_num) hsind)
        (v := ketOne)).const_smul_left Complex.I)).congr (fun t ↦ ?_) (fun _ ↦ rfl)
  rw [map_sub, LinearMap.sub_apply, hS2, exactEvol_pauliZX_ketZero_eq]
  ext i; fin_cases i <;> simp [ketZero_apply, ketOne_apply] <;> ring

private lemma assocQ3Ham_pauliZX_leading_error_ketZero :
    (fun t : ℝ ↦
      Matrix.toEuclideanLin
          (assocQ3Ham pauliZ pauliX t - assocExactEvol pauliZ pauliX t) ketZero -
        (t ^ 4 : ℝ) • ((6⁻¹ : ℂ) • ketZero)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 5 := by
  have hJ1_sum (t : ℝ) : assocJ1 pauliZ pauliX t + assocJ1 pauliX pauliZ t =
      (2 * Real.cos t ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (2 * Complex.I * ((Real.sin t * Real.cos t : ℝ) : ℂ)) • (pauliZ + pauliX) := by
    rw [assocJ1_def, assocJ1_def, exp_neg_I_smul_pauliZ, exp_neg_I_smul_pauliX]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ_entries, pauliX_entries, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hQ3_eq (t : ℝ) : assocQ3Ham pauliZ pauliX t =
      ((Real.cos t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (((Real.sin t * Real.cos t + 2 * Real.sin t) / 3 : ℝ) : ℂ)) •
          (pauliZ + pauliX) := by
    rw [assocQ3Ham_def, assocS2Ham_anticomm_involutive pauliZ_mul_self pauliX_mul_self
        pauliZ_add_pauliX_anticomm, assocS2Ham_anticomm_involutive pauliX_mul_self pauliZ_mul_self
        (by rw [add_comm]; exact pauliZ_add_pauliX_anticomm), hJ1_sum]
    simp only [← Complex.coe_smul]; push_cast; simp only [smul_sub, smul_add, smul_smul]; module
  obtain ⟨hcos2, _, hsinp, hsind⟩ := pauliZX_trig_taylor5
  have hsin_diff : (fun t : ℝ ↦ (Real.sin t * Real.cos t + 2 * Real.sin t) / 3 -
      Real.sin (t * √2) / √2) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 5 :=
    ((hsinp.const_mul_left (3⁻¹ : ℝ)).add
      (hsind.const_mul_left (2 / 3 : ℝ))).congr (fun t ↦ by ring) (fun _ ↦ rfl)
  refine ((real_smul_isBigO_const hcos2 (v := ketZero)).sub
      ((real_smul_isBigO_const hsin_diff (v := ketZero + ketOne)).const_smul_left
        Complex.I)).congr (fun t ↦ ?_) (fun _ ↦ rfl)
  rw [map_sub, LinearMap.sub_apply, hQ3_eq, exactEvol_pauliZX_ketZero_eq]
  ext i; fin_cases i <;> simp [toEuclideanLin_pauliZ_ketZero,
    toEuclideanLin_pauliX_ketZero, ketZero_apply, ketOne_apply] <;> ring

private lemma ne_of_re_ketZero_ne {u v : EuclideanSpace ℂ (Fin 2)}
    (h : (u 0).re ≠ (v 0).re) : u ≠ v :=
  fun heq ↦ h (congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ (w 0).re) heq)

/-- Concrete nonzero state-error separation witness at `t = π / 2` for `H = Z + X` on `|0⟩`. -/
theorem stateError_pauliZ_add_pauliX_at_half_pi_pos :
    0 < stateError (assocJ1 pauliZ pauliX (Real.pi / 2))
        (assocExactEvol pauliZ pauliX (Real.pi / 2)) ketZero ∧
      0 < stateError (assocS2Ham pauliZ pauliX (Real.pi / 2))
        (assocExactEvol pauliZ pauliX (Real.pi / 2)) ketZero ∧
      0 < stateError (assocQ3Ham pauliZ pauliX (Real.pi / 2))
        (assocExactEvol pauliZ pauliX (Real.pi / 2)) ketZero := by
  have hcos_neg : Real.cos (Real.pi / 2 * √2) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · have h1 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num); nlinarith [Real.pi_pos]
    · have h2 : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); nlinarith [Real.pi_pos]
  have hJ1_val :
      Matrix.toEuclideanLin (assocJ1 pauliZ pauliX (Real.pi / 2)) ketZero = ketOne := by
    rw [assocJ1_pauliZX_ketZero_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hJ1_swap :
      Matrix.toEuclideanLin (assocJ1 pauliX pauliZ (Real.pi / 2)) ketZero = -ketOne := by
    rw [assocJ1_def, exp_neg_I_smul_pauliX, exp_neg_I_smul_pauliZ, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, zero_sub, zero_sub, Complex.ofReal_one, mul_one,
      neg_mul_neg, smul_mul_smul_comm, pauliX_mul_pauliZ, smul_smul, map_smul,
      LinearMap.smul_apply, toEuclideanLin_pauliY_ketZero, smul_smul,
      show Complex.I * Complex.I * -Complex.I * Complex.I = -1 by ring_nf; simp, neg_one_smul]
  have hS2_val : Matrix.toEuclideanLin (assocS2Ham pauliZ pauliX (Real.pi / 2)) ketZero =
      -Complex.I • ketOne := by
    rw [assocS2Ham_anticomm_involutive pauliZ_mul_self pauliX_mul_self pauliZ_add_pauliX_anticomm,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [toEuclideanLin_pauliX_ketZero]
  have hS2_swap : Matrix.toEuclideanLin (assocS2Ham pauliX pauliZ (Real.pi / 2)) ketZero =
      -Complex.I • ketZero := by
    rw [assocS2Ham_anticomm_involutive pauliX_mul_self pauliZ_mul_self
      (by rw [add_comm]; exact pauliZ_add_pauliX_anticomm),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [toEuclideanLin_pauliZ_ketZero]
  have hQ3_val : Matrix.toEuclideanLin (assocQ3Ham pauliZ pauliX (Real.pi / 2)) ketZero =
      ((-2 / 3 : ℂ) * Complex.I) • ketZero + ((-2 / 3 : ℂ) * Complex.I) • ketOne := by
    rw [assocQ3Ham_def, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hS2_val, hS2_swap,
      hJ1_val, hJ1_swap, add_neg_cancel, smul_zero, sub_zero, add_comm, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hre (a b : ℝ) : ((a : ℂ) - Complex.I * (b : ℂ)).re = a := by simp
  have hEx0 :
      ((Matrix.toEuclideanLin (assocExactEvol pauliZ pauliX (Real.pi / 2)) ketZero) 0).re =
        Real.cos (Real.pi / 2 * √2) := by
    rw [exactEvol_pauliZX_ketZero_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ketZero_apply, ketOne_apply,
      Matrix.cons_val_zero, mul_one, mul_zero, sub_zero, hre]
  refine ⟨?_, ?_, ?_⟩ <;> rw [stateError_def, norm_pos_iff, sub_ne_zero] <;>
    refine ne_of_re_ketZero_ne ?_ <;> rw [hEx0]
  · rw [hJ1_val]; simp [hcos_neg.ne']
  · rw [hS2_val]; simp [hcos_neg.ne']
  · rw [hQ3_val]; simp [hcos_neg.ne']

private lemma eventually_stateError_lower_bound {U V : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {w : EuclideanSpace ℂ (Fin 2)} {k : ℕ} (hw : w ≠ 0)
    (hO : (fun t : ℝ ↦ Matrix.toEuclideanLin (U t - V t) ketZero - (t ^ k : ℝ) • w) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ (k + 1)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (‖w‖ / 2) * |t| ^ k ≤ stateError (U t) (V t) ketZero := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  filter_upwards [(hC.bound.and (Metric.ball_mem_nhds (0 : ℝ)
    (div_pos (half_pos hw_pos) hC_pos))).filter_mono nhdsWithin_le_nhds] with t ⟨ht1, ht2⟩
  rw [Real.norm_eq_abs, abs_pow, pow_succ'] at ht1
  rw [dist_zero_right, Real.norm_eq_abs] at ht2
  have hc : C * |t| ≤ ‖w‖ / 2 :=
    (mul_le_mul_of_nonneg_left ht2.le hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  rw [stateError_def, ← LinearMap.sub_apply, ← map_sub]
  have hrev := norm_sub_norm_le ((t ^ k : ℝ) • w) (Matrix.toEuclideanLin (U t - V t) ketZero)
  rw [norm_smul, Real.norm_eq_abs, abs_pow] at hrev
  have hsym := norm_sub_rev ((t ^ k : ℝ) • w) (Matrix.toEuclideanLin (U t - V t) ketZero)
  nlinarith [pow_nonneg (abs_nonneg t) k]

private lemma eventually_stateError_upper_bound {U V : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ}
    {c : ℝ} (hc : 0 < c)
    (hO : (fun t : ℝ ↦ stateError (U t) (V t) ketZero) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ (k + 1)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), stateError (U t) (V t) ketZero < c * |t| ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  filter_upwards [((hC.bound.and (Metric.ball_mem_nhds (0 : ℝ)
    (div_pos hc hC_pos))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin] with
    t ⟨⟨ht1, ht2⟩, ht0⟩
  rw [Real.norm_of_nonneg (stateError_nonneg _ _ _), Real.norm_eq_abs, abs_pow,
    pow_succ'] at ht1
  rw [dist_zero_right, Real.norm_eq_abs] at ht2
  have hc' : C * |t| < c :=
    (mul_lt_mul_of_pos_left ht2 hC_pos).trans_eq (by field_simp [hC_pos.ne'])
  exact (ht1.trans_eq (by ring)).trans_lt
    (mul_lt_mul_of_pos_right hc' (pow_pos (abs_pos.mpr ht0) k))

/-- Asymptotic strict separation of all four methods at `α = β = 1` on `|0⟩`: for `t ≠ 0`
sufficiently close to `0`, `ε(S₃, t) < ε(Q₃, t) < ε(S₂, t) < ε(J₁, t)`. -/
theorem stateError_pauliZ_add_pauliX_ketZero_strict_order :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      stateError (assocS3 pauliZ pauliX t) (assocExactEvol pauliZ pauliX t) ketZero <
          stateError (assocQ3Ham pauliZ pauliX t) (assocExactEvol pauliZ pauliX t) ketZero ∧
        stateError (assocQ3Ham pauliZ pauliX t) (assocExactEvol pauliZ pauliX t) ketZero <
          stateError (assocS2Ham pauliZ pauliX t) (assocExactEvol pauliZ pauliX t) ketZero ∧
        stateError (assocS2Ham pauliZ pauliX t) (assocExactEvol pauliZ pauliX t) ketZero <
          stateError (assocJ1 pauliZ pauliX t) (assocExactEvol pauliZ pauliX t) ketZero := by
  have hw1 : (ketOne : EuclideanSpace ℂ (Fin 2)) ≠ 0 :=
    fun h0 ↦ by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
  let w2 : EuclideanSpace ℂ (Fin 2) :=
    (Complex.I / 3 : ℂ) • ketZero - (Complex.I / 6 : ℂ) • ketOne
  have hw2 : w2 ≠ 0 :=
    fun h0 ↦ by simpa [w2] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v 0).im) h0
  let w3 : EuclideanSpace ℂ (Fin 2) := (6⁻¹ : ℂ) • ketZero
  have hw3 : w3 ≠ 0 :=
    fun h0 ↦ by simpa [w3] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v 0).re) h0
  exact ((eventually_stateError_upper_bound (k := 4) (half_pos (norm_pos_iff.mpr hw3))
    stateError_assocS3_pauliZ_add_pauliX_ketZero_isBigO_pow_five).and
    ((eventually_stateError_lower_bound hw3 assocQ3Ham_pauliZX_leading_error_ketZero).and
    ((eventually_stateError_upper_bound (k := 3) (half_pos (norm_pos_iff.mpr hw2))
      stateError_assocQ3Ham_pauliZ_add_pauliX_ketZero_isBigO).and
    ((eventually_stateError_lower_bound hw2 assocS2Ham_pauliZX_leading_error_ketZero).and
    ((eventually_stateError_upper_bound (k := 2) (half_pos (norm_pos_iff.mpr hw1))
      stateError_assocS2Ham_pauliZ_add_pauliX_ketZero_isBigO).and
    (eventually_stateError_lower_bound hw1 assocJ1_pauliZX_leading_error_ketZero)))))).mono
    fun _ ⟨hS3h, hQ3l, hQ3h, hS2l, hS2h, hJ1l⟩ ↦
      ⟨hS3h.trans_le hQ3l, hQ3h.trans_le hS2l, hS2h.trans_le hJ1l⟩

end StateFidelity

end Papers.arxiv_2412_20604

end
