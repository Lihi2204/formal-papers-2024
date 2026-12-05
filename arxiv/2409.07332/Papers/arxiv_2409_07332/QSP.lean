module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2409_07332.FejerRiesz

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indefinite-Parity Quantum Signal Processing (Phase-Factor Existence)

Unconditional formalization (under standard Lean axioms) of the indefinite-parity QSP
representation underlying Section 2.2 (`section:circuit`, Fig. 5, lines 463–530) of
O'Brien and Sünderhauf, "Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`),
following Sünderhauf (2023).

## Main definitions

* `Papers.arxiv_2409_07332.rxMatrix`:
  single-qubit X-rotation `R_X(φ) = cos(φ/2) I - i sin(φ/2) X`.
* `Papers.arxiv_2409_07332.diagZ0`, `diagZ1`, `qspProduct`:
  the `2 × 2` alternating signal-processing product of Fig. 5 (`2d` signal operators and
  `2d + 1` rotations).
* `Papers.arxiv_2409_07332.qspEigenPlus`, `qspEigenMinus`:
  unit-circle eigenvalues `λ_±(t) = -t ± i √(1 - t²)` of `C_0(U_x) P_0`.

## Main results

* `Papers.arxiv_2409_07332.qsp_exists_phases`:
  for any real polynomial `p` of degree `≤ d` bounded by `1` on `[-1, 1]`, there exist
  `2d + 1` real angles `φ : Fin (2 * d + 1) → ℝ` such that `qspProduct d φ λ_±` has
  `(false, false)`-entry equal to `p(t)` at both `λ_± = -t ± i √(1 - t²)` for all `t ∈ [-1, 1]`.
-/

public section

namespace Papers.arxiv_2409_07332

open Polynomial
open scoped Matrix

/-! ### Single-qubit `R_X` rotations and `2 × 2` QSP matrix product -/

/-- Single-qubit X-rotation matrix `R_X(φ) = [[cos(φ/2), -i sin(φ/2)], [-i sin(φ/2), cos(φ/2)]]`.
-/
public noncomputable def rxMatrix (φ : ℝ) : Matrix Bool Bool ℂ :=
  fun a b ↦ if a = b then (Real.cos (φ / 2) : ℂ) else -Complex.I * (Real.sin (φ / 2) : ℂ)

/-- `R_X(φ)` is unitary for every real angle `φ`. -/
public theorem rxMatrix_mem_unitaryGroup (φ : ℝ) :
    rxMatrix φ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  have hsc : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases a <;> cases b <;>
    simp only [rxMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, map_mul,
      map_neg, Complex.conj_I, Complex.conj_ofReal]
  · linear_combination hsc - (Real.sin (φ / 2) : ℂ) ^ 2 * hi
  · ring
  · ring
  · linear_combination hsc - (Real.sin (φ / 2) : ℂ) ^ 2 * hi

/-- `R_X(φ₁) * R_X(φ₂) = R_X(φ₁ + φ₂)`. -/
public theorem rxMatrix_mul (φ₁ φ₂ : ℝ) :
    rxMatrix φ₁ * rxMatrix φ₂ = rxMatrix (φ₁ + φ₂) := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool]
  have hcos : (Real.cos ((φ₁ + φ₂) / 2) : ℂ) =
      (Real.cos (φ₁ / 2) : ℂ) * (Real.cos (φ₂ / 2) : ℂ) -
        (Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ) := by
    rw [add_div, Real.cos_add]; push_cast; rfl
  have hsin : (Real.sin ((φ₁ + φ₂) / 2) : ℂ) =
      (Real.sin (φ₁ / 2) : ℂ) * (Real.cos (φ₂ / 2) : ℂ) +
        (Real.cos (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ) := by
    rw [add_div, Real.sin_add]; push_cast; rfl
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases a <;> cases b <;>
    simp only [rxMatrix, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, hcos, hsin]
  · linear_combination ((Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ)) * hi
  · ring
  · ring
  · linear_combination ((Real.sin (φ₁ / 2) : ℂ) * (Real.sin (φ₂ / 2) : ℂ)) * hi

/-- `R_X(-φ) * R_X(φ) = 1`. -/
public theorem rxMatrix_neg_mul (φ : ℝ) : rxMatrix (-φ) * rxMatrix φ = 1 := by
  rw [rxMatrix_mul, neg_add_cancel]
  ext a b
  cases a <;> cases b <;> simp [rxMatrix]

/-- `R_X(φ) * R_X(-φ) = 1`. -/
public theorem rxMatrix_mul_neg (φ : ℝ) : rxMatrix φ * rxMatrix (-φ) = 1 := by
  rw [rxMatrix_mul, add_neg_cancel]
  ext a b
  cases a <;> cases b <;> simp [rxMatrix]

/-- Diagonal signal matrix `diag(z, 1)` (acting on `|v_±, 0⟩, |v_±, 1⟩` under `C_0(U) P_0`). -/
public noncomputable def diagZ0 (z : ℂ) : Matrix Bool Bool ℂ :=
  fun a b ↦ if a = b then (if a then 1 else z) else 0

/-- Entry formula for `diagZ0`. -/
public theorem diagZ0_apply (z : ℂ) (a b : Bool) :
    diagZ0 z a b = if a = b then (if a then 1 else z) else 0 := by
  rfl

/-- Diagonal signal matrix `diag(1, z⁻¹)` (acting on `|v_±, 0⟩, |v_±, 1⟩` under `P_1 C_1(U)`). -/
public noncomputable def diagZ1 (z : ℂ) : Matrix Bool Bool ℂ :=
  fun a b ↦ if a = b then (if a then z⁻¹ else 1) else 0

/-- Entry formula for `diagZ1`. -/
public theorem diagZ1_apply (z : ℂ) (a b : Bool) :
    diagZ1 z a b = if a = b then (if a then z⁻¹ else 1) else 0 := by
  rfl

/-- Symmetric half-step signal matrix `diag(w, w⁻¹)`. -/
private noncomputable def zShift (w : ℂ) : Matrix Bool Bool ℂ :=
  fun a b ↦ if a = b then (if a then w⁻¹ else w) else 0

private theorem diagZ1_rx_diagZ0_eq_zShift (φ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    diagZ1 (w ^ 2) * rxMatrix φ * diagZ0 (w ^ 2) = zShift w * rxMatrix φ * zShift w := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp only [diagZ1, diagZ0, zShift, rxMatrix, ite_true, ite_false,
    Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add, one_mul,
    mul_one]
  · field_simp [hw]
  · field_simp [hw]
  · field_simp [hw]
  · field_simp [hw]

/-- The `2 × 2` indefinite-parity QSP product of Fig. 5 (`2d` signal operators and `2d + 1`
rotations `φ_0, ..., φ_{2d}`):
`R_X(φ_{2d}) · diag(1, z⁻¹) · R_X(φ_{2d-1}) · diag(z, 1) · ... · R_X(φ_0)`. -/
public noncomputable def qspProduct : (d : ℕ) → (Fin (2 * d + 1) → ℝ) → ℂ → Matrix Bool Bool ℂ
  | 0, φ, _ => rxMatrix (φ 0)
  | d + 1, φ, z =>
    rxMatrix (φ ⟨2 * d + 2, by omega⟩) * diagZ1 z *
      rxMatrix (φ ⟨2 * d + 1, by omega⟩) * diagZ0 z *
      qspProduct d (fun i ↦ φ ⟨i.val, by omega⟩) z

/-- Base case `d = 0` of `qspProduct`. -/
public theorem qspProduct_zero (φ : Fin 1 → ℝ) (z : ℂ) :
    qspProduct 0 φ z = rxMatrix (φ 0) := by
  rfl

/-- Inductive step `d + 1` of `qspProduct`. -/
public theorem qspProduct_succ (d : ℕ) (φ : Fin (2 * (d + 1) + 1) → ℝ) (z : ℂ) :
    qspProduct (d + 1) φ z =
      rxMatrix (φ ⟨2 * d + 2, by omega⟩) * diagZ1 z *
        rxMatrix (φ ⟨2 * d + 1, by omega⟩) * diagZ0 z *
        qspProduct d (fun i ↦ φ ⟨i.val, by omega⟩) z := by
  rfl

/-- Half-step `SU(2)` QSP product with `m` insertions of `diag(w, w⁻¹)` and `m + 1` rotations. -/
private noncomputable def qspStepProduct : (m : ℕ) → (Fin (m + 1) → ℝ) → ℂ → Matrix Bool Bool ℂ
  | 0, φ, _ => rxMatrix (φ 0)
  | m + 1, φ, w =>
    rxMatrix (φ (Fin.last (m + 1))) * zShift w * qspStepProduct m (fun i ↦ φ i.castSucc) w

private theorem qspProduct_eq_qspStepProduct (d : ℕ) (φ : Fin (2 * d + 1) → ℝ)
    {w : ℂ} (hw : w ≠ 0) :
    qspProduct d φ (w ^ 2) = qspStepProduct (2 * d) φ w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : qspProduct (d + 1) φ (w ^ 2) =
        rxMatrix (φ ⟨2 * d + 2, by omega⟩) *
          (diagZ1 (w ^ 2) * rxMatrix (φ ⟨2 * d + 1, by omega⟩) * diagZ0 (w ^ 2)) *
          qspProduct d (fun i ↦ φ ⟨i.val, by omega⟩) (w ^ 2) := by
      simp only [qspProduct, Matrix.mul_assoc]
    rw [hstep, diagZ1_rx_diagZ0_eq_zShift _ hw, ih]
    change rxMatrix (φ ⟨2 * d + 2, by omega⟩) *
        (zShift w * rxMatrix (φ ⟨2 * d + 1, by omega⟩) * zShift w) *
        qspStepProduct (2 * d) (fun i ↦ φ ⟨i.val, by omega⟩) w =
      rxMatrix (φ (Fin.last (2 * d + 2))) * zShift w *
        (rxMatrix (φ (Fin.last (2 * d + 1)).castSucc) * zShift w *
          qspStepProduct (2 * d) (fun i ↦ φ i.castSucc.castSucc) w)
    simp only [Matrix.mul_assoc]
    rfl

/-! ### Inductive `SU(2)` QSP factorization -/

/-- The `2 × 2` matrix `M_m(P, Q, w)` associated to a degree-`≤ m` real polynomial pair `(P, Q)`.
-/
private noncomputable def qspMatrix (m : ℕ) (P Q : ℝ[X]) (w : ℂ) : Matrix Bool Bool ℂ :=
  fun a b ↦
    match a, b with
    | false, false => w ^ (-(m : ℤ)) * P.aeval (w ^ 2)
    | false, true  => -Complex.I * w ^ (-(m : ℤ)) * Q.aeval (w ^ 2)
    | true,  false => -Complex.I * w ^ (m : ℤ) * Q.aeval ((w ^ 2)⁻¹)
    | true,  true  => w ^ (m : ℤ) * P.aeval ((w ^ 2)⁻¹)

/-- Every real unit vector `(c, s)` with `c^2 + s^2 = 1` equals `(cos(φ/2), sin(φ/2))` for some
angle `φ : ℝ`. -/
private theorem exists_angle_cos_sin {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos (φ / 2) = c ∧ Real.sin (φ / 2) = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have h1mc : 0 ≤ 1 - c ^ 2 := by nlinarith [sq_nonneg s]
  have hsin_val : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hsin_sq : (Real.sin (Real.arccos c)) ^ 2 = s ^ 2 := by
    rw [hsin_val, Real.sq_sqrt h1mc]; linarith
  have hnn : 0 ≤ Real.sin (Real.arccos c) := by rw [hsin_val]; exact Real.sqrt_nonneg _
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨2 * Real.arccos c, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ (by norm_num), Real.cos_arccos hc1 hc2]
    · rw [mul_div_cancel_left₀ _ (by norm_num)]; nlinarith
  · refine ⟨-(2 * Real.arccos c), ?_, ?_⟩
    · rw [neg_div, mul_div_cancel_left₀ _ (by norm_num), Real.cos_neg, Real.cos_arccos hc1 hc2]
    · rw [neg_div, mul_div_cancel_left₀ _ (by norm_num), Real.sin_neg]; nlinarith

/-- Angle selection for one step of the QSP degree reduction. -/
private theorem exists_cancel_angle {a b c d : ℝ} (horth : a * b + c * d = 0) :
    ∃ φ : ℝ, Real.cos (φ / 2) * a + Real.sin (φ / 2) * d = 0 ∧
      Real.cos (φ / 2) * c - Real.sin (φ / 2) * b = 0 := by
  by_cases hu : a ^ 2 + d ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg d]
    by_cases hv : b ^ 2 + c ^ 2 = 0
    · have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
      have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
      refine ⟨0, ?_, ?_⟩ <;> simp [ha, hb, hc, hd]
    · have hvpos : 0 < b ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hv)
      let r := Real.sqrt (b ^ 2 + c ^ 2)
      have hrsq : r ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt hvpos.le
      have hunit : (b / r) ^ 2 + (c / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, hrsq, div_self hvpos.ne']
      rcases exists_angle_cos_sin hunit with ⟨φ, hcos, hsin⟩
      refine ⟨φ, ?_, ?_⟩
      · rw [ha, hd]; ring
      · rw [hcos, hsin]; ring
  · have hupos : 0 < a ^ 2 + d ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hu)
    let r := Real.sqrt (a ^ 2 + d ^ 2)
    have hrsq : r ^ 2 = a ^ 2 + d ^ 2 := Real.sq_sqrt hupos.le
    have hunit : (-d / r) ^ 2 + (a / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, ← add_div, add_comm, hrsq, div_self hupos.ne']
    rcases exists_angle_cos_sin hunit with ⟨φ, hcos, hsin⟩
    refine ⟨φ, ?_, ?_⟩
    · rw [hcos, hsin]; ring
    · rw [hcos, hsin]
      have : (-d / r) * c - (a / r) * b = -(a * b + c * d) / r := by ring
      rw [this, horth, neg_zero, zero_div]

private theorem poly_eq_X_mul_of_coeff_zero {P : ℝ[X]} (h0 : P.coeff 0 = 0) :
    ∃ P' : ℝ[X], P = X * P' ∧ P'.natDegree ≤ P.natDegree - 1 := by
  refine ⟨P.divX, ?_, ?_⟩
  · have h := Polynomial.X_mul_divX_add P
    rw [h0, map_zero, add_zero] at h
    exact h.symm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Inductive `SU(2)` QSP factorization: any degree-`≤ m` real polynomial pair `(P, Q)`
satisfying `P * polyRev m P + Q * polyRev m Q = X ^ m` is realized by `qspStepProduct m φ w`
for some `m + 1` real angles `φ : Fin (m + 1) → ℝ`. -/
private theorem qspStepProduct_exists (m : ℕ) :
    ∀ (P Q : ℝ[X]), P.natDegree ≤ m → Q.natDegree ≤ m →
      P * polyRev m P + Q * polyRev m Q = X ^ m →
      ∃ φ : Fin (m + 1) → ℝ, ∀ {w : ℂ}, w ≠ 0 →
        qspStepProduct m φ w = qspMatrix m P Q w := by
  induction m with
  | zero =>
    intro P Q hP hQ hunit
    have hPeq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP
    have hQeq : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
    have hcs : (P.coeff 0) ^ 2 + (Q.coeff 0) ^ 2 = 1 := by
      have hc := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hunit
      rw [coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, coeff_polyRev,
        coeff_polyRev, pow_zero] at hc
      simp only [Nat.zero_le, ite_true, Nat.sub_zero, AddMonoidAlgebra.coeff_one_zero] at hc
      linarith [sq (P.coeff 0), sq (Q.coeff 0)]
    rcases exists_angle_cos_sin hcs with ⟨φ₀, hcos, hsin⟩
    refine ⟨fun _ ↦ φ₀, fun {w} _ ↦ ?_⟩
    ext a b
    have hPa : P.aeval (w ^ 2) = (P.coeff 0 : ℂ) := by
      conv_lhs => rw [hPeq]
      simp [aeval_C]
    have hPainv : P.aeval ((w ^ 2)⁻¹) = (P.coeff 0 : ℂ) := by
      conv_lhs => rw [hPeq]
      simp [aeval_C]
    have hQa : Q.aeval (w ^ 2) = (Q.coeff 0 : ℂ) := by
      conv_lhs => rw [hQeq]
      simp [aeval_C]
    have hQainv : Q.aeval ((w ^ 2)⁻¹) = (Q.coeff 0 : ℂ) := by
      conv_lhs => rw [hQeq]
      simp [aeval_C]
    cases a <;> cases b <;>
      simp [qspStepProduct, qspMatrix, rxMatrix, hPa, hPainv, hQa, hQainv, hcos, hsin]
  | succ m ih =>
    intro P Q hP hQ hunit
    have hcoeff0 :
        P.coeff 0 * P.coeff (m + 1) + Q.coeff 0 * Q.coeff (m + 1) = 0 := by
      have hc := congrArg (fun f : ℝ[X] ↦ f.coeff 0) hunit
      rw [coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, coeff_polyRev,
        coeff_polyRev, coeff_X_pow] at hc
      simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.zero_ne_add_one, ite_false] at hc
      exact hc
    rcases exists_cancel_angle hcoeff0 with ⟨φ_top, hcancelP, hcancelQ⟩
    let c : ℝ := Real.cos (φ_top / 2)
    let s : ℝ := Real.sin (φ_top / 2)
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ_top / 2)
    let P₁ : ℝ[X] := C c * P + C s * polyRev (m + 1) Q
    let Q₁ : ℝ[X] := C c * Q - C s * polyRev (m + 1) P
    have hP₁deg : P₁.natDegree ≤ m + 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hP
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_polyRev_le _ _)
    have hQ₁deg : Q₁.natDegree ≤ m + 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hQ
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_polyRev_le _ _)
    have hP₁0 : P₁.coeff 0 = 0 := by
      simp [P₁, coeff_polyRev, c, s, hcancelP]
    have hQ₁0 : Q₁.coeff 0 = 0 := by
      simp [Q₁, coeff_polyRev, c, s, hcancelQ]
    rcases poly_eq_X_mul_of_coeff_zero hP₁0 with ⟨P', hP'eq, hP'deg0⟩
    rcases poly_eq_X_mul_of_coeff_zero hQ₁0 with ⟨Q', hQ'eq, hQ'deg0⟩
    have hP'deg : P'.natDegree ≤ m := le_trans hP'deg0 (Nat.sub_le_sub_right hP₁deg 1)
    have hQ'deg : Q'.natDegree ≤ m := le_trans hQ'deg0 (Nat.sub_le_sub_right hQ₁deg 1)
    have hunit1 : P₁ * polyRev (m + 1) P₁ + Q₁ * polyRev (m + 1) Q₁ = X ^ (m + 1) := by
      have hrP₁ : polyRev (m + 1) P₁ = C c * polyRev (m + 1) P + C s * Q := by
        simp only [P₁, polyRev_add, polyRev_C_mul, polyRev_polyRev hQ]
      have hrQ₁ : polyRev (m + 1) Q₁ = C c * polyRev (m + 1) Q - C s * P := by
        simp only [Q₁, polyRev_sub, polyRev_C_mul, polyRev_polyRev hP]
      rw [hrP₁, hrQ₁]
      have hCcs : C c ^ 2 + C s ^ 2 = (1 : ℝ[X]) := by
        rw [← map_pow, ← map_pow, ← map_add, hcs, map_one]
      calc (C c * P + C s * polyRev (m + 1) Q) * (C c * polyRev (m + 1) P + C s * Q) +
            (C c * Q - C s * polyRev (m + 1) P) * (C c * polyRev (m + 1) Q - C s * P)
          = (C c ^ 2 + C s ^ 2) * (P * polyRev (m + 1) P + Q * polyRev (m + 1) Q) := by ring
        _ = X ^ (m + 1) := by rw [hCcs, one_mul, hunit]
    have hrevX : ∀ R : ℝ[X], R.natDegree ≤ m → polyRev (m + 1) (X * R) = polyRev m R := by
      intro R hR
      ext k
      rw [coeff_polyRev, coeff_polyRev]
      by_cases hk : k ≤ m
      · have hkm1 : k ≤ m + 1 := Nat.le_succ_of_le hk
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        simp [hk, hkm1, hsub, Polynomial.coeff_X_mul]
      · by_cases hkeq : k = m + 1
        · subst hkeq; simp
        · have hgt : ¬(k ≤ m + 1) := by omega
          simp [hk, hgt]
    have hunit' : P' * polyRev m P' + Q' * polyRev m Q' = X ^ m := by
      have hmul : X * (P' * polyRev m P' + Q' * polyRev m Q') = X * X ^ m := by
        calc X * (P' * polyRev m P' + Q' * polyRev m Q')
            = (X * P') * polyRev (m + 1) (X * P') + (X * Q') * polyRev (m + 1) (X * Q') := by
              rw [hrevX P' hP'deg, hrevX Q' hQ'deg]; ring
          _ = P₁ * polyRev (m + 1) P₁ + Q₁ * polyRev (m + 1) Q₁ := by rw [← hP'eq, ← hQ'eq]
          _ = X ^ (m + 1) := hunit1
          _ = X * X ^ m := by rw [pow_succ']
      exact mul_left_cancel₀ Polynomial.X_ne_zero hmul
    rcases ih P' Q' hP'deg hQ'deg hunit' with ⟨φ_rest, hrest⟩
    let φ : Fin (m + 2) → ℝ := Fin.snoc φ_rest φ_top
    refine ⟨φ, fun {w} hw ↦ ?_⟩
    have hsnoc_last : φ (Fin.last (m + 1)) = φ_top := by simp [φ]
    have hsnoc_init : (fun i : Fin (m + 1) ↦ φ i.castSucc) = φ_rest := by
      funext i; simp [φ]
    rw [qspStepProduct, hsnoc_last, hsnoc_init, hrest hw]
    have hstep_rel : rxMatrix (-φ_top) * qspMatrix (m + 1) P Q w =
        zShift w * qspMatrix m P' Q' w := by
      have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hrevQ : (polyRev (m + 1) Q).aeval (w ^ 2) = (w ^ 2) ^ (m + 1) * Q.aeval ((w ^ 2)⁻¹) :=
        aeval_polyRev hQ hw2
      have hrevP : (polyRev (m + 1) P).aeval (w ^ 2) = (w ^ 2) ^ (m + 1) * P.aeval ((w ^ 2)⁻¹) :=
        aeval_polyRev hP hw2
      have hrevQinv : (polyRev (m + 1) Q).aeval ((w ^ 2)⁻¹) =
          ((w ^ 2)⁻¹) ^ (m + 1) * Q.aeval (w ^ 2) := by
        simpa [inv_inv] using aeval_polyRev hQ (inv_ne_zero hw2)
      have hrevPinv : (polyRev (m + 1) P).aeval ((w ^ 2)⁻¹) =
          ((w ^ 2)⁻¹) ^ (m + 1) * P.aeval (w ^ 2) := by
        simpa [inv_inv] using aeval_polyRev hP (inv_ne_zero hw2)
      have hP'eval : w ^ 2 * P'.aeval (w ^ 2) =
          (c : ℂ) * P.aeval (w ^ 2) + (s : ℂ) * (w ^ 2) ^ (m + 1) * Q.aeval ((w ^ 2)⁻¹) := by
        have := congrArg (Polynomial.aeval (w ^ 2)) hP'eq
        simp only [P₁, map_add, map_mul, aeval_C, aeval_X, hrevQ] at this
        simpa [mul_assoc] using this.symm
      have hQ'eval : w ^ 2 * Q'.aeval (w ^ 2) =
          (c : ℂ) * Q.aeval (w ^ 2) - (s : ℂ) * (w ^ 2) ^ (m + 1) * P.aeval ((w ^ 2)⁻¹) := by
        have := congrArg (Polynomial.aeval (w ^ 2)) hQ'eq
        simp only [Q₁, map_sub, map_mul, aeval_C, aeval_X, hrevP] at this
        simpa [mul_assoc] using this.symm
      have hP'eval_inv : (w ^ 2)⁻¹ * P'.aeval ((w ^ 2)⁻¹) =
          (c : ℂ) * P.aeval ((w ^ 2)⁻¹) +
            (s : ℂ) * ((w ^ 2)⁻¹) ^ (m + 1) * Q.aeval (w ^ 2) := by
        have := congrArg (Polynomial.aeval ((w ^ 2)⁻¹)) hP'eq
        simp only [P₁, map_add, map_mul, aeval_C, aeval_X, hrevQinv] at this
        simpa [mul_assoc] using this.symm
      have hQ'eval_inv : (w ^ 2)⁻¹ * Q'.aeval ((w ^ 2)⁻¹) =
          (c : ℂ) * Q.aeval ((w ^ 2)⁻¹) -
            (s : ℂ) * ((w ^ 2)⁻¹) ^ (m + 1) * P.aeval (w ^ 2) := by
        have := congrArg (Polynomial.aeval ((w ^ 2)⁻¹)) hQ'eq
        simp only [Q₁, map_sub, map_mul, aeval_C, aeval_X, hrevPinv] at this
        simpa [mul_assoc] using this.symm
      have hpow1 : w ^ (-(m + 1 : ℤ)) * w ^ 2 = w * w ^ (-(m : ℤ)) := by
        rw [← zpow_natCast w 2, ← zpow_add₀ hw, ← zpow_one_add₀ hw]
        congr 1; omega
      have hpow2 : w ^ (-(m + 1 : ℤ)) * (w ^ 2) ^ (m + 1) = w ^ (m + 1 : ℤ) := by
        rw [← pow_mul, ← zpow_natCast w (2 * (m + 1)), ← zpow_add₀ hw]
        congr 1; push_cast; omega
      have hpow3 : w ^ (m + 1 : ℤ) * (w ^ 2)⁻¹ = w⁻¹ * w ^ (m : ℤ) := by
        rw [← zpow_natCast w 2, ← zpow_neg, ← zpow_add₀ hw, ← zpow_neg_one, ← zpow_add₀ hw]
        congr 1; omega
      have hpow4 : w ^ (m + 1 : ℤ) * ((w ^ 2)⁻¹) ^ (m + 1) = w ^ (-(m + 1 : ℤ)) := by
        rw [inv_pow, ← pow_mul, ← zpow_natCast w (2 * (m + 1)), ← zpow_neg, ← zpow_add₀ hw]
        congr 1; push_cast; omega
      ext a b
      simp only [Matrix.mul_apply, Fintype.sum_bool]
      cases a <;> cases b <;>
        simp only [rxMatrix, zShift, qspMatrix, neg_div, Real.cos_neg, Real.sin_neg,
          Complex.ofReal_neg, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
          zero_mul, add_zero, zero_add]
      · change (-Complex.I * -(s : ℂ)) * (-Complex.I * w ^ (m + 1 : ℤ) * Q.aeval ((w ^ 2)⁻¹)) +
            (c : ℂ) * (w ^ (-(m + 1 : ℤ)) * P.aeval (w ^ 2)) =
            w * (w ^ (-(m : ℤ)) * P'.aeval (w ^ 2))
        linear_combination -((s : ℂ) * w ^ (m + 1 : ℤ) * Q.aeval ((w ^ 2)⁻¹)) * hi -
          (s : ℂ) * Q.aeval ((w ^ 2)⁻¹) * hpow2 - w ^ (-(m + 1 : ℤ)) * hP'eval +
          P'.aeval (w ^ 2) * hpow1
      · change (-Complex.I * -(s : ℂ)) * (w ^ (m + 1 : ℤ) * P.aeval ((w ^ 2)⁻¹)) +
            (c : ℂ) * (-Complex.I * w ^ (-(m + 1 : ℤ)) * Q.aeval (w ^ 2)) =
            w * (-Complex.I * w ^ (-(m : ℤ)) * Q'.aeval (w ^ 2))
        linear_combination -(Complex.I * (s : ℂ) * P.aeval ((w ^ 2)⁻¹) * hpow2) +
          Complex.I * w ^ (-(m + 1 : ℤ)) * hQ'eval -
          Complex.I * Q'.aeval (w ^ 2) * hpow1
      · change (c : ℂ) * (-Complex.I * w ^ (m + 1 : ℤ) * Q.aeval ((w ^ 2)⁻¹)) +
            (-Complex.I * -(s : ℂ)) * (w ^ (-(m + 1 : ℤ)) * P.aeval (w ^ 2)) =
            w⁻¹ * (-Complex.I * w ^ (m : ℤ) * Q'.aeval ((w ^ 2)⁻¹))
        linear_combination -(Complex.I * (s : ℂ) * P.aeval (w ^ 2) * hpow4) +
          Complex.I * w ^ (m + 1 : ℤ) * hQ'eval_inv -
          Complex.I * Q'.aeval ((w ^ 2)⁻¹) * hpow3
      · change (c : ℂ) * (w ^ (m + 1 : ℤ) * P.aeval ((w ^ 2)⁻¹)) +
            (-Complex.I * -(s : ℂ)) * (-Complex.I * w ^ (-(m + 1 : ℤ)) * Q.aeval (w ^ 2)) =
            w⁻¹ * (w ^ (m : ℤ) * P'.aeval ((w ^ 2)⁻¹))
        linear_combination -((s : ℂ) * w ^ (-(m + 1 : ℤ)) * Q.aeval (w ^ 2)) * hi -
          (s : ℂ) * Q.aeval (w ^ 2) * hpow4 - w ^ (m + 1 : ℤ) * hP'eval_inv +
          P'.aeval ((w ^ 2)⁻¹) * hpow3
    calc rxMatrix φ_top * zShift w * qspMatrix m P' Q' w
        = rxMatrix φ_top * (zShift w * qspMatrix m P' Q' w) := by rw [Matrix.mul_assoc]
      _ = rxMatrix φ_top * (rxMatrix (-φ_top) * qspMatrix (m + 1) P Q w) := by rw [hstep_rel]
      _ = (rxMatrix φ_top * rxMatrix (-φ_top)) * qspMatrix (m + 1) P Q w := by
          rw [Matrix.mul_assoc]
      _ = qspMatrix (m + 1) P Q w := by rw [rxMatrix_mul_neg, Matrix.one_mul]

/-! ### Main indefinite-parity QSP phase-factor existence theorem -/

/-- The positive-imaginary unit-circle signal eigenvalue `λ_+(t) = -t + i √(1 - t²)` of
`C_0(U_x) P_0` on the 2D invariant subspace of a Hermitian involutive block encoding of `t`. -/
public noncomputable def qspEigenPlus (t : ℝ) : ℂ :=
  (-t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ)

/-- Defining formula for `qspEigenPlus`. -/
public theorem qspEigenPlus_eq (t : ℝ) :
    qspEigenPlus t = (-t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) := by
  rfl

/-- The negative-imaginary unit-circle signal eigenvalue `λ_-(t) = -t - i √(1 - t²)`. -/
public noncomputable def qspEigenMinus (t : ℝ) : ℂ :=
  (-t : ℂ) - Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ)

/-- Defining formula for `qspEigenMinus`. -/
public theorem qspEigenMinus_eq (t : ℝ) :
    qspEigenMinus t = (-t : ℂ) - Complex.I * (Real.sqrt (1 - t ^ 2) : ℂ) := by
  rfl

/-- `λ_+(t) * λ_-(t) = 1` for `t ∈ [-1, 1]`. -/
public theorem qspEigenPlus_mul_qspEigenMinus {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    qspEigenPlus t * qspEigenMinus t = 1 := by
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : (Real.sqrt (1 - t ^ 2) : ℂ) ^ 2 = (1 - (t : ℂ) ^ 2) := by
    exact_mod_cast Real.sq_sqrt h1
  unfold qspEigenPlus qspEigenMinus
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((Real.sqrt (1 - t ^ 2) : ℂ) ^ 2) * hi + hsq

/-- `λ_+(t) ≠ 0` for `t ∈ [-1, 1]`. -/
public theorem qspEigenPlus_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    qspEigenPlus t ≠ 0 := by
  intro h
  have h1 := qspEigenPlus_mul_qspEigenMinus ht
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- `λ_-(t) ≠ 0` for `t ∈ [-1, 1]`. -/
public theorem qspEigenMinus_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    qspEigenMinus t ≠ 0 := by
  intro h
  have h1 := qspEigenPlus_mul_qspEigenMinus ht
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

private theorem aeval_ofReal (p : ℝ[X]) (t : ℝ) :
    p.aeval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ ih1 ih2 => simp [ih1, ih2]
  | monomial n a => simp [aeval_monomial]

/-- **Indefinite-Parity QSP Phase-Factor Existence Theorem** (Section 2.2, Fig. 5, lines 463–530):
for every real polynomial `p` of degree `≤ d` satisfying Condition (1) (`|p(t)| ≤ 1` for all
`t ∈ [-1, 1]`), there exist `2d + 1` real angles `φ : Fin (2 * d + 1) → ℝ` such that the
indefinite-parity QSP matrix product `qspProduct d φ z` has `(false, false)`-entry equal to
`p(t)` at both `z = λ_+(t)` and `z = λ_-(t)` for every `t ∈ [-1, 1]`. -/
public theorem qsp_exists_phases {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) :
    ∃ φ : Fin (2 * d + 1) → ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      qspProduct d φ (qspEigenPlus t) false false = ((p.eval t : ℝ) : ℂ) ∧
      qspProduct d φ (qspEigenMinus t) false false = ((p.eval t : ℝ) : ℂ) := by
  rcases exists_real_fejer_riesz hp hbnd with ⟨Q, hQdeg, hunit⟩
  rcases qspStepProduct_exists (2 * d) (symmLift d p) Q
      (natDegree_symmLift_le d p) hQdeg hunit with ⟨φ, hφ⟩
  refine ⟨φ, fun t ht ↦ ?_⟩
  have h1mt : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have h1pt : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have hsqrt_prod : Real.sqrt ((1 - t) / 2) * Real.sqrt ((1 + t) / 2) =
      Real.sqrt (1 - t ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1mt]
    have hmul : (1 - t) / 2 * ((1 + t) / 2) = (1 - t ^ 2) / 4 := by ring
    rw [hmul, Real.sqrt_div (by nlinarith [ht.1, ht.2]), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  let wPlus : ℂ := (Real.sqrt ((1 - t) / 2) : ℂ) + Complex.I * (Real.sqrt ((1 + t) / 2) : ℂ)
  let wMinus : ℂ := (Real.sqrt ((1 - t) / 2) : ℂ) - Complex.I * (Real.sqrt ((1 + t) / 2) : ℂ)
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  have hwPlus_sq : wPlus ^ 2 = qspEigenPlus t := by
    simp only [wPlus, qspEigenPlus]
    have hs1 : (Real.sqrt ((1 - t) / 2) : ℂ) ^ 2 = ((1 - t) / 2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt h1mt
    have hs2 : (Real.sqrt ((1 + t) / 2) : ℂ) ^ 2 = ((1 + t) / 2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt h1pt
    have hs12 : (Real.sqrt ((1 - t) / 2) : ℂ) * (Real.sqrt ((1 + t) / 2) : ℂ) =
        (Real.sqrt (1 - t ^ 2) : ℂ) / 2 := by
      exact_mod_cast hsqrt_prod
    linear_combination hs1 - hs2 + (Real.sqrt ((1 + t) / 2) : ℂ) ^ 2 * hi + 2 * Complex.I * hs12
  have hwMinus_sq : wMinus ^ 2 = qspEigenMinus t := by
    simp only [wMinus, qspEigenMinus]
    have hs1 : (Real.sqrt ((1 - t) / 2) : ℂ) ^ 2 = ((1 - t) / 2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt h1mt
    have hs2 : (Real.sqrt ((1 + t) / 2) : ℂ) ^ 2 = ((1 + t) / 2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt h1pt
    have hs12 : (Real.sqrt ((1 - t) / 2) : ℂ) * (Real.sqrt ((1 + t) / 2) : ℂ) =
        (Real.sqrt (1 - t ^ 2) : ℂ) / 2 := by
      exact_mod_cast hsqrt_prod
    linear_combination hs1 - hs2 + (Real.sqrt ((1 + t) / 2) : ℂ) ^ 2 * hi - 2 * Complex.I * hs12
  have hwPlus_ne : wPlus ≠ 0 := by
    intro h
    have h0 : qspEigenPlus t = 0 := by rw [← hwPlus_sq, h]; ring
    exact qspEigenPlus_ne_zero ht h0
  have hwMinus_ne : wMinus ≠ 0 := by
    intro h
    have h0 : qspEigenMinus t = 0 := by rw [← hwMinus_sq, h]; ring
    exact qspEigenMinus_ne_zero ht h0
  have hinvPlus : (qspEigenPlus t)⁻¹ = qspEigenMinus t :=
    inv_eq_of_mul_eq_one_right (qspEigenPlus_mul_qspEigenMinus ht)
  have hinvMinus : (qspEigenMinus t)⁻¹ = qspEigenPlus t :=
    inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact qspEigenPlus_mul_qspEigenMinus ht)
  have havgPlus : -(qspEigenPlus t + (qspEigenPlus t)⁻¹) / 2 = (t : ℂ) := by
    rw [hinvPlus]; unfold qspEigenPlus qspEigenMinus; ring
  have havgMinus : -(qspEigenMinus t + (qspEigenMinus t)⁻¹) / 2 = (t : ℂ) := by
    rw [hinvMinus]; unfold qspEigenPlus qspEigenMinus; ring
  have heval_c : p.aeval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := aeval_ofReal p t
  constructor
  · rw [← hwPlus_sq, qspProduct_eq_qspStepProduct d φ hwPlus_ne, hφ hwPlus_ne]
    simp only [qspMatrix, hwPlus_sq]
    rw [aeval_symmLift hp (qspEigenPlus_ne_zero ht), havgPlus, heval_c, ← hwPlus_sq]
    have hcancel : wPlus ^ (-((2 * d : ℕ) : ℤ)) * (wPlus ^ 2) ^ d = 1 := by
      rw [← pow_mul, ← zpow_natCast wPlus (2 * d), ← zpow_add₀ hwPlus_ne]
      simp
    rw [← mul_assoc, hcancel, one_mul]
  · rw [← hwMinus_sq, qspProduct_eq_qspStepProduct d φ hwMinus_ne, hφ hwMinus_ne]
    simp only [qspMatrix, hwMinus_sq]
    rw [aeval_symmLift hp (qspEigenMinus_ne_zero ht), havgMinus, heval_c, ← hwMinus_sq]
    have hcancel : wMinus ^ (-((2 * d : ℕ) : ℤ)) * (wMinus ^ 2) ^ d = 1 := by
      rw [← pow_mul, ← zpow_natCast wMinus (2 * d), ← zpow_add₀ hwMinus_ne]
      simp
    rw [← mul_assoc, hcancel, one_mul]

end Papers.arxiv_2409_07332
