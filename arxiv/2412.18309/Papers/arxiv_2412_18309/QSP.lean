module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_18309.FejerRiesz
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Quantum Signal Processing (Gilyén et al. 2019, Theorems 3–4)

Self-contained, axiom-free formalization of Quantum Signal Processing (QSP) phase-angle
existence in both the `W`-convention and the reflection `R`-convention:

- `qspZRot`, `qspW`, `qspR`: `SU(2)` signal-processing phase rotation and signal operators.
- `qspProdW`, `qspProdR`: length-`d` signal-processing products and exact `W`-to-`R` phase
  conversion (`qspProdR_false_false_eq_qspProdW`).
- `HasParity`: definite-parity predicate on polynomials.
- `exists_qsp_phases_complex`: layer-stripping existence of complex QSP phase angles.
- `exists_qsp_complement`: complementary QSP pair `(P_ℂ, Q)` from `fejer_riesz_real`.
- `exists_qsp_phases_real_R`: real QSP theorem in the reflection `R`-convention.
-/

public section

namespace Papers.arxiv_2412_18309

open Matrix Polynomial
open scoped ComplexOrder

section QSPMatrices

/-- `Z`-axis phase rotation `exp(i φ Z) = diag(e^{iφ}, e^{-iφ})`. -/
noncomputable def qspZRot (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => Complex.exp (φ * Complex.I)
    | true,  true  => Complex.exp (-(φ * Complex.I))
    | _,     _     => 0

@[simp]
theorem qspZRot_false_false (φ : ℝ) : qspZRot φ false false = Complex.exp (φ * Complex.I) := by
  rfl

@[simp]
theorem qspZRot_true_true (φ : ℝ) : qspZRot φ true true = Complex.exp (-(φ * Complex.I)) := by
  rfl

@[simp]
theorem qspZRot_false_true (φ : ℝ) : qspZRot φ false true = 0 := by rfl

@[simp]
theorem qspZRot_true_false (φ : ℝ) : qspZRot φ true false = 0 := by rfl

theorem qspZRot_zero : qspZRot 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp

theorem qspZRot_add (φ₁ φ₂ : ℝ) : qspZRot (φ₁ + φ₂) = qspZRot φ₁ * qspZRot φ₂ := by
  ext b c
  cases b <;> cases c <;>
    simp only [qspZRot_false_false, qspZRot_true_true, qspZRot_false_true, qspZRot_true_false,
      Matrix.mul_apply, Fintype.sum_bool, zero_mul, mul_zero, add_zero, zero_add,
      ← Complex.exp_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

theorem qspZRot_mem_unitaryGroup (φ : ℝ) : qspZRot φ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  have hconj : ∀ t : ℝ, star (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (-((t : ℂ) * Complex.I)) := by
    intro t
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have hconjNeg : ∀ t : ℝ, star (Complex.exp (-((t : ℂ) * Complex.I))) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    intro t
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, qspZRot_false_false, qspZRot_true_true, qspZRot_false_true,
      qspZRot_true_false, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ite_true,
      ite_false, star_zero, mul_zero, zero_mul, add_zero, zero_add, hconj, hconjNeg,
      ← Complex.exp_add, add_neg_cancel, neg_add_cancel, Complex.exp_zero]

/-- QSP signal operator `W(x) = [[x, i√(1-x²)], [i√(1-x²), x]]`. -/
noncomputable def qspW (x : ℝ) : Matrix Bool Bool ℂ :=
  let s : ℂ := Complex.I * (Real.sqrt (1 - x ^ 2) : ℝ)
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (x : ℂ)
    | false, true  => s
    | true,  false => s
    | true,  true  => (x : ℂ)

/-- QSP reflection signal operator `R(x) = [[x, √(1-x²)], [√(1-x²), -x]]`. -/
noncomputable def qspR (x : ℝ) : Matrix Bool Bool ℂ :=
  let s : ℂ := (Real.sqrt (1 - x ^ 2) : ℝ)
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (x : ℂ)
    | false, true  => s
    | true,  false => s
    | true,  true  => -(x : ℂ)

theorem qspR_false_false (x : ℝ) : qspR x false false = (x : ℂ) := by rfl

theorem qspR_false_true (x : ℝ) : qspR x false true = (Real.sqrt (1 - x ^ 2) : ℝ) := by rfl

theorem qspR_true_false (x : ℝ) : qspR x true false = (Real.sqrt (1 - x ^ 2) : ℝ) := by rfl

theorem qspR_true_true (x : ℝ) : qspR x true true = -(x : ℂ) := by rfl

theorem qspW_eq_smul_qspR (x : ℝ) :
    qspW x = Complex.I • (qspZRot (-(Real.pi / 4)) * qspR x * qspZRot (-(Real.pi / 4))) := by
  have hexp1 : Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) *
      Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : (-(Real.pi / 4 : ℝ) : ℂ) * Complex.I + (-(Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        -((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hexp2 : Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : -((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I) +
        -((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hexp3 : Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) *
      Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp4 : Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) = 1 := by
    rw [mul_comm, hexp3]
  ext b c
  cases b <;> cases c <;>
    simp only [qspW, qspR, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_bool, qspZRot_false_false, qspZRot_true_true, qspZRot_false_true,
      qspZRot_true_false, smul_eq_mul, Complex.ofReal_neg, zero_mul, mul_zero, add_zero, zero_add]
  · calc
      (x : ℂ) = Complex.I * (-Complex.I * (x : ℂ)) := by ring_nf; rw [Complex.I_sq]; ring
      _ = Complex.I * (Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) * (x : ℂ) *
            Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I)) := by
          have h1 : -Complex.I = Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) *
              Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := hexp1.symm
          conv_lhs => rw [h1]
          ring
  · calc
      Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
        = Complex.I * (1 * (Real.sqrt (1 - x ^ 2) : ℂ)) := by ring
      _ = Complex.I * (Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) *
            (Real.sqrt (1 - x ^ 2) : ℂ) *
            Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I))) := by
          rw [← hexp3]; ring
  · calc
      Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
        = Complex.I * (1 * (Real.sqrt (1 - x ^ 2) : ℂ)) := by ring
      _ = Complex.I * (Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
            (Real.sqrt (1 - x ^ 2) : ℂ) *
            Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I)) := by
          rw [← hexp4]; ring
  · calc
      (x : ℂ) = Complex.I * (Complex.I * -(x : ℂ)) := by ring_nf; rw [Complex.I_sq]; ring
      _ = Complex.I * (Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) * -(x : ℂ) *
            Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I))) := by
          have h2 : Complex.I * -(x : ℂ) =
              (Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (-((-(Real.pi / 4 : ℝ) : ℂ) * Complex.I))) * -(x : ℂ) := by
            rw [hexp2]
          rw [h2]; ring

theorem qspW_pad_two {x : ℝ} (hx : |x| ≤ 1) :
    qspW x * qspZRot (Real.pi / 2) * qspW x * qspZRot (-(Real.pi / 2)) = 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.mp hx]
  have hsq : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    norm_cast
    exact Real.sq_sqrt h1
  have hpi : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hmpi : Complex.exp (-((Real.pi / 2 : ℝ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hpi, Complex.inv_I]
  have hmpi' : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    have : (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -((Real.pi / 2 : ℝ) * Complex.I) := by
      push_cast; ring
    rw [this, hmpi]
  have hpi' : Complex.exp (-(((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) = Complex.I := by
    have : -(((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, hpi]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspW, Matrix.of_apply, qspZRot_false_false,
      qspZRot_true_true, qspZRot_false_true, qspZRot_true_false, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, hpi, hmpi, hpi', hmpi',
      mul_zero, add_zero, zero_add]
  · ring_nf; rw [Complex.I_sq, hI4, hsq]; ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq, hI4, hsq]; ring

/-- Length-`Φ.length` QSP product in the `W`-convention:
`Z(φ₀) W(x) Z(φ₁) ... W(x) Z(φ_d)`. -/
noncomputable def qspProdW (φ₀ : ℝ) : List ℝ → ℝ → Matrix Bool Bool ℂ
  | [], _ => qspZRot φ₀
  | φ :: rest, x => qspProdW φ₀ rest x * qspW x * qspZRot φ

/-- Length-`Φ.length` QSP product in the reflection `R`-convention:
`Z(φ₀) R(x) Z(φ₁) ... R(x) Z(φ_d)`. -/
noncomputable def qspProdR (φ₀ : ℝ) : List ℝ → ℝ → Matrix Bool Bool ℂ
  | [], _ => qspZRot φ₀
  | φ :: rest, x => qspProdR φ₀ rest x * qspR x * qspZRot φ

theorem qspProdR_nil (φ₀ : ℝ) (x : ℝ) : qspProdR φ₀ [] x = qspZRot φ₀ := by rfl

theorem qspProdR_cons (φ₀ φ : ℝ) (rest : List ℝ) (x : ℝ) :
    qspProdR φ₀ (φ :: rest) x = qspProdR φ₀ rest x * qspR x * qspZRot φ := by rfl

theorem qspProdR_shift_left (γ φ₀ : ℝ) (Φ : List ℝ) (x : ℝ) :
    qspProdR (γ + φ₀) Φ x = qspZRot γ * qspProdR φ₀ Φ x := by
  induction Φ with
  | nil => simp [qspProdR, qspZRot_add]
  | cons φ rest ih =>
    simp only [qspProdR, ih, Matrix.mul_assoc]

/-- Negating all phase angles in `qspProdR` takes the entrywise complex conjugate. -/
theorem qspProdR_neg_phases (φ₀ : ℝ) (Φ : List ℝ) (x : ℝ) (b c : Bool) :
    qspProdR (-φ₀) (Φ.map Neg.neg) x b c = star (qspProdR φ₀ Φ x b c) := by
  have hZ : ∀ φ : ℝ, ∀ u v : Bool, qspZRot (-φ) u v = star (qspZRot φ u v) := by
    intro φ u v
    cases u <;> cases v <;>
      simp [qspZRot_false_false, qspZRot_true_true, qspZRot_false_true, qspZRot_true_false,
        ← Complex.exp_conj]
  have hR : ∀ u v : Bool, qspR x u v = star (qspR x u v) := by
    intro u v
    cases u <;> cases v <;> simp [qspR]
  induction Φ generalizing b c with
  | nil => exact hZ φ₀ b c
  | cons φ rest ih =>
    simp only [List.map_cons, qspProdR, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hZ φ k c]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← ih b l, ← hR l k]

/-- Exact conversion identity between `W`-convention and `R`-convention QSP products. -/
theorem qspProdW_eq_qspProdR (φ₀ : ℝ) (Φ : List ℝ) (x : ℝ) :
    qspProdW φ₀ Φ x =
      (Complex.I ^ Φ.length) •
        (qspZRot (Real.pi / 4) *
          qspProdR (φ₀ - Real.pi / 2) (Φ.map (· - Real.pi / 2)) x *
          qspZRot (Real.pi / 4)) := by
  induction Φ with
  | nil =>
    simp only [qspProdW, qspProdR, List.length_nil, pow_zero, one_smul, List.map_nil]
    rw [← qspZRot_add, ← qspZRot_add]
    congr 1
    ring
  | cons φ rest ih =>
    simp only [qspProdW, qspProdR, List.length_cons, List.map_cons, ih, qspW_eq_smul_qspR x,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    rw [mul_comm Complex.I (Complex.I ^ rest.length)]
    congr 1
    have h1 : qspZRot (Real.pi / 4) * qspZRot (-(Real.pi / 4)) = 1 := by
      rw [← qspZRot_add, add_neg_cancel, qspZRot_zero]
    have h2 : qspZRot (-(Real.pi / 4)) * qspZRot φ =
        qspZRot (φ - Real.pi / 2) * qspZRot (Real.pi / 4) := by
      rw [← qspZRot_add, ← qspZRot_add]
      congr 1
      ring
    calc
      qspZRot (Real.pi / 4) * qspProdR (φ₀ - Real.pi / 2) (rest.map (· - Real.pi / 2)) x *
          qspZRot (Real.pi / 4) *
          (qspZRot (-(Real.pi / 4)) * qspR x * qspZRot (-(Real.pi / 4))) * qspZRot φ
        = qspZRot (Real.pi / 4) * qspProdR (φ₀ - Real.pi / 2) (rest.map (· - Real.pi / 2)) x *
            (qspZRot (Real.pi / 4) * qspZRot (-(Real.pi / 4))) *
            qspR x * (qspZRot (-(Real.pi / 4)) * qspZRot φ) := by
          simp only [Matrix.mul_assoc]
      _ = qspZRot (Real.pi / 4) *
            (qspProdR (φ₀ - Real.pi / 2) (rest.map (· - Real.pi / 2)) x * qspR x *
              qspZRot (φ - Real.pi / 2)) *
            qspZRot (Real.pi / 4) := by
          rw [h1, Matrix.mul_one, h2]
          simp only [Matrix.mul_assoc]

/-- Top-left entry conversion from `W`-convention to `R`-convention with pure `Z`-phase shift. -/
theorem qspProdR_false_false_eq_qspProdW (φ₀ : ℝ) (Φ : List ℝ) (x : ℝ) :
    qspProdR (φ₀ + (Φ.length : ℝ) * (Real.pi / 2)) (Φ.map (· - Real.pi / 2)) x false false =
      qspProdW φ₀ Φ x false false := by
  have hrel := congr_fun (congr_fun (qspProdW_eq_qspProdR φ₀ Φ x) false) false
  rw [hrel]
  have hshift :
      φ₀ + (Φ.length : ℝ) * (Real.pi / 2) =
        ((Φ.length + 1 : ℕ) : ℝ) * (Real.pi / 2) + (φ₀ - Real.pi / 2) := by
    push_cast; ring
  rw [hshift, qspProdR_shift_left]
  have htop : ∀ (α β : ℝ) (M : Matrix Bool Bool ℂ),
      (qspZRot α * M * qspZRot β) false false =
        Complex.exp ((α + β : ℝ) * Complex.I) * M false false := by
    intro α β M
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspZRot_false_false, qspZRot_false_true,
      qspZRot_true_false, zero_mul, mul_zero, zero_add]
    rw [mul_assoc, mul_comm (M false false), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hleft : ∀ (γ : ℝ) (M : Matrix Bool Bool ℂ),
      (qspZRot γ * M) false false = Complex.exp (γ * Complex.I) * M false false := by
    intro γ M
    simp [Matrix.mul_apply]
  rw [hleft, Matrix.smul_apply, smul_eq_mul, htop]
  rw [← mul_assoc]
  congr 1
  have hIpow : Complex.I ^ Φ.length =
      Complex.exp (((Φ.length : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) := by
    have hI : Complex.I = Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) :=
      Complex.exp_pi_div_two_mul_I.symm
    conv_lhs => rw [hI]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  rw [hIpow, ← Complex.exp_add]
  congr 1
  push_cast; ring

end QSPMatrices

section QSPExistence

/-- Definite parity predicate for polynomials: every nonzero coefficient has index `≡ d (mod 2)`. -/
def HasParity {R : Type*} [Semiring R] (d : ℕ) (P : Polynomial R) : Prop :=
  ∀ k, P.coeff k ≠ 0 → k % 2 = d % 2

theorem hasParity_iff {R : Type*} [Semiring R] (d : ℕ) (P : Polynomial R) :
    HasParity d P ↔ ∀ k, P.coeff k ≠ 0 → k % 2 = d % 2 := by
  rfl

/-- Conjugate polynomial `P*(X)` obtained by conjugating every coefficient of `P`. -/
noncomputable def polyConj (P : Polynomial ℂ) : Polynomial ℂ :=
  P.map (starRingEnd ℂ)

@[simp]
theorem eval_polyConj_ofReal (P : Polynomial ℂ) (x : ℝ) :
    (polyConj P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [polyConj, Polynomial.map_add, Polynomial.eval_add, star_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | monomial n a => simp [polyConj, Polynomial.map_monomial]

@[simp]
theorem natDegree_polyConj (P : Polynomial ℂ) : (polyConj P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P

@[simp]
theorem coeff_polyConj (P : Polynomial ℂ) (k : ℕ) :
    (polyConj P).coeff k = star (P.coeff k) := by
  simp [polyConj, Polynomial.coeff_map]

/-- The `2 × 2` QSP target matrix `[[P(x), i Q(x) √(1-x²)], [i Q*(x) √(1-x²), P*(x)]]`. -/
noncomputable def qspMat (P Q : Polynomial ℂ) (x : ℝ) : Matrix Bool Bool ℂ :=
  let r : ℂ := Complex.I * (Real.sqrt (1 - x ^ 2) : ℝ)
  Matrix.of fun b c ↦
    match b, c with
    | false, false => P.eval (x : ℂ)
    | false, true  => Q.eval (x : ℂ) * r
    | true,  false => (polyConj Q).eval (x : ℂ) * r
    | true,  true  => (polyConj P).eval (x : ℂ)

private theorem poly_eq_zero_of_eval_Icc {P : Polynomial ℂ}
    (h : ∀ x : ℝ, |x| ≤ 1 → P.eval (x : ℂ) = 0) : P = 0 := by
  by_contra hne
  have hsub : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1) ⊆ P.roots.toFinset := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact h x (abs_le.mpr hx)
  have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  exact hinf ((Finset.finite_toSet _).subset hsub)

/-- Complex QSP layer-stripping theorem (Gilyén et al. 2019 Theorem 3):
given `(P, Q)` of degrees `≤ d` and `< d` with alternating parities and
`‖P(x)‖² + (1 - x²) ‖Q(x)‖² = 1` on `[-1, 1]`, there exist `φ₀ : ℝ` and `Φ : List ℝ` of length `d`
such that `qspProdW φ₀ Φ x = qspMat P Q x` for all `|x| ≤ 1`. -/
theorem exists_qsp_phases_complex :
    ∀ (d : ℕ) (P Q : Polynomial ℂ),
      P.natDegree ≤ d →
      (d = 0 → Q = 0) →
      (0 < d → Q.natDegree ≤ d - 1) →
      HasParity d P →
      (0 < d → HasParity (d - 1) Q) →
      (∀ x : ℝ, |x| ≤ 1 → ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) →
      ∃ (φ₀ : ℝ) (Φ : List ℝ), Φ.length = d ∧
        ∀ x : ℝ, |x| ≤ 1 → qspProdW φ₀ Φ x = qspMat P Q x := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P Q hPdeg hQ0 hQdeg hPpar hQpar hnorm
    by_cases hd0 : d = 0
    · subst hd0
      have hQe : Q = 0 := hQ0 rfl
      set c0 : ℂ := P.coeff 0
      have hPe : P = C c0 := Polynomial.eq_C_of_natDegree_le_zero hPdeg
      have hc1 : ‖c0‖ = 1 := by
        have h0 := hnorm 0 (by norm_num)
        simp only [hQe, hPe, Polynomial.eval_C, Polynomial.eval_zero, norm_zero, sq, mul_zero,
          add_zero] at h0
        nlinarith [norm_nonneg c0]
      refine ⟨Complex.arg c0, [], rfl, fun x _ ↦ ?_⟩
      have hexp : Complex.exp ((Complex.arg c0 : ℂ) * Complex.I) = c0 := by
        have h := Complex.norm_mul_exp_arg_mul_I c0
        rw [hc1, Complex.ofReal_one, one_mul] at h
        exact h
      have hexpNeg : Complex.exp (-((Complex.arg c0 : ℂ) * Complex.I)) = star c0 := by
        conv_rhs => rw [← hexp]
        rw [Complex.star_def, ← Complex.exp_conj]
        simp
      ext b c
      cases b <;> cases c <;>
        simp [qspProdW, qspMat, hPe, hQe, hexp, hexpNeg, polyConj]
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hpolyId : P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q) = 1 := by
      apply sub_eq_zero.mp
      apply poly_eq_zero_of_eval_Icc
      intro x hx
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, eval_polyConj_ofReal]
      have hPsq : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = ((‖P.eval (x : ℂ)‖ : ℂ) ^ 2) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hQsq : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = ((‖Q.eval (x : ℂ)‖ : ℂ) ^ 2) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [hPsq, hQsq]
      have hn : (((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
        exact_mod_cast hnorm x hx
      push_cast at hn
      linear_combination hn
    have htop_eq : ‖P.coeff d‖ = ‖Q.coeff (d - 1)‖ := by
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (2 * d)) hpolyId
      have h1 : (1 : Polynomial ℂ).coeff (2 * d) = 0 := by
        rw [Polynomial.coeff_one]; simp [show 2 * d ≠ 0 by omega]
      have hPprod : (P * polyConj P).coeff (2 * d) = P.coeff d * star (P.coeff d) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
        · simp
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : d < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg ha), zero_mul]
          · have hb : d < ab.2 := by
              by_contra hble
              apply hne
              ext <;> simp <;> omega
            rw [coeff_polyConj,
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hb), star_zero,
              mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_antidiagonal.mpr (by omega))).elim
      have hQprod : ((1 - X ^ 2) * (Q * polyConj Q)).coeff (2 * d) =
          -(Q.coeff (d - 1) * star (Q.coeff (d - 1))) := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub]
        have hQdeg2 : (Q * polyConj Q).natDegree ≤ 2 * (d - 1) := by
          calc
            (Q * polyConj Q).natDegree ≤ Q.natDegree + (polyConj Q).natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ (d - 1) + (d - 1) := by
                rw [natDegree_polyConj]
                exact add_le_add (hQdeg hdpos) (hQdeg hdpos)
            _ = 2 * (d - 1) := by omega
        have hfirst : (Q * polyConj Q).coeff (2 * d) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hsec : (X ^ 2 * (Q * polyConj Q)).coeff (2 * d) =
            (Q * polyConj Q).coeff (2 * (d - 1)) := by
          rw [Polynomial.coeff_X_pow_mul']
          have hge : 2 ≤ 2 * d := by omega
          have hsub : 2 * d - 2 = 2 * (d - 1) := by omega
          simp [hge, hsub]
        rw [hfirst, hsec, zero_sub]
        congr 1
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, d - 1)]
        · simp
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : d - 1 < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQdeg hdpos) ha),
              zero_mul]
          · have hb : d - 1 < ab.2 := by
              by_contra hble
              apply hne
              ext <;> simp <;> omega
            rw [coeff_polyConj,
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQdeg hdpos) hb),
              star_zero, mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_antidiagonal.mpr (by omega))).elim
      rw [Polynomial.coeff_add, hPprod, hQprod, h1] at hc
      have hPsq : P.coeff d * star (P.coeff d) = ((‖P.coeff d‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hQsq : Q.coeff (d - 1) * star (Q.coeff (d - 1)) =
          ((‖Q.coeff (d - 1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hPsq, hQsq] at hc
      have hreal : ‖P.coeff d‖ ^ 2 = ‖Q.coeff (d - 1)‖ ^ 2 := by
        have := congrArg Complex.re hc
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at this
        linarith
      nlinarith [norm_nonneg (P.coeff d), norm_nonneg (Q.coeff (d - 1))]
    by_cases hpd : P.coeff d = 0
    · have hqd : Q.coeff (d - 1) = 0 := by
        rw [hpd, norm_zero] at htop_eq
        exact norm_eq_zero.mp htop_eq.symm
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        subst hd1
        have hPzero : P = 0 := by
          ext k
          by_cases hk : k = 1
          · subst hk; exact hpd
          · by_cases hk0 : k = 0
            · subst hk0
              by_contra h0
              have := hPpar 0 h0
              omega
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQzero : Q = 0 := by
          have := Polynomial.eq_C_of_natDegree_le_zero (hQdeg zero_lt_one)
          rw [this, show Q.coeff 0 = 0 from hqd, map_zero]
        have hcontra := hnorm 0 (by norm_num)
        simp [hPzero, hQzero] at hcontra
      have hPdeg' : P.natDegree ≤ d - 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        by_cases hkd : k = d
        · subst hkd; exact hpd
        · by_cases hkd1 : k = d - 1
          · subst hkd1
            by_contra hne
            have := hPpar (d - 1) hne
            omega
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ0' : d - 2 = 0 → Q = 0 := by
        intro h20
        have hd2eq : d = 2 := by omega
        subst hd2eq
        ext k
        by_cases hk1 : k = 1
        · subst hk1; exact hqd
        · by_cases hk0 : k = 0
          · subst hk0
            by_contra hne
            have := hQpar (by omega) 0 hne
            omega
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg (by omega); omega)
      have hQdeg' : 0 < d - 2 → Q.natDegree ≤ d - 2 - 1 := by
        intro hgt
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        by_cases hk1 : k = d - 1
        · subst hk1; exact hqd
        · by_cases hk2 : k = d - 2
          · subst hk2
            by_contra hne
            have := hQpar hdpos (d - 2) hne
            omega
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg hdpos; omega)
      have hPpar' : HasParity (d - 2) P := fun k hk ↦ by
        have := hPpar k hk; omega
      have hQpar' : 0 < d - 2 → HasParity (d - 2 - 1) Q := fun _ k hk ↦ by
        have := hQpar hdpos k hk; omega
      rcases ih (d - 2) (by omega) P Q hPdeg' hQ0' hQdeg' hPpar' hQpar' hnorm with
        ⟨φ₀, Φ', hlen', hΦ'⟩
      refine ⟨φ₀, (-(Real.pi / 2)) :: (Real.pi / 2) :: Φ', by simp [hlen']; omega, fun x hx ↦ ?_⟩
      simp only [qspProdW, hΦ' x hx, Matrix.mul_assoc]
      calc
        qspMat P Q x * (qspW x * (qspZRot (Real.pi / 2) * (qspW x * qspZRot (-(Real.pi / 2)))))
          = qspMat P Q x *
              (qspW x * qspZRot (Real.pi / 2) * qspW x * qspZRot (-(Real.pi / 2))) := by
            simp only [Matrix.mul_assoc]
        _ = qspMat P Q x := by rw [qspW_pad_two hx, Matrix.mul_one]
    have hqd : Q.coeff (d - 1) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at htop_eq
      exact hpd (norm_eq_zero.mp htop_eq)
    let ratio : ℂ := P.coeff d / Q.coeff (d - 1)
    have hratio_norm : ‖ratio‖ = 1 := by
      rw [norm_div, htop_eq, div_self (norm_ne_zero_iff.mpr hqd)]
    let φ : ℝ := Complex.arg ratio / 2
    have hexp2φ : Complex.exp ((2 * φ : ℝ) * Complex.I) = ratio := by
      have h2φ : 2 * φ = Complex.arg ratio := mul_div_cancel₀ _ two_ne_zero
      rw [h2φ]
      have h := Complex.norm_mul_exp_arg_mul_I ratio
      rw [hratio_norm, Complex.ofReal_one, one_mul] at h
      exact h
    let ePos : ℂ := Complex.exp (φ * Complex.I)
    let eNeg : ℂ := Complex.exp (-(φ * Complex.I))
    have hePosNeg : ePos * eNeg = 1 := by
      simp [ePos, eNeg, ← Complex.exp_add]
    have heKill : eNeg * P.coeff d - ePos * Q.coeff (d - 1) = 0 := by
      have hdiv : ePos / eNeg = ratio := by
        rw [← hexp2φ]
        simp only [ePos, eNeg, ← Complex.exp_sub]
        congr 1; push_cast; ring
      have hmul : ePos * Q.coeff (d - 1) = eNeg * P.coeff d := by
        have heNeg0 : eNeg ≠ 0 := Complex.exp_ne_zero _
        have h1 : ePos = ratio * eNeg := (div_eq_iff heNeg0).mp hdiv
        rw [h1, mul_comm ratio eNeg, mul_assoc]
        simp [ratio, div_mul_cancel₀ _ hqd]
      linear_combination -hmul
    let P' : Polynomial ℂ := C eNeg * X * P + C ePos * (1 - X ^ 2) * Q
    let Q' : Polynomial ℂ := C ePos * X * Q - C eNeg * P
    have hP'_coeff : ∀ k, P'.coeff k =
        (if k = 0 then 0 else eNeg * P.coeff (k - 1)) +
        ePos * Q.coeff k - (if k < 2 then 0 else ePos * Q.coeff (k - 2)) := by
      intro k
      simp only [P', Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul,
        Polynomial.coeff_sub]
      have hX : (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
        cases k with
        | zero => simp
        | succ k => simp
      have hX2 : (X ^ 2 * Q).coeff k = if k < 2 then 0 else Q.coeff (k - 2) := by
        rw [Polynomial.coeff_X_pow_mul']
        by_cases h2 : 2 ≤ k
        · have : ¬ k < 2 := by omega
          simp [h2, this]
        · have : k < 2 := by omega
          simp [h2, this]
      rw [hX, hX2]
      split_ifs <;> ring
    have hQ'_coeff : ∀ k, Q'.coeff k =
        (if k = 0 then 0 else ePos * Q.coeff (k - 1)) - eNeg * P.coeff k := by
      intro k
      simp only [Q', Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp
    have hP'_par : HasParity (d - 1) P' := by
      intro k hk
      rw [hP'_coeff] at hk
      by_contra hpar
      apply hk
      have h1 : (if k = 0 then 0 else eNeg * P.coeff (k - 1)) = 0 := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ite_false]
          have : P.coeff (k - 1) = 0 := by
            by_contra hne
            have := hPpar (k - 1) hne
            omega
          simp [this]
      have h2 : Q.coeff k = 0 := by
        by_contra hne
        have := hQpar hdpos k hne
        omega
      have h3 : (if k < 2 then 0 else ePos * Q.coeff (k - 2)) = 0 := by
        by_cases hk2 : k < 2
        · simp [hk2]
        · simp only [hk2, ite_false]
          have : Q.coeff (k - 2) = 0 := by
            by_contra hne
            have := hQpar hdpos (k - 2) hne
            omega
          simp [this]
      rw [h1, h2, h3]
      ring
    have hP'_deg : P'.natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hkd : k = d
      · by_contra hne
        rw [hkd] at hne
        have := hP'_par d hne
        omega
      · by_cases hkd1 : k = d + 1
        · subst hkd1
          rw [hP'_coeff]
          have h1 : d + 1 ≠ 0 := by omega
          have h2 : ¬ d + 1 < 2 := by omega
          have hQ0' : Q.coeff (d + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg hdpos; omega)
          simp only [h1, h2, ite_false, hQ0', mul_zero, add_zero, Nat.add_sub_cancel]
          have hsub : d + 1 - 2 = d - 1 := by omega
          rw [hsub]
          exact heKill
        · rw [hP'_coeff]
          have hkgt : d + 1 < k := by omega
          have h1 : k ≠ 0 := by omega
          have h2 : ¬ k < 2 := by omega
          have hP0' : P.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQ1' : Q.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg hdpos; omega)
          have hQ2' : Q.coeff (k - 2) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg hdpos; omega)
          simp [h1, h2, hP0', hQ1', hQ2']
    have hQ'_zero_of_d1 : d - 1 = 0 → Q' = 0 := by
      intro hd1
      have hdEq : d = 1 := by omega
      subst hdEq
      ext k
      rw [hQ'_coeff]
      by_cases hk0 : k = 0
      · subst hk0
        have hP0 : P.coeff 0 = 0 := by
          by_contra hne
          have := hPpar 0 hne
          omega
        simp [hP0]
      · by_cases hk1 : k = 1
        · subst hk1
          simp only [one_ne_zero, ite_false, Nat.sub_self, Polynomial.coeff_zero]
          have h0 : eNeg * P.coeff 1 - ePos * Q.coeff 0 = 0 := heKill
          linear_combination -h0
        · have hQ0' : Q.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg zero_lt_one; omega)
          have hP0' : P.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hk0, hQ0', hP0']
    have hQ'_par : 0 < d - 1 → HasParity (d - 1 - 1) Q' := by
      intro hgt k hk
      rw [hQ'_coeff] at hk
      by_contra hpar
      apply hk
      have h1 : (if k = 0 then 0 else ePos * Q.coeff (k - 1)) = 0 := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ite_false]
          have : Q.coeff (k - 1) = 0 := by
            by_contra hne
            have := hQpar hdpos (k - 1) hne
            omega
          simp [this]
      have h2 : P.coeff k = 0 := by
        by_contra hne
        have := hPpar k hne
        omega
      rw [h1, h2]
      ring
    have hQ'_deg : 0 < d - 1 → Q'.natDegree ≤ d - 1 - 1 := by
      intro hgt
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hkd1 : k = d - 1
      · subst hkd1
        by_contra hne
        have := hQ'_par hgt (d - 1) hne
        omega
      · by_cases hkd : k = d
        · subst hkd
          rw [hQ'_coeff]
          simp only [hd0, ite_false]
          linear_combination -heKill
        · rw [hQ'_coeff]
          have hkgt : d < k := by omega
          have h1 : k ≠ 0 := by omega
          have hQ0' : Q.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg hdpos; omega)
          have hP0' : P.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h1, hQ0', hP0']
    have hstep : ∀ x : ℝ, |x| ≤ 1 → qspMat P' Q' x * qspW x * qspZRot φ = qspMat P Q x := by
      intro x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.mp hx]
      have hsq : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
        norm_cast; exact Real.sq_sqrt h1x
      have hconjPos : star ePos = eNeg := by
        simp only [ePos, eNeg, Complex.star_def, ← Complex.exp_conj]; simp
      have hconjNeg : star eNeg = ePos := by
        simp only [ePos, eNeg, Complex.star_def, ← Complex.exp_conj]; simp
      have hP'x : P'.eval (x : ℂ) =
          eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
        simp [P']
      have hQ'x : Q'.eval (x : ℂ) =
          ePos * (x : ℂ) * Q.eval (x : ℂ) - eNeg * P.eval (x : ℂ) := by
        simp [Q']
      have hxstar : star (x : ℂ) = (x : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hP'cx : (polyConj P').eval (x : ℂ) =
          ePos * (x : ℂ) * (polyConj P).eval (x : ℂ) +
            eNeg * (1 - (x : ℂ) ^ 2) * (polyConj Q).eval (x : ℂ) := by
        rw [eval_polyConj_ofReal, hP'x]
        simp only [star_add, star_mul', star_sub, star_one, star_pow, hxstar, hconjPos, hconjNeg,
          ← eval_polyConj_ofReal]
      have hQ'cx : (polyConj Q').eval (x : ℂ) =
          eNeg * (x : ℂ) * (polyConj Q).eval (x : ℂ) - ePos * (polyConj P).eval (x : ℂ) := by
        rw [eval_polyConj_ofReal, hQ'x]
        simp only [star_sub, star_mul', hxstar, hconjPos, hconjNeg, ← eval_polyConj_ofReal]
      ext b c
      cases b <;> cases c <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, qspMat, qspW, Matrix.of_apply,
          qspZRot_false_false, qspZRot_true_true, qspZRot_false_true, qspZRot_true_false,
          mul_zero, add_zero, zero_add, hP'x, hQ'x, hP'cx, hQ'cx]
      · change (_ * ePos) = P.eval (x : ℂ)
        ring_nf
        rw [Complex.I_sq, hsq]
        linear_combination (P.eval (x : ℂ)) * hePosNeg
      · change (_ * eNeg) = Q.eval (x : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))
        linear_combination
          (Q.eval (x : ℂ) * Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) * hePosNeg
      · change (_ * ePos) = (polyConj Q).eval (x : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))
        linear_combination
          ((polyConj Q).eval (x : ℂ) * Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) * hePosNeg
      · change (_ * eNeg) = (polyConj P).eval (x : ℂ)
        ring_nf
        rw [Complex.I_sq, hsq]
        linear_combination ((polyConj P).eval (x : ℂ)) * hePosNeg
    have hnorm' : ∀ x : ℝ, |x| ≤ 1 →
        ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 = 1 := by
      intro x hx
      have hconjPos : star ePos = eNeg := by
        simp only [ePos, eNeg, Complex.star_def, ← Complex.exp_conj]; simp
      have hconjNeg : star eNeg = ePos := by
        simp only [ePos, eNeg, Complex.star_def, ← Complex.exp_conj]; simp
      have hxstar : star (x : ℂ) = (x : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hP'x : P'.eval (x : ℂ) =
          eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
        simp [P']
      have hQ'x : Q'.eval (x : ℂ) =
          ePos * (x : ℂ) * Q.eval (x : ℂ) - eNeg * P.eval (x : ℂ) := by
        simp [Q']
      have hC : ((‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have h1 : ((‖P'.eval (x : ℂ)‖ : ℂ) ^ 2) =
            P'.eval (x : ℂ) * star (P'.eval (x : ℂ)) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h2 : ((‖Q'.eval (x : ℂ)‖ : ℂ) ^ 2) =
            Q'.eval (x : ℂ) * star (Q'.eval (x : ℂ)) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h3 : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = ((‖P.eval (x : ℂ)‖ : ℂ) ^ 2) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h4 : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = ((‖Q.eval (x : ℂ)‖ : ℂ) ^ 2) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        push_cast
        rw [h1, h2, hP'x, hQ'x]
        simp only [star_add, star_sub, star_mul', star_one, star_pow, hxstar, hconjPos, hconjNeg]
        have hn : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
          exact_mod_cast hnorm x hx
        push_cast at hn
        rw [← h3, ← h4] at hn
        linear_combination
          (P.eval (x : ℂ) * star (P.eval (x : ℂ)) +
            (1 - (x : ℂ) ^ 2) * (Q.eval (x : ℂ) * star (Q.eval (x : ℂ)))) * hePosNeg + hn
      exact_mod_cast hC
    rcases ih (d - 1) (by omega) P' Q' hP'_deg hQ'_zero_of_d1 hQ'_deg hP'_par hQ'_par hnorm' with
      ⟨φ₀, Φ', hlen', hΦ'⟩
    refine ⟨φ₀, φ :: Φ', by simp [hlen']; omega, fun x hx ↦ ?_⟩
    simp only [qspProdW, hΦ' x hx, hstep x hx]

private theorem hasParity_chebyshev_T (n : ℕ) : HasParity n (Chebyshev.T ℝ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      intro k hk
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, Polynomial.Chebyshev.T_zero] at hk
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · exact (hk (by simp [Polynomial.coeff_one, hk0])).elim
    | 1 =>
      intro k hk
      rw [show ((1 : ℕ) : ℤ) = 1 by rfl, Polynomial.Chebyshev.T_one] at hk
      by_cases hk1 : k = 1
      · subst hk1; rfl
      · exact (hk (by simp [Polynomial.coeff_X, Ne.symm hk1])).elim
    | m + 2 =>
      intro k hk
      have hrec : Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (m : ℤ) := by
        have := Polynomial.Chebyshev.T_add_two (R := ℝ) (m : ℤ)
        push_cast at this ⊢
        exact this
      rw [hrec, Polynomial.coeff_sub] at hk
      by_cases h1 : (2 * X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).coeff k ≠ 0
      · rw [show (2 : Polynomial ℝ) * X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) =
            C (2 : ℝ) * (X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)) by
              rw [map_ofNat, mul_assoc]] at h1
        rw [Polynomial.coeff_C_mul] at h1
        have hX := right_ne_zero_of_mul h1
        cases k with
        | zero => simp at hX
        | succ k' =>
          rw [Polynomial.coeff_X_mul] at hX
          have hp := ih (m + 1) (by omega) k' hX
          omega
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hk
        have hp := ih m (by omega) k hk
        omega

private theorem hasParity_chebyshev_U (n : ℕ) : HasParity n (Chebyshev.U ℝ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      intro k hk
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, Polynomial.Chebyshev.U_zero] at hk
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · exact (hk (by simp [Polynomial.coeff_one, hk0])).elim
    | 1 =>
      intro k hk
      rw [show ((1 : ℕ) : ℤ) = 1 by rfl, Polynomial.Chebyshev.U_one] at hk
      by_cases hk1 : k = 1
      · subst hk1; rfl
      · rw [show (2 : Polynomial ℝ) * X = C (2 : ℝ) * X by rw [map_ofNat], Polynomial.coeff_C_mul,
          Polynomial.coeff_X] at hk
        exact (hk (by simp [Ne.symm hk1])).elim
    | m + 2 =>
      intro k hk
      have hrec : Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) - Chebyshev.U ℝ (m : ℤ) := by
        have := Polynomial.Chebyshev.U_add_two (R := ℝ) (m : ℤ)
        push_cast at this ⊢
        exact this
      rw [hrec, Polynomial.coeff_sub] at hk
      by_cases h1 : (2 * X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).coeff k ≠ 0
      · rw [show (2 : Polynomial ℝ) * X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) =
            C (2 : ℝ) * (X * Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)) by
              rw [map_ofNat, mul_assoc]] at h1
        rw [Polynomial.coeff_C_mul] at h1
        have hX := right_ne_zero_of_mul h1
        cases k with
        | zero => simp at hX
        | succ k' =>
          rw [Polynomial.coeff_X_mul] at hX
          have hp := ih (m + 1) (by omega) k' hX
          omega
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hk
        have hp := ih m (by omega) k hk
        omega

private theorem natDegree_chebyshev_U_le (n : ℕ) : (Chebyshev.U ℝ (n : ℤ)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      rw [show (1 : ℕ) = (1 : ℤ) by rfl, Polynomial.Chebyshev.U_one]
      exact Polynomial.natDegree_le_iff_degree_le.mpr (by compute_degree!)
    | n + 2 =>
      have hrec : Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) - Chebyshev.U ℝ (n : ℤ) := by
        have := Polynomial.Chebyshev.U_add_two (R := ℝ) (n : ℤ)
        push_cast at this ⊢
        exact this
      rw [hrec]
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ ((ih n (by omega)).trans (by omega)))
      calc
        (2 * X * Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).natDegree
          ≤ (2 * X : Polynomial ℝ).natDegree + (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + (n + 1) := add_le_add (by compute_degree!) (ih (n + 1) (by omega))
        _ = n + 2 := by omega

/-- Existence of a complementary QSP polynomial pair `(P_ℂ, Q)` for any bounded definite-parity
real polynomial `P` on `[-1, 1]` (Gilyén et al. 2019 Theorem 4 / Corollary 10). -/
theorem exists_qsp_complement {d : ℕ} (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ d) (hpar : HasParity d P)
    (hbdd : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    ∃ (Pc Q : Polynomial ℂ),
      Pc.natDegree ≤ d ∧
      (d = 0 → Q = 0) ∧
      (0 < d → Q.natDegree ≤ d - 1) ∧
      HasParity d Pc ∧
      (0 < d → HasParity (d - 1) Q) ∧
      (∀ x : ℝ, (Pc.eval (x : ℂ)).re = P.eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 →
        ‖Pc.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) := by
  let A : Polynomial ℝ :=
    ∑ j ∈ Finset.range (d + 1),
      if j % 2 = d % 2 then
        C (P.coeff j * (2 : ℝ)⁻¹ ^ j) * X ^ ((d - j) / 2) * (X + 1) ^ j
      else 0
  have hA_deg : A.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hjm
    · calc
        (C (P.coeff j * (2 : ℝ)⁻¹ ^ j) * X ^ ((d - j) / 2) * (X + 1) ^ j).natDegree
          ≤ (C (P.coeff j * (2 : ℝ)⁻¹ ^ j) * X ^ ((d - j) / 2)).natDegree +
              ((X + 1 : Polynomial ℝ) ^ j).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((C (P.coeff j * (2 : ℝ)⁻¹ ^ j)).natDegree +
              (X ^ ((d - j) / 2) : Polynomial ℝ).natDegree) +
              j * (X + 1 : Polynomial ℝ).natDegree :=
            add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
        _ ≤ (0 + (d - j) / 2) + j * 1 := by
            gcongr
            · exact (Polynomial.natDegree_C _).le
            · exact Polynomial.natDegree_X_pow_le _
            · compute_degree!
        _ ≤ d := by omega
    · simp
  have hA_eval : ∀ θ : ℝ,
      (A.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * θ * Complex.I)) =
        Complex.exp ((d : ℂ) * (θ * Complex.I)) * ((P.eval (Real.cos θ) : ℝ) : ℂ) := by
    intro θ
    change (Polynomial.evalRingHom (Complex.exp (2 * θ * Complex.I)))
      (A.map (algebraMap ℝ ℂ)) = _
    simp only [A, Polynomial.map_sum, map_sum, Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hjm
    · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
      have hcos : Complex.exp (2 * θ * Complex.I) + 1 =
          2 * Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]
        have h1 : Complex.exp (2 * θ * Complex.I) =
            Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [h1]
        have : Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) + 1 =
            Complex.exp (θ * Complex.I) *
              (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) := by
          rw [mul_add, h2]
        rw [this]
        have hnegI : -(↑θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := neg_mul _ _
        rw [hnegI]
        ring
      rw [hcos, mul_pow, mul_pow]
      have hexp :
          Complex.exp (2 * θ * Complex.I) ^ ((d - j) / 2) *
              Complex.exp (θ * Complex.I) ^ j =
            Complex.exp ((d : ℂ) * (θ * Complex.I)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hcast : (((d - j) / 2 : ℕ) : ℂ) * 2 = ((d - j : ℕ) : ℂ) := by
          exact_mod_cast (by omega : ((d - j) / 2) * 2 = d - j)
        have hsub : ((d - j : ℕ) : ℂ) + (j : ℂ) = (d : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel hjd
        calc
          (((d - j) / 2 : ℕ) : ℂ) * (2 * ↑θ * Complex.I) + (j : ℂ) * (↑θ * Complex.I)
            = ((((d - j) / 2 : ℕ) : ℂ) * 2 + (j : ℂ)) * (↑θ * Complex.I) := by ring
          _ = (d : ℂ) * (↑θ * Complex.I) := by rw [hcast, hsub]
      calc
        ((P.coeff j : ℂ) * ((2 : ℂ)⁻¹) ^ j) * Complex.exp (2 * ↑θ * Complex.I) ^ ((d - j) / 2) *
            ((2 : ℂ) ^ j * Complex.exp (↑θ * Complex.I) ^ j * (Real.cos θ : ℂ) ^ j)
          = (P.coeff j : ℂ) * ((2 : ℂ)⁻¹ * 2) ^ j *
              (Complex.exp (2 * ↑θ * Complex.I) ^ ((d - j) / 2) *
                Complex.exp (↑θ * Complex.I) ^ j) *
              (Real.cos θ : ℂ) ^ j := by rw [mul_pow]; ring
        _ = Complex.exp ((d : ℂ) * (↑θ * Complex.I)) *
              ((P.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j) := by
            rw [inv_mul_cancel₀ two_ne_zero, one_pow, mul_one, hexp]; ring
    · have h0 : P.coeff j = 0 := by
        by_contra hne
        exact hjm (hpar j hne)
      simp [h0]
  let H : Polynomial ℝ := X ^ d - A ^ 2
  have hH_deg : H.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_X_pow_le d).trans (by omega)
    · calc
        (A ^ 2).natDegree ≤ 2 * A.natDegree := Polynomial.natDegree_pow_le
        _ ≤ 2 * d := by omega
  have hH_pos : ∀ φ : ℝ, ∃ v : ℝ, 0 ≤ v ∧
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (φ * Complex.I)) =
        Complex.exp ((d : ℂ) * (φ * Complex.I)) * (v : ℂ) := by
    intro φ
    refine ⟨1 - (P.eval (Real.cos (φ / 2))) ^ 2, ?_, ?_⟩
    · have hb := hbdd (Real.cos (φ / 2)) (Real.abs_cos_le_one _)
      nlinarith [abs_le.mp hb]
    · have h2 : (2 : ℂ) * ((φ / 2 : ℝ) : ℂ) * Complex.I = (φ : ℂ) * Complex.I := by
        push_cast; ring
      have hAφ := hA_eval (φ / 2)
      rw [h2] at hAφ
      simp only [H, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hAφ, mul_pow]
      have hpow : (Complex.exp (↑φ * Complex.I)) ^ d =
          Complex.exp ((d : ℂ) * (↑φ * Complex.I)) := (Complex.exp_nat_mul _ d).symm
      have hpow2 : (Complex.exp ((d : ℂ) * (((φ / 2 : ℝ) : ℂ) * Complex.I))) ^ 2 =
          Complex.exp ((d : ℂ) * (↑φ * Complex.I)) := by
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hpow, hpow2]
      push_cast; ring
  rcases fejer_riesz_real H hH_deg hH_pos with ⟨B, hBdeg, hB⟩
  let R : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), C (B.coeff k) * Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))
  let Qr : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1),
      let m : ℤ := (2 * k : ℤ) - (d : ℤ)
      if m = 0 then 0
      else if 0 < m then C (B.coeff k) * Chebyshev.U ℝ (m - 1)
      else -C (B.coeff k) * Chebyshev.U ℝ ((-m) - 1)
  have hR_deg : R.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      (C (B.coeff k) * Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).natDegree
        ≤ (C (B.coeff k)).natDegree + (Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).natDegree := by simp
      _ ≤ ((2 * k : ℤ) - (d : ℤ)).natAbs := by
          rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.Chebyshev.degree_T]
      _ ≤ d := by omega
  have hR_par : HasParity d R := by
    intro j hj
    have hcoeff_R : R.coeff j =
        ∑ k ∈ Finset.range (d + 1),
          (C (B.coeff k) * Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).coeff j := by
      change (Polynomial.lcoeff ℝ j) R = _
      simp only [R, map_sum, Polynomial.lcoeff_apply]
    rw [hcoeff_R] at hj
    have ⟨k, hk, hkj⟩ : ∃ k ∈ Finset.range (d + 1),
        (C (B.coeff k) * Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hj (Finset.sum_eq_zero hall)
    rw [Polynomial.coeff_C_mul] at hkj
    have hTne : (Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).coeff j ≠ 0 :=
      right_ne_zero_of_mul hkj
    have hTabs : Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ)) =
        Chebyshev.T ℝ ((((2 * k : ℤ) - (d : ℤ)).natAbs : ℕ) : ℤ) := by
      rcases Int.natAbs_eq ((2 * k : ℤ) - (d : ℤ)) with hpos | hneg
      · conv_lhs => rw [hpos]
      · conv_lhs => rw [hneg, Polynomial.Chebyshev.T_neg]
    rw [hTabs] at hTne
    have hp := hasParity_chebyshev_T ((2 * k : ℤ) - (d : ℤ)).natAbs j hTne
    omega
  have hQr_zero : d = 0 → Qr = 0 := by
    intro hd0
    subst hd0
    simp [Qr]
  have hQr_deg : 0 < d → Qr.natDegree ≤ d - 1 := by
    intro hdpos
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only
    split_ifs with h1 h2
    · simp
    · have hnat : ((2 * k : ℤ) - (d : ℤ)) - 1 = (((2 * k - d - 1 : ℕ) : ℤ)) := by omega
      rw [hnat]
      calc
        (C (B.coeff k) * Chebyshev.U ℝ ((2 * k - d - 1 : ℕ) : ℤ)).natDegree
          ≤ (C (B.coeff k)).natDegree +
              (Chebyshev.U ℝ ((2 * k - d - 1 : ℕ) : ℤ)).natDegree := Polynomial.natDegree_mul_le
        _ = (Chebyshev.U ℝ ((2 * k - d - 1 : ℕ) : ℤ)).natDegree := by
            rw [Polynomial.natDegree_C, zero_add]
        _ ≤ 2 * k - d - 1 := natDegree_chebyshev_U_le (2 * k - d - 1)
        _ ≤ d - 1 := by omega
    · have hnat : (-((2 * k : ℤ) - (d : ℤ))) - 1 = (((d - 2 * k - 1 : ℕ) : ℤ)) := by omega
      rw [hnat]
      calc
        (-C (B.coeff k) * Chebyshev.U ℝ ((d - 2 * k - 1 : ℕ) : ℤ)).natDegree
          ≤ (-C (B.coeff k)).natDegree +
              (Chebyshev.U ℝ ((d - 2 * k - 1 : ℕ) : ℤ)).natDegree := Polynomial.natDegree_mul_le
        _ = (Chebyshev.U ℝ ((d - 2 * k - 1 : ℕ) : ℤ)).natDegree := by
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, zero_add]
        _ ≤ d - 2 * k - 1 := natDegree_chebyshev_U_le (d - 2 * k - 1)
        _ ≤ d - 1 := by omega
  have hQr_par : 0 < d → HasParity (d - 1) Qr := by
    intro hdpos j hj
    have hcoeff_Q : Qr.coeff j =
        ∑ k ∈ Finset.range (d + 1),
          (if ((2 * k : ℤ) - (d : ℤ)) = 0 then (0 : Polynomial ℝ)
           else if 0 < ((2 * k : ℤ) - (d : ℤ)) then
             C (B.coeff k) * Chebyshev.U ℝ (((2 * k : ℤ) - (d : ℤ)) - 1)
           else -C (B.coeff k) * Chebyshev.U ℝ (-((2 * k : ℤ) - (d : ℤ)) - 1)).coeff j := by
      change (Polynomial.lcoeff ℝ j) Qr = _
      simp only [Qr, map_sum, Polynomial.lcoeff_apply]
    rw [hcoeff_Q] at hj
    have ⟨k, hk, hkj⟩ : ∃ k ∈ Finset.range (d + 1),
        (if ((2 * k : ℤ) - (d : ℤ)) = 0 then (0 : Polynomial ℝ)
         else if 0 < ((2 * k : ℤ) - (d : ℤ)) then
           C (B.coeff k) * Chebyshev.U ℝ (((2 * k : ℤ) - (d : ℤ)) - 1)
         else -C (B.coeff k) * Chebyshev.U ℝ (-((2 * k : ℤ) - (d : ℤ)) - 1)).coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hj (Finset.sum_eq_zero hall)
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs at hkj with h1 h2
    · simp at hkj
    · rw [Polynomial.coeff_C_mul] at hkj
      have hUne := right_ne_zero_of_mul hkj
      have hnat : ((2 * k : ℤ) - (d : ℤ)) - 1 = (((2 * k - d - 1 : ℕ) : ℤ)) := by omega
      rw [hnat] at hUne
      have hp := hasParity_chebyshev_U (2 * k - d - 1) j hUne
      omega
    · rw [← Polynomial.C_neg, Polynomial.coeff_C_mul] at hkj
      have hUne := right_ne_zero_of_mul hkj
      have hnat : -((2 * k : ℤ) - (d : ℤ)) - 1 = (((d - 2 * k - 1 : ℕ) : ℤ)) := by omega
      rw [hnat] at hUne
      have hp := hasParity_chebyshev_U (d - 2 * k - 1) j hUne
      omega
  have hinjRC : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  have hRQ_eval : ∀ θ : ℝ,
      ((R.eval (Real.cos θ) : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Qr.eval (Real.cos θ) : ℝ) : ℂ) =
        Complex.exp (-((d : ℂ) * (θ * Complex.I))) *
          (B.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * θ * Complex.I)) := by
    intro θ
    have hBdegC : (B.map (algebraMap ℝ ℂ)).natDegree ≤ d := by
      rw [Polynomial.natDegree_map_eq_of_injective hinjRC]; exact hBdeg
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hBdegC)]
    simp only [Polynomial.coeff_map, Complex.coe_algebraMap]
    have hReval : R.eval (Real.cos θ) =
        ∑ k ∈ Finset.range (d + 1),
          (C (B.coeff k) * Chebyshev.T ℝ ((2 * k : ℤ) - (d : ℤ))).eval (Real.cos θ) := by
      change (Polynomial.evalRingHom (Real.cos θ)) R = _
      simp [R, map_sum]
    have hQeval : Qr.eval (Real.cos θ) =
        ∑ k ∈ Finset.range (d + 1),
          (let m : ℤ := (2 * k : ℤ) - (d : ℤ)
           if m = 0 then (0 : Polynomial ℝ)
           else if 0 < m then C (B.coeff k) * Chebyshev.U ℝ (m - 1)
           else -C (B.coeff k) * Chebyshev.U ℝ ((-m) - 1)).eval (Real.cos θ) := by
      change (Polynomial.evalRingHom (Real.cos θ)) Qr = _
      simp [Qr, map_sum]
    rw [hReval, hQeval, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set m : ℤ := (2 * k : ℤ) - (d : ℤ)
    have hT : (Chebyshev.T ℝ m).eval (Real.cos θ) = Real.cos (m * θ) :=
      Polynomial.Chebyshev.T_real_cos θ m
    have hsin_term :
        Real.sin θ *
          (if m = 0 then (0 : Polynomial ℝ)
           else if 0 < m then C (B.coeff k) * Chebyshev.U ℝ (m - 1)
           else -C (B.coeff k) * Chebyshev.U ℝ (-m - 1)).eval (Real.cos θ) =
        B.coeff k * Real.sin (m * θ) := by
      split_ifs with hm0 hmpos
      · simp [hm0]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C]
        have hU := Polynomial.Chebyshev.U_real_cos (n := m - 1) (θ := θ)
        have hsub : ((m - 1 : ℤ) + 1 : ℤ) = m := by omega
        rw [show ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hsub] at hU
        linear_combination B.coeff k * hU
      · simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
        have hU := Polynomial.Chebyshev.U_real_cos (n := -m - 1) (θ := θ)
        have hsub : ((-m - 1 : ℤ) + 1 : ℤ) = -m := by omega
        rw [show ((-m - 1 : ℤ) : ℝ) + 1 = (-m : ℝ) by exact_mod_cast hsub] at hU
        have hsn : Real.sin ((-m : ℝ) * θ) = -Real.sin ((m : ℝ) * θ) := by
          rw [neg_mul, Real.sin_neg]
        rw [hsn] at hU
        linear_combination -B.coeff k * hU
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hT]
    rw [hsin_term]
    simp only [Complex.ofReal_mul]
    have hexp_m : Complex.exp ((m : ℂ) * (θ * Complex.I)) =
        Complex.exp (-((d : ℂ) * (θ * Complex.I))) * Complex.exp (2 * θ * Complex.I) ^ k := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [m]
      push_cast; ring
    have heuler : (Real.cos (m * θ) : ℂ) + Complex.I * (Real.sin (m * θ) : ℂ) =
        Complex.exp ((m : ℂ) * (θ * Complex.I)) := by
      have : (m : ℂ) * (θ * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    calc
      (B.coeff k : ℂ) * (Real.cos (↑m * θ) : ℂ) +
          Complex.I * ((B.coeff k : ℂ) * (Real.sin (↑m * θ) : ℂ))
        = (B.coeff k : ℂ) * ((Real.cos (↑m * θ) : ℂ) + Complex.I * (Real.sin (↑m * θ) : ℂ)) := by
          ring
      _ = (B.coeff k : ℂ) * Complex.exp ((m : ℂ) * (θ * Complex.I)) := by rw [heuler]
      _ = Complex.exp (-((d : ℂ) * (θ * Complex.I))) *
            ((B.coeff k : ℂ) * Complex.exp (2 * θ * Complex.I) ^ k) := by
          rw [hexp_m]; ring
  let Pc : Polynomial ℂ := P.map (algebraMap ℝ ℂ) + C Complex.I * R.map (algebraMap ℝ ℂ)
  let Q : Polynomial ℂ := Qr.map (algebraMap ℝ ℂ)
  have hmap_eval : ∀ (f : Polynomial ℝ) (t : ℝ),
      (f.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((f.eval t : ℝ) : ℂ) := fun f t ↦
    Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := f) (x := t)
  refine ⟨Pc, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map_eq_of_injective hinjRC]; exact hdeg
    · calc
        (C Complex.I * R.map (algebraMap ℝ ℂ)).natDegree
          ≤ (C Complex.I).natDegree + (R.map (algebraMap ℝ ℂ)).natDegree :=
            Polynomial.natDegree_mul_le
        _ = R.natDegree := by
            rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_map_eq_of_injective hinjRC]
        _ ≤ d := hR_deg
  · intro hd0; simp [Q, hQr_zero hd0]
  · intro hdpos
    rw [Polynomial.natDegree_map_eq_of_injective hinjRC]
    exact hQr_deg hdpos
  · intro k hk
    simp only [Pc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hk
    by_contra hne
    apply hk
    have h1 : P.coeff k = 0 := by
      by_contra h; exact hne (hpar k h)
    have h2 : R.coeff k = 0 := by
      by_contra h; exact hne (hR_par k h)
    simp [h1, h2]
  · intro hdpos k hk
    simp only [Q, Polynomial.coeff_map] at hk
    exact hQr_par hdpos k (by intro h; simp [h] at hk)
  · intro x
    simp only [Pc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hmap_eval]
    simp
  · intro x hx
    set θ : ℝ := Real.arccos x
    have hcos : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
    have hsin_sq : Real.sin θ ^ 2 = 1 - x ^ 2 := by
      rw [Real.sin_sq, hcos]
    have hPnorm : ‖Pc.eval (x : ℂ)‖ ^ 2 = (P.eval x) ^ 2 + (R.eval x) ^ 2 := by
      have hval : Pc.eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) + Complex.I * ((R.eval x : ℝ) : ℂ) := by
        simp only [Pc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hmap_eval]
      rw [hval, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hQnorm : ‖Q.eval (x : ℂ)‖ ^ 2 = (Qr.eval x) ^ 2 := by
      simp only [Q, hmap_eval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hRQ_norm : (R.eval x) ^ 2 + (1 - x ^ 2) * (Qr.eval x) ^ 2 =
        ‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 := by
      have heq := hRQ_eval θ
      rw [hcos] at heq
      have hsq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) heq
      have hL : ‖((R.eval x : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Qr.eval x : ℝ) : ℂ)‖ ^ 2 =
          (R.eval x) ^ 2 + (1 - x ^ 2) * (Qr.eval x) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, one_mul,
          sub_zero, add_zero, zero_add, Complex.add_im]
        nlinarith [hsin_sq]
      have hR_norm : ‖Complex.exp (-((d : ℂ) * (θ * Complex.I))) *
          (B.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 =
          ‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have he1 : ‖Complex.exp (-((d : ℂ) * (θ * Complex.I)))‖ = 1 := by
          have : -((d : ℂ) * (θ * Complex.I)) = (((-((d : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_pow, one_mul]
      rw [hL, hR_norm] at hsq
      exact hsq
    have hB_val : ‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 =
        1 - (P.eval x) ^ 2 := by
      have h2θ := hB (2 * θ)
      have hHval : (H.map (algebraMap ℝ ℂ)).eval (Complex.exp ((2 * θ : ℝ) * Complex.I)) =
          Complex.exp ((d : ℂ) * ((2 * θ : ℝ) * Complex.I)) * ((1 - (P.eval x) ^ 2 : ℝ) : ℂ) := by
        simp only [H, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        have h2eq : ((2 * θ : ℝ) : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by
          push_cast; ring
        rw [h2eq, hA_eval θ, hcos, mul_pow]
        have h1 : (Complex.exp (2 * (θ : ℂ) * Complex.I)) ^ d =
            Complex.exp ((d : ℂ) * ((2 * θ : ℝ) * Complex.I)) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have h2 : (Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I))) ^ 2 =
            Complex.exp ((d : ℂ) * ((2 * θ : ℝ) * Complex.I)) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [h1, h2]
        push_cast; ring
      rw [hHval] at h2θ
      have hcancel := mul_left_cancel₀ (Complex.exp_ne_zero _) h2θ
      have h2eq : ((2 * θ : ℝ) : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by push_cast; ring
      rw [h2eq] at hcancel
      exact_mod_cast hcancel
    rw [hPnorm, hQnorm]
    linarith [hRQ_norm, hB_val]

/-- Real QSP Theorem in reflection `R`-convention (Gilyén et al. 2019 Corollary 10):
for every real polynomial `P` of degree `≤ d` with parity `d % 2` and `|P(x)| ≤ 1` on `[-1, 1]`,
there exist `φ₀ : ℝ` and `Φ : List ℝ` of length `d` such that
`Re ((qspProdR φ₀ Φ x) false false) = P.eval x` for all `|x| ≤ 1`. -/
theorem exists_qsp_phases_real_R {d : ℕ} (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ d) (hpar : HasParity d P)
    (hbdd : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1) :
    ∃ (φ₀ : ℝ) (Φ : List ℝ), Φ.length = d ∧
      ∀ x : ℝ, |x| ≤ 1 → (qspProdR φ₀ Φ x false false).re = P.eval x := by
  rcases exists_qsp_complement P hdeg hpar hbdd with
    ⟨Pc, Q, hPcdeg, hQ0, hQdeg, hPcpar, hQpar, hre, hnorm⟩
  rcases exists_qsp_phases_complex d Pc Q hPcdeg hQ0 hQdeg hPcpar hQpar hnorm with
    ⟨φ₀, Φ, hlen, hΦ⟩
  refine ⟨φ₀ + (Φ.length : ℝ) * (Real.pi / 2), Φ.map (· - Real.pi / 2), by simp [hlen],
    fun x hx ↦ ?_⟩
  rw [qspProdR_false_false_eq_qspProdW, hΦ x hx]
  simpa [qspMat] using hre x

end QSPExistence

end Papers.arxiv_2412_18309
