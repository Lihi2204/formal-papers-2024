module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Matthew Weippert,
   "Controlled Gates in the Clifford Hierarchy", arXiv:2410.04711,
   https://arxiv.org/abs/2410.04711. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04711.AppendixCircuit
public import Papers.arxiv_2410_04711.DiagonalGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3: Single-Qubit Clifford Families and Multi-Control Hadamard Climbing

This module introduces the single-qubit Pauli and $\pi/4$-rotation building blocks, defines the
Section 3 single-qubit Clifford families ($\mathcal{S}_H$, $\mathcal{S}_O$, $\mathcal{S}_4$,
$\mathcal{S}_4^\pm$) from `arXiv:2410.04711` (`main.tex:271-294`), and proves multi-control
Hadamard climbing (`main.tex:276-280`).

## Main definitions

* `Papers.arxiv_2410_04711.pauliX1`, `pauliY1`, `pauliZ1`, `pauliAxis`: the single-qubit Pauli
  gates $X, Y, Z$ on `Fin 1 → Bool`.
* `Papers.arxiv_2410_04711.pauliExpPiDiv4`: the $\pi/4$ Pauli rotation
  $e^{i(\pi/4)\sigma} = \frac{1}{\sqrt{2}}(I + i\sigma)$.
* `Papers.arxiv_2410_04711.hadamardLikeSet` ($\mathcal{S}_H$), `oddOrderSet` ($\mathcal{S}_O$),
  `orderFourSet` ($\mathcal{S}_4$), `fullOrderFourSet` ($\mathcal{S}_4^\pm$): the single-qubit
  Clifford families from Section 3 (`main.tex:278, 284, 290`).
* `Papers.arxiv_2410_04711.multiControlledGate`: the $m$-controlled single-qubit gate
  ${\bf C}^m(U)$ on `m + 1` qubits.

## Main results

* `Papers.arxiv_2410_04711.multiControlledGate_hadamard_climb`: for every $m \ge 0$,
  ${\bf C}^m(H) \in \mathcal{CH}_{m+2} \setminus \mathcal{CH}_{m+1}$.
* `Papers.arxiv_2410_04711.hadamardLikeSet_multiControlled_climb`: every $U \in \mathcal{S}_H$
  has exact order $2$, belongs to $\mathcal{CH}_2$, and satisfies
  ${\bf C}^m(U) \in \mathcal{CH}_{m+2} \setminus \mathcal{CH}_{m+1}$ for all $m \ge 0$
  (`main.tex:280`).
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

section SingleQubitPaulis

/-- Single-qubit Pauli-$X$ gate on `Fin 1 → Bool`. -/
noncomputable def pauliX1 : Gate 1 := pauliStringGate (fun _ ↦ true) 0

/-- Single-qubit Pauli-$Z$ gate on `Fin 1 → Bool`. -/
noncomputable def pauliZ1 : Gate 1 := pauliStringGate 0 (fun _ ↦ true)

/-- Single-qubit Pauli-$Y = i X Z$ gate on `Fin 1 → Bool`. -/
noncomputable def pauliY1 : Gate 1 :=
  scalarGate Complex.I (by simp) * pauliStringGate (fun _ ↦ true) (fun _ ↦ true)

/-- Indexed triple `(X, Y, Z)` of non-identity single-qubit Pauli gates. -/
noncomputable def pauliAxis : Fin 3 → Gate 1
  | ⟨0, _⟩ => pauliX1
  | ⟨1, _⟩ => pauliY1
  | ⟨2, _⟩ => pauliZ1

/-- The four canonical single-qubit Pauli gates `{I, X, Y, Z}`. -/
@[expose] noncomputable def singleQubitPauliSet : Set (Gate 1) :=
  {1, pauliX1, pauliY1, pauliZ1}

@[simp] theorem pauliAxis_zero : pauliAxis 0 = pauliX1 := by rfl
@[simp] theorem pauliAxis_one : pauliAxis 1 = pauliY1 := by rfl
@[simp] theorem pauliAxis_two : pauliAxis 2 = pauliZ1 := by rfl

theorem pauliX1_eq_pauliStringGate : pauliX1 = pauliStringGate (fun _ ↦ true) 0 := by rfl
theorem pauliZ1_eq_pauliStringGate : pauliZ1 = pauliStringGate 0 (fun _ ↦ true) := by rfl
theorem pauliY1_eq_scalar_mul :
    pauliY1 =
      scalarGate Complex.I (by simp) * pauliStringGate (fun _ ↦ true) (fun _ ↦ true) := by rfl

private lemma bit_zero : (0 : Bool) = false := by decide
private lemma bit_mul (a b : Bool) : a * b = (a && b) := by cases a <;> cases b <;> decide
private lemma bit_add (a b : Bool) : a + b = (a ^^ b) := by cases a <;> cases b <;> decide

private lemma fin1_eq_const (x : Fin 1 → Bool) : x = fun _ ↦ x 0 := by
  ext i; fin_cases i; rfl

private lemma sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv eqv (fun b ↦ f (eqv b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
  rfl

theorem pauliX1_entry (y x : Bool) :
    pauliX1.1 (fun _ ↦ y) (fun _ ↦ x) = if x = !y then 1 else 0 := by
  simp only [pauliX1, coe_pauliStringGate, pauliString_apply, zero_dotProduct, bit_zero,
    signVal_false, Complex.ofReal_one]
  have hiff : ((fun _ : Fin 1 ↦ x) = (fun _ ↦ y) + fun _ ↦ true) ↔ x = !y := by
    constructor
    · intro h; simpa [bit_add] using congrFun h 0
    · intro h; ext i; fin_cases i; simpa [bit_add] using h
  simp only [hiff]

theorem pauliZ1_entry (y x : Bool) :
    pauliZ1.1 (fun _ ↦ y) (fun _ ↦ x) =
      if x = y then (if y then -1 else 1) else 0 := by
  simp only [pauliZ1, coe_pauliStringGate, pauliString_apply, add_zero]
  have hiff : ((fun _ : Fin 1 ↦ x) = fun _ ↦ y) ↔ x = y :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  simp only [hiff]
  cases y <;> cases x <;> simp [dotProduct, bit_mul, signVal_false, signVal_true]

theorem pauliY1_entry (y x : Bool) :
    pauliY1.1 (fun _ ↦ y) (fun _ ↦ x) =
      if x = !y then (if y then Complex.I else -Complex.I) else 0 := by
  simp only [pauliY1, MulMemClass.coe_mul, coe_scalarGate, coe_pauliStringGate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  have hiff : ((fun _ : Fin 1 ↦ x) = (fun _ ↦ y) + fun _ ↦ true) ↔ x = !y :=
    ⟨fun h ↦ by simpa [bit_add] using congrFun h 0,
     fun h ↦ by ext i; fin_cases i; simpa [bit_add] using h⟩
  simp only [hiff]
  cases y <;> cases x <;> simp [dotProduct, bit_mul, signVal_false, signVal_true]

theorem pauliX1_isPauli : IsPauliGate pauliX1 := isPauliGate_pauliStringGate _ _
theorem pauliZ1_isPauli : IsPauliGate pauliZ1 := isPauliGate_pauliStringGate _ _
theorem pauliY1_isPauli : IsPauliGate pauliY1 :=
  (isPauliGate_scalarGate Complex.I (by simp)).mul (isPauliGate_pauliStringGate _ _)

theorem pauliAxis_isPauli (a : Fin 3) : IsPauliGate (pauliAxis a) := by
  fin_cases a
  · exact pauliX1_isPauli
  · exact pauliY1_isPauli
  · exact pauliZ1_isPauli

theorem pauliAxis_mul_self (a : Fin 3) : pauliAxis a * pauliAxis a = 1 := by
  fin_cases a <;> (
    ext y x
    rw [fin1_eq_const y, fin1_eq_const x, MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
    have hiff : ((fun _ : Fin 1 ↦ y 0) = fun _ ↦ x 0) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    simp only [hiff]
    cases y 0 <;> cases x 0 <;>
      simp [pauliAxis, pauliX1_entry, pauliY1_entry, pauliZ1_entry])

theorem pauliAxis_inv (a : Fin 3) : (pauliAxis a)⁻¹ = pauliAxis a :=
  inv_eq_of_mul_eq_one_right (pauliAxis_mul_self a)

theorem pauliAxis_isHermitian (a : Fin 3) : (pauliAxis a).1.IsHermitian := by
  have h := congrArg Subtype.val (pauliAxis_inv a)
  exact h

theorem pauliX1_mul_pauliY1 : pauliX1 * pauliY1 = scalarGate Complex.I (by simp) * pauliZ1 := by
  ext y x; rw [fin1_eq_const y, fin1_eq_const x]
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_apply, sum_fin1_bool, Matrix.smul_apply, smul_eq_mul]
  cases y 0 <;> cases x 0 <;> simp [pauliX1_entry, pauliY1_entry, pauliZ1_entry]

theorem pauliY1_mul_pauliZ1 : pauliY1 * pauliZ1 = scalarGate Complex.I (by simp) * pauliX1 := by
  ext y x; rw [fin1_eq_const y, fin1_eq_const x]
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_apply, sum_fin1_bool, Matrix.smul_apply, smul_eq_mul]
  cases y 0 <;> cases x 0 <;> simp [pauliX1_entry, pauliY1_entry, pauliZ1_entry]

theorem pauliZ1_mul_pauliX1 : pauliZ1 * pauliX1 = scalarGate Complex.I (by simp) * pauliY1 := by
  ext y x; rw [fin1_eq_const y, fin1_eq_const x]
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_apply, sum_fin1_bool, Matrix.smul_apply, smul_eq_mul]
  cases y 0 <;> cases x 0 <;> simp [pauliX1_entry, pauliY1_entry, pauliZ1_entry]

theorem pauliAxis_anticomm {a b : Fin 3} (hab : a ≠ b) :
    pauliAxis a * pauliAxis b = negGate (pauliAxis b * pauliAxis a) := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals
    ext y x; rw [fin1_eq_const y, fin1_eq_const x]
    simp only [coe_negGate, Matrix.neg_apply, MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
    cases y 0 <;> cases x 0 <;> simp [pauliAxis, pauliX1_entry, pauliY1_entry, pauliZ1_entry]

/-! ### Quarter-turn Pauli rotations $e^{i(\pi/4)\sigma}$ -/

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Quarter-turn Pauli rotation $e^{i(\pi/4)\sigma_a} = \cos(\pi/4) I + i \sin(\pi/4) \sigma_a =
\frac{1}{\sqrt{2}}(I + i \sigma_a)$ for $\sigma_a \in \{X, Y, Z\}$. -/
noncomputable def pauliExpPiDiv4 (a : Fin 3) : Gate 1 :=
  ⟨(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
      ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
        Complex.I • (pauliAxis a).1), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hH : star (pauliAxis a).1 = (pauliAxis a).1 := pauliAxis_isHermitian a
    have hsq : (pauliAxis a).1 * (pauliAxis a).1 = 1 :=
      congrArg Subtype.val (pauliAxis_mul_self a)
    have hstar_s : star ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp
    simp only [star_smul, star_add, star_one, hstar_s, hH, Complex.star_def, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hsq]
    ext y x
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination
      -(1 / 2 : ℂ) * (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x * Complex.I_sq⟩

theorem coe_pauliExpPiDiv4 (a : Fin 3) :
    (pauliExpPiDiv4 a).1 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) + Complex.I • (pauliAxis a).1) := by rfl

theorem coe_pauliExpPiDiv4_inv (a : Fin 3) :
    ((pauliExpPiDiv4 a)⁻¹).1 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - Complex.I • (pauliAxis a).1) := by
  have hH : star (pauliAxis a).1 = (pauliAxis a).1 := pauliAxis_isHermitian a
  change star (pauliExpPiDiv4 a).1 = _
  rw [coe_pauliExpPiDiv4, star_smul, star_add, star_one, star_smul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, hH, neg_smul, sub_eq_add_neg]

theorem pauliExpPiDiv4_entry (a : Fin 3) (y x : Bool) :
    (pauliExpPiDiv4 a).1 (fun _ ↦ y) (fun _ ↦ x) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((if y = x then 1 else 0) + Complex.I * (pauliAxis a).1 (fun _ ↦ y) (fun _ ↦ x)) := by
  rw [coe_pauliExpPiDiv4]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have hiff : ((fun _ : Fin 1 ↦ y) = fun _ ↦ x) ↔ y = x :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  simp only [hiff]

theorem pauliExpPiDiv4_inv_entry (a : Fin 3) (y x : Bool) :
    ((pauliExpPiDiv4 a)⁻¹).1 (fun _ ↦ y) (fun _ ↦ x) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((if y = x then 1 else 0) - Complex.I * (pauliAxis a).1 (fun _ ↦ y) (fun _ ↦ x)) := by
  rw [coe_pauliExpPiDiv4_inv]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  have hiff : ((fun _ : Fin 1 ↦ y) = fun _ ↦ x) ↔ y = x :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  simp only [hiff]

theorem pauliExpPiDiv4_sq (a : Fin 3) :
    pauliExpPiDiv4 a * pauliExpPiDiv4 a = scalarGate Complex.I (by simp) * pauliAxis a := by
  ext y x
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_pauliExpPiDiv4, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  have hsq : (pauliAxis a).1 * (pauliAxis a).1 = 1 :=
    congrArg Subtype.val (pauliAxis_mul_self a)
  simp only [coe_scalarGate, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hsq, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x * Complex.I_sq

theorem pauliExpPiDiv4_pow_four (a : Fin 3) : pauliExpPiDiv4 a ^ 4 = negGate 1 := by
  have h4 : pauliExpPiDiv4 a ^ 4 = (pauliExpPiDiv4 a * pauliExpPiDiv4 a) *
      (pauliExpPiDiv4 a * pauliExpPiDiv4 a) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
  rw [h4, pauliExpPiDiv4_sq]
  ext y x
  have hsq : (pauliAxis a).1 * (pauliAxis a).1 = 1 :=
    congrArg Subtype.val (pauliAxis_mul_self a)
  simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    hsq, coe_negGate, OneMemClass.coe_one, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x * Complex.I_sq

theorem pauliExpPiDiv4_pow_eight (a : Fin 3) : pauliExpPiDiv4 a ^ 8 = 1 := by
  have h8 : pauliExpPiDiv4 a ^ 8 = (pauliExpPiDiv4 a ^ 4) * (pauliExpPiDiv4 a ^ 4) := by
    rw [show (8 : ℕ) = 4 + 4 by decide, pow_add]
  rw [h8, pauliExpPiDiv4_pow_four]
  ext y x
  simp only [MulMemClass.coe_mul, coe_negGate, OneMemClass.coe_one, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.one_mul]

theorem pauliExpPiDiv4_conj_self (a : Fin 3) :
    pauliExpPiDiv4 a * pauliAxis a * (pauliExpPiDiv4 a)⁻¹ = pauliAxis a := by
  have hcomm : pauliExpPiDiv4 a * pauliAxis a = pauliAxis a * pauliExpPiDiv4 a := by
    ext y x
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_pauliExpPiDiv4, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]

theorem pauliExpPiDiv4_conj_ne {a b : Fin 3} (hab : a ≠ b) :
    pauliExpPiDiv4 a * pauliAxis b * (pauliExpPiDiv4 a)⁻¹ =
      scalarGate Complex.I (by simp) * (pauliAxis a * pauliAxis b) := by
  have hswap : pauliAxis b * (pauliExpPiDiv4 a)⁻¹ = pauliExpPiDiv4 a * pauliAxis b := by
    have hanti : (pauliAxis b).1 * (pauliAxis a).1 =
        -((pauliAxis a).1 * (pauliAxis b).1) := by
      simpa [coe_negGate, MulMemClass.coe_mul] using
        congrArg Subtype.val (pauliAxis_anticomm hab.symm)
    ext y x
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_pauliExpPiDiv4_inv, coe_pauliExpPiDiv4,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hanti, smul_neg, sub_neg_eq_add]
  rw [mul_assoc, hswap, ← mul_assoc, pauliExpPiDiv4_sq, mul_assoc]

/-- Every quarter-turn Pauli rotation $e^{i(\pi/4)\sigma}$ belongs to the single-qubit Clifford
group $\mathcal{CH}_2(1)$. -/
theorem pauliExpPiDiv4_mem_cliffordLevel_two (a : Fin 3) :
    InCliffordLevel 2 (pauliExpPiDiv4 a) := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  have hconj_axis : ∀ b : Fin 3,
      IsPauliGate (pauliExpPiDiv4 a * pauliAxis b * (pauliExpPiDiv4 a)⁻¹) := by
    intro b
    by_cases hab : a = b
    · subst hab; rw [pauliExpPiDiv4_conj_self]; exact pauliAxis_isPauli a
    · rw [pauliExpPiDiv4_conj_ne hab]
      exact (isPauliGate_scalarGate Complex.I (by simp)).mul
        ((pauliAxis_isPauli a).mul (pauliAxis_isPauli b))
  intro u v
  cases hu : u 0 <;> cases hv : v 0
  · have hu0 : u = 0 := by ext i; fin_cases i; exact hu
    have hv0 : v = 0 := by ext i; fin_cases i; exact hv
    subst hu0 hv0
    have hp1 : pauliStringGate (0 : Fin 1 → Bool) 0 = 1 := by
      ext y x; simp [pauliString, pauliXPow_zero, pauliZPow_zero]
    rw [hp1, mul_one, mul_inv_cancel]; exact isPauliGate_one
  · have hu0 : u = 0 := by ext i; fin_cases i; exact hu
    have hv1 : v = fun _ ↦ true := by ext i; fin_cases i; exact hv
    subst hu0 hv1
    exact hconj_axis 2
  · have hu1 : u = fun _ ↦ true := by ext i; fin_cases i; exact hu
    have hv0 : v = 0 := by ext i; fin_cases i; exact hv
    subst hu1 hv0
    exact hconj_axis 0
  · have hu1 : u = fun _ ↦ true := by ext i; fin_cases i; exact hu
    have hv1 : v = fun _ ↦ true := by ext i; fin_cases i; exact hv
    subst hu1 hv1
    have hXZ : pauliStringGate (fun _ ↦ true) (fun _ ↦ true) =
        scalarGate (-Complex.I) (by simp) * pauliY1 := by
      ext y x
      simp only [pauliY1, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [hXZ, conj_scalarGate_mul]
    exact (isPauliGate_scalarGate (-Complex.I) (by simp)).mul (hconj_axis 1)

/-- The canonical Hadamard gate equals $Z e^{i(\pi/4)Y} \in \mathcal{S}_H$. -/
theorem pauliZ1_mul_pauliExpPiDiv4_Y :
    pauliZ1 * pauliExpPiDiv4 1 = Gate.hadamard := by
  ext y x; rw [fin1_eq_const y, fin1_eq_const x]
  rw [MulMemClass.coe_mul, coe_pauliExpPiDiv4, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul]
  have hZY : pauliZ1.1 * pauliY1.1 = (-Complex.I) • pauliX1.1 := by
    have hanti := congrArg Subtype.val (pauliAxis_anticomm (a := 2) (b := 1) (by decide))
    rw [coe_negGate, pauliAxis_two, pauliAxis_one] at hanti
    have hYZ := congrArg Subtype.val pauliY1_mul_pauliZ1
    simpa [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul, neg_smul] using
      hanti.trans (congrArg Neg.neg hYZ)
  rw [pauliAxis_one, hZY, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Gate.hadamard_apply]
  cases y 0 <;> cases x 0 <;> simp [pauliX1_entry, pauliZ1_entry]

/-! ### Section 3 Single-Qubit Clifford Families: $\mathcal{S}_H$, $\mathcal{S}_O$, $\mathcal{S}_4$,
  $\mathcal{S}_4^\pm$ -/

/-- Hadamard-like single-qubit Clifford gates $\mathcal{S}_H$ (Section 3, `main.tex:278`). -/
@[expose] def hadamardLikeSet : Set (Gate 1) :=
  {U | ∃ a b : Fin 3, a ≠ b ∧ U = pauliAxis a * pauliExpPiDiv4 b}

/-- Odd-order single-qubit Clifford gates $\mathcal{S}_O$ (Section 3, `main.tex:284`). -/
@[expose] def oddOrderSet : Set (Gate 1) :=
  {U | ∃ p ∈ singleQubitPauliSet, ∃ a b : Fin 3, a ≠ b ∧
    U = p * pauliExpPiDiv4 a * pauliExpPiDiv4 b}

/-- Order-four single-qubit Clifford gates $\mathcal{S}_4$ as defined in `main.tex:290`. -/
@[expose] def orderFourSet : Set (Gate 1) :=
  {U | ∃ a : Fin 3, U = pauliExpPiDiv4 a}

/-- Complete order-four single-qubit Clifford family $\mathcal{S}_4^\pm =
\{e^{\pm i(\pi/4)\sigma}\}$, including the inverse quarter-turn rotations omitted in
`main.tex:290`. -/
@[expose] def fullOrderFourSet : Set (Gate 1) :=
  {U | ∃ a : Fin 3, U = pauliExpPiDiv4 a ∨ U = (pauliExpPiDiv4 a)⁻¹}

/-- Every element of $\mathcal{S}_H$ is single-qubit Clifford-conjugate to `Gate.hadamard`. -/
theorem hadamardLikeSet_exists_clifford_conj {U : Gate 1} (hU : U ∈ hadamardLikeSet) :
    ∃ C : Gate 1, InCliffordLevel 2 C ∧ U = C * Gate.hadamard * C⁻¹ := by
  have hC_X : InCliffordLevel 2 pauliX1 := pauliX1_isPauli.inCliffordLevel_two
  have hC_Y : InCliffordLevel 2 pauliY1 := pauliY1_isPauli.inCliffordLevel_two
  have hC_H : InCliffordLevel 2 Gate.hadamard := hadamard_mem_cliffordLevel_two
  have hC_S : InCliffordLevel 2 (pauliExpPiDiv4 2) := pauliExpPiDiv4_mem_cliffordLevel_two 2
  have hC_Sinv : InCliffordLevel 2 (pauliExpPiDiv4 2)⁻¹ := hC_S.clifford_inv
  have hC_Rx : InCliffordLevel 2 (pauliExpPiDiv4 0) := pauliExpPiDiv4_mem_cliffordLevel_two 0
  have hC_Ry : InCliffordLevel 2 (pauliExpPiDiv4 1) := pauliExpPiDiv4_mem_cliffordLevel_two 1
  have hcheck : ∀ (C V : Gate 1),
      C.1 * Gate.hadamard.1 = V.1 * C.1 →
      V = C * Gate.hadamard * C⁻¹ := by
    intro C V h
    have hmul : V * C = C * Gate.hadamard := by ext y x; exact (congrFun (congrFun h y) x).symm
    rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
  -- Each of the 6 elements is explicitly conjugate to H = Z * e^{i(π/4)Y}
  rcases hU with ⟨a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · -- X * e^{i(π/4)Y} = X * H * X⁻¹
    refine ⟨pauliX1, hC_X, hcheck _ _ ?_⟩
    rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
    ext y x; rw [fin1_eq_const y, fin1_eq_const x]
    simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
    cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
      simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
  · -- X * e^{i(π/4)Z} = R_x * H * R_x⁻¹
    refine ⟨pauliExpPiDiv4 0, hC_Rx, hcheck _ _ ?_⟩
    rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
    ext y x; rw [fin1_eq_const y, fin1_eq_const x]
    simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
    cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
      simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
  · -- Y * e^{i(π/4)X} = (Y+Z)/√2 = R_z⁻¹ * H * R_z
    refine ⟨(pauliExpPiDiv4 2)⁻¹, hC_Sinv, hcheck _ _ ?_⟩
    rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
    ext y x; rw [fin1_eq_const y, fin1_eq_const x]
    simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
    cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
      simp [pauliAxis, pauliExpPiDiv4_entry, pauliExpPiDiv4_inv_entry, pauliX1_entry,
        pauliY1_entry, pauliZ1_entry]
  · -- Y * e^{i(π/4)Z} = (Y-X)/√2 = (Y * R_x) * H * (Y * R_x)⁻¹
    refine ⟨pauliY1 * pauliExpPiDiv4 0, hC_Y.clifford_mul_clifford hC_Rx, hcheck _ _ ?_⟩
    rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
    ext y x; rw [fin1_eq_const y, fin1_eq_const x]
    simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
    cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
      simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
  · -- Z * e^{i(π/4)X} = (Z-Y)/√2 = R_z * H * R_z⁻¹
    refine ⟨pauliExpPiDiv4 2, hC_S, hcheck _ _ ?_⟩
    rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
    ext y x; rw [fin1_eq_const y, fin1_eq_const x]
    simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
    cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
      simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
  · -- Z * e^{i(π/4)Y} = H = 1 * H * 1⁻¹
    refine ⟨1, isPauliGate_one.inCliffordLevel_two, ?_⟩
    simp [pauliAxis, pauliZ1_mul_pauliExpPiDiv4_Y]

/-- Every element of $\mathcal{S}_4^\pm$ is single-qubit Clifford-conjugate to
$e^{i(\pi/4)Z}$. -/
theorem fullOrderFourSet_exists_clifford_conj {U : Gate 1} (hU : U ∈ fullOrderFourSet) :
    ∃ C : Gate 1, InCliffordLevel 2 C ∧ U = C * pauliExpPiDiv4 2 * C⁻¹ := by
  have hC_X : InCliffordLevel 2 pauliX1 := pauliX1_isPauli.inCliffordLevel_two
  have hC_Z : InCliffordLevel 2 pauliZ1 := pauliZ1_isPauli.inCliffordLevel_two
  have hC_H : InCliffordLevel 2 Gate.hadamard := hadamard_mem_cliffordLevel_two
  have hC_Rx : InCliffordLevel 2 (pauliExpPiDiv4 0) := pauliExpPiDiv4_mem_cliffordLevel_two 0
  have hcheck : ∀ (C V : Gate 1),
      C.1 * (pauliExpPiDiv4 2).1 = V.1 * C.1 →
      V = C * pauliExpPiDiv4 2 * C⁻¹ := by
    intro C V h
    have hmul : V * C = C * pauliExpPiDiv4 2 := by ext y x; exact (congrFun (congrFun h y) x).symm
    rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
  rcases hU with ⟨a, rfl | rfl⟩
  · fin_cases a
    · -- e^{i(π/4)X} = H * e^{i(π/4)Z} * H⁻¹
      refine ⟨Gate.hadamard, hC_H, hcheck _ _ ?_⟩
      rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
      ext y x; rw [fin1_eq_const y, fin1_eq_const x]
      simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
      cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
        simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
    · -- e^{i(π/4)Y} = R_x * e^{i(π/4)Z} * R_x⁻¹
      refine ⟨pauliExpPiDiv4 0, hC_Rx, hcheck _ _ ?_⟩
      ext y x; rw [fin1_eq_const y, fin1_eq_const x]
      simp only [Matrix.mul_apply, sum_fin1_bool]
      cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
        simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
    · -- e^{i(π/4)Z} = 1 * e^{i(π/4)Z} * 1⁻¹
      exact ⟨1, isPauliGate_one.inCliffordLevel_two, by simp⟩
  · fin_cases a
    · -- e^{-i(π/4)X} = (Z * H) * e^{i(π/4)Z} * (Z * H)⁻¹
      refine ⟨pauliZ1 * Gate.hadamard, hC_Z.clifford_mul_clifford hC_H, hcheck _ _ ?_⟩
      rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
      ext y x; rw [fin1_eq_const y, fin1_eq_const x]
      simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
      cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
        simp [pauliAxis, pauliExpPiDiv4_entry, pauliExpPiDiv4_inv_entry, pauliX1_entry,
          pauliY1_entry, pauliZ1_entry]
    · -- e^{-i(π/4)Y} = (X * R_x) * e^{i(π/4)Z} * (X * R_x)⁻¹
      refine ⟨pauliX1 * pauliExpPiDiv4 0, hC_X.clifford_mul_clifford hC_Rx, hcheck _ _ ?_⟩
      ext y x; rw [fin1_eq_const y, fin1_eq_const x]
      simp only [MulMemClass.coe_mul, Matrix.mul_apply, sum_fin1_bool]
      cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
        simp [pauliAxis, pauliExpPiDiv4_entry, pauliExpPiDiv4_inv_entry, pauliX1_entry,
          pauliY1_entry, pauliZ1_entry]
    · -- e^{-i(π/4)Z} = X * e^{i(π/4)Z} * X⁻¹
      refine ⟨pauliX1, hC_X, hcheck _ _ ?_⟩
      ext y x; rw [fin1_eq_const y, fin1_eq_const x]
      simp only [Matrix.mul_apply, sum_fin1_bool]
      cases y 0 <;> cases x 0 <;> apply Complex.ext <;>
        simp [pauliAxis, pauliExpPiDiv4_entry, pauliExpPiDiv4_inv_entry, pauliX1_entry,
          pauliZ1_entry]

/-! ### Multi-control Hadamard climbing (Section 3, `main.tex:280`) -/

/-- The `m`-controlled single-qubit gate ${\bf C}^m(U)$ on `m + 1` qubits, with control qubits
`0, ..., m - 1` and target qubit `Fin.last m`. -/
noncomputable def multiControlledGate : (m : ℕ) → Gate 1 → Gate (m + 1)
  | 0, U => U
  | m + 1, U => controlledGate (multiControlledGate m U)

/-- Embedding a single-qubit gate `C` onto the last (target) qubit `Fin.last m` of `m + 1`
qubits: $I^{\otimes m} \otimes C$. -/
noncomputable def onLastGate : (m : ℕ) → Gate 1 → Gate (m + 1)
  | 0, C => C
  | m + 1, C => onTailGate (onLastGate m C)

theorem InCliffordLevel.onLastGate {k m : ℕ} {C : Gate 1} (hC : InCliffordLevel k C) :
    InCliffordLevel k (onLastGate m C) := by
  induction m with
  | zero => exact hC
  | succ m ih => exact ih.onTailGate

theorem onLastGate_conj_multiControlledGate (m : ℕ) (C U : Gate 1) :
    onLastGate m C * multiControlledGate m U * (onLastGate m C)⁻¹ =
      multiControlledGate m (C * U * C⁻¹) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [onLastGate, multiControlledGate, onTailGate_eq_directSum,
      controlledGate_eq_directSum, directSum_inv, directSum_mul, mul_one, mul_inv_cancel, ih]

theorem multiControlledGate_apply (m : ℕ) (U : Gate 1) (y x : Fin (m + 1) → Bool) :
    (multiControlledGate m U).1 y x =
      if (∀ i : Fin m, y i.castSucc = x i.castSucc) then
        if (∀ i : Fin m, x i.castSucc = true) then
          U.1 (fun _ ↦ y (Fin.last m)) (fun _ ↦ x (Fin.last m))
        else if y (Fin.last m) = x (Fin.last m) then 1 else 0
      else 0 := by
  induction m with
  | zero =>
    simp only [multiControlledGate, IsEmpty.forall_iff, ↓reduceIte]
    rw [fin1_eq_const y, fin1_eq_const x]
  | succ m ih =>
    simp only [multiControlledGate, controlledGate_eq_directSum, directSum_apply, ih,
      OneMemClass.coe_one, Matrix.one_apply]
    have hEq_iff : (∀ i : Fin (m + 1), y i.castSucc = x i.castSucc) ↔
        (y 0 = x 0 ∧ ∀ i : Fin m, Fin.tail y i.castSucc = Fin.tail x i.castSucc) := by
      constructor
      · intro h; exact ⟨h 0, fun i ↦ h i.succ⟩
      · rintro ⟨h0, ht⟩ i; exact Fin.cases h0 ht i
    have hTrue_iff : (∀ i : Fin (m + 1), x i.castSucc = true) ↔
        (x 0 = true ∧ ∀ i : Fin m, Fin.tail x i.castSucc = true) := by
      constructor
      · intro h; exact ⟨h 0, fun i ↦ h i.succ⟩
      · rintro ⟨h0, ht⟩ i; exact Fin.cases h0 ht i
    have hTail_eq : Fin.tail y = Fin.tail x ↔
        (∀ i : Fin m, Fin.tail y i.castSucc = Fin.tail x i.castSucc) ∧
          y (Fin.last (m + 1)) = x (Fin.last (m + 1)) := by
      constructor
      · intro h; exact ⟨fun i ↦ congrFun h i.castSucc, congrFun h (Fin.last m)⟩
      · rintro ⟨h1, h2⟩; ext i
        refine Fin.lastCases ?_ (fun j ↦ h1 j) i
        exact h2
    simp only [hEq_iff, hTrue_iff]
    by_cases h0 : y 0 = x 0
    · cases hx0 : x 0
      · simp only [h0, hx0, ↓reduceIte, Bool.false_eq_true, false_and, true_and, hTail_eq]
        by_cases ht : ∀ i : Fin m, Fin.tail y i.castSucc = Fin.tail x i.castSucc
        · by_cases hl : y (Fin.last (m + 1)) = x (Fin.last (m + 1)) <;> simp [ht, hl]
        · simp [ht]
      · simp only [h0, hx0, ↓reduceIte, true_and]
        rfl
    · simp [h0]

/-- `multiControlledGate m U` is invariant under permuting the control qubits `0, ..., m - 1`. -/
theorem reindexGate_swap_ctrl_multiControlledGate {m : ℕ} (U : Gate 1) (j : Fin (m + 1))
    (hj : j ≠ Fin.last m) :
    reindexGate (Equiv.swap 0 j) (multiControlledGate m U) = multiControlledGate m U := by
  ext y x
  rw [coe_reindexGate, multiControlledGate_apply, multiControlledGate_apply]
  have hlast : Equiv.swap (0 : Fin (m + 1)) j (Fin.last m) = Fin.last m := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      cases m with
      | zero => exact hj (by ext; omega)
      | succ r =>
        have hval := congrArg Fin.val h
        simp [Fin.last] at hval
    · exact hj.symm
  have hcast : ∀ i : Fin m, (Equiv.swap (0 : Fin (m + 1)) j i.castSucc) ≠ Fin.last m := by
    intro i h
    have h1 : i.castSucc = Equiv.swap (0 : Fin (m + 1)) j (Fin.last m) := by
      rw [← h, Equiv.swap_apply_self]
    rw [hlast] at h1
    exact Fin.castSucc_ne_last i h1
  have hEq : (∀ i : Fin m, y (Equiv.swap 0 j i.castSucc) = x (Equiv.swap 0 j i.castSucc)) ↔
      (∀ i : Fin m, y i.castSucc = x i.castSucc) := by
    constructor
    · intro h i
      let k := Equiv.swap (0 : Fin (m + 1)) j i.castSucc
      have hk : k ≠ Fin.last m := hcast i
      let k' : Fin m := k.castPred hk
      have hk' : k'.castSucc = k := Fin.castSucc_castPred k hk
      have h1 := h k'
      rw [hk', Equiv.swap_apply_self] at h1
      exact h1
    · intro h i
      let k := Equiv.swap (0 : Fin (m + 1)) j i.castSucc
      have hk : k ≠ Fin.last m := hcast i
      simpa [Fin.castSucc_castPred k hk] using h (k.castPred hk)
  have hTrue : (∀ i : Fin m, x (Equiv.swap 0 j i.castSucc) = true) ↔
      (∀ i : Fin m, x i.castSucc = true) := by
    constructor
    · intro h i
      let k := Equiv.swap (0 : Fin (m + 1)) j i.castSucc
      have hk : k ≠ Fin.last m := hcast i
      have h1 := h (k.castPred hk)
      rwa [Fin.castSucc_castPred k hk, Equiv.swap_apply_self] at h1
    · intro h i
      let k := Equiv.swap (0 : Fin (m + 1)) j i.castSucc
      have hk : k ≠ Fin.last m := hcast i
      simpa [Fin.castSucc_castPred k hk] using h (k.castPred hk)
  simp only [Function.comp_apply, hlast, hEq, hTrue]

theorem multiControlledGate_inv (m : ℕ) (U : Gate 1) :
    (multiControlledGate m U)⁻¹ = multiControlledGate m U⁻¹ := by
  induction m with
  | zero => rfl
  | succ m ih => simp [multiControlledGate, ih]

theorem multiControlledGate_isDiag (m : ℕ) {U : Gate 1} (hU : IsDiagGate U) :
    IsDiagGate (multiControlledGate m U) := by
  induction m with
  | zero => exact hU
  | succ m ih => exact ih.controlledGate

private lemma controlled_negI_Z_mem_cliffordLevel_two :
    InCliffordLevel 2 (controlledGate (scalarGate (-Complex.I) (by simp) * pauliZ1)) := by
  have hdiag : IsDiagGate (controlledGate (scalarGate (-Complex.I) (by simp) * pauliZ1)) := by
    refine IsDiagGate.controlledGate ?_
    have hsc : IsDiagGate (scalarGate (ι := Fin 1) (-Complex.I) (by simp)) := by
      intro y x hne; simp [hne]
    exact hsc.mul (isDiagGate_pauliZ _)
  rw [diag_inCliffordLevel_succ_iff (by omega) hdiag]
  intro a
  have hentry : ∀ x : Fin 2 → Bool,
      (controlledGate (scalarGate (-Complex.I) (by simp) * pauliZ1)).1 x x =
        if x 0 then (if x 1 then Complex.I else -Complex.I) else 1 := by
    intro x
    simp only [controlledGate_eq_directSum, directSum_apply, ↓reduceIte, OneMemClass.coe_one,
      Matrix.one_apply_eq, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul]
    cases hx0 : x 0
    · rfl
    · have htail : Fin.tail x = fun _ ↦ x 1 := by ext i; fin_cases i; rfl
      rw [htail, pauliZ1_entry]
      cases x 1 <;> simp
  cases ha0 : a 0 <;> cases ha1 : a 1
  · refine ⟨1, 0, 0, by norm_num, ?_⟩
    ext y x
    by_cases hyx : y = x
    · subst hyx
      rw [hdiag.diagDeriv_diag]
      have ha_eq : y + a = y := by ext i; fin_cases i <;> simp [ha0, ha1, bit_add]
      rw [ha_eq, hentry]
      cases y 0 <;> cases y 1 <;> simp [pauliString_apply, bit_zero, signVal_false]
    · rw [hdiag.diagDeriv_isDiag a y x hyx]
      simp [pauliString_apply, Ne.symm hyx]
  · refine ⟨1, 0, ![true, false], by norm_num, ?_⟩
    ext y x
    by_cases hyx : y = x
    · subst hyx
      rw [hdiag.diagDeriv_diag, hentry, hentry]
      have h0 : (y + a) 0 = y 0 := by simp [ha0, bit_add]
      have h1 : (y + a) 1 = !y 1 := by simp [ha1, bit_add]
      rw [h0, h1]
      simp only [one_smul, pauliString_apply, add_zero, ↓reduceIte]
      have hdot : (![true, false] : Fin 2 → Bool) ⬝ᵥ y = y 0 := by
        simp [dotProduct, Fin.sum_univ_two, bit_mul, bit_add]
      rw [hdot]
      cases y 0 <;> cases y 1 <;> simp [signVal_false, signVal_true]
    · rw [hdiag.diagDeriv_isDiag a y x hyx]
      simp [pauliString_apply, Ne.symm hyx]
  · refine ⟨Complex.I, 0, ![true, true], by simp, ?_⟩
    ext y x
    by_cases hyx : y = x
    · subst hyx
      rw [hdiag.diagDeriv_diag, hentry, hentry]
      have h0 : (y + a) 0 = !y 0 := by simp [ha0, bit_add]
      have h1 : (y + a) 1 = y 1 := by simp [ha1, bit_add]
      rw [h0, h1]
      simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, add_zero, ↓reduceIte]
      have hdot : (![true, true] : Fin 2 → Bool) ⬝ᵥ y = (y 0 ^^ y 1) := by
        simp [dotProduct, Fin.sum_univ_two, bit_mul, bit_add]
      rw [hdot]
      cases y 0 <;> cases y 1 <;> simp [signVal_false, signVal_true]
    · rw [hdiag.diagDeriv_isDiag a y x hyx]
      simp [pauliString_apply, Ne.symm hyx]
  · refine ⟨-Complex.I, 0, ![false, true], by simp, ?_⟩
    ext y x
    by_cases hyx : y = x
    · subst hyx
      rw [hdiag.diagDeriv_diag, hentry, hentry]
      have h0 : (y + a) 0 = !y 0 := by simp [ha0, bit_add]
      have h1 : (y + a) 1 = !y 1 := by simp [ha1, bit_add]
      rw [h0, h1]
      simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, add_zero, ↓reduceIte]
      have hdot : (![false, true] : Fin 2 → Bool) ⬝ᵥ y = y 1 := by
        simp [dotProduct, Fin.sum_univ_two, bit_mul, bit_add]
      rw [hdot]
      cases y 0 <;> cases y 1 <;> simp [signVal_false, signVal_true]
    · rw [hdiag.diagDeriv_isDiag a y x hyx]
      simp [pauliString_apply, Ne.symm hyx]

private noncomputable def iterControlledGate : (r : ℕ) → Gate 2 → Gate (r + 2)
  | 0, V => V
  | r + 1, V => controlledGate (iterControlledGate r V)

private lemma iterControlledGate_climb (r : ℕ) (V : Gate 2) (hVd : IsDiagGate V)
    (hV0 : V.1 0 0 = 1) (hV2 : InCliffordLevel 2 V) :
    InCliffordLevel (r + 2) (iterControlledGate r V) := by
  have hd_rec : ∀ t : ℕ, IsDiagGate (iterControlledGate t V) ∧
      (iterControlledGate t V).1 0 0 = 1 := by
    intro t
    induction t with
    | zero => exact ⟨hVd, hV0⟩
    | succ t iht =>
      refine ⟨iht.1.controlledGate, ?_⟩
      simp [iterControlledGate, controlledGate_eq_directSum, directSum_apply, bit_zero]
  induction r with
  | zero => exact hV2
  | succ r ihr =>
    exact controlledGate_diag_climb (by omega) (hd_rec r).1 (hd_rec r).2 ihr

private lemma multiControlledGate_succ_eq_iterControlledGate (r : ℕ) (U : Gate 1) :
    multiControlledGate (r + 1) U = iterControlledGate r (controlledGate U) := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    change controlledGate (multiControlledGate (r + 1) U) =
      controlledGate (iterControlledGate r (controlledGate U))
    rw [ihr]

/-- Climbing of multi-controlled Hadamard: for every $m \ge 0$,
${\bf C}^m(H) \in \mathcal{CH}_{m + 2} \setminus \mathcal{CH}_{m +
  1}$ (Section 3, `main.tex:280`). -/
theorem multiControlledGate_hadamard_climb (m : ℕ) :
    InCliffordLevel (m + 2) (multiControlledGate m Gate.hadamard) ∧
      ¬ InCliffordLevel (m + 1) (multiControlledGate m Gate.hadamard) := by
  have hHinv : Gate.hadamard⁻¹ = Gate.hadamard :=
    inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  induction m with
  | zero => exact ⟨hadamard_mem_cliffordLevel_two, hadamard_not_mem_cliffordLevel_one⟩
  | succ m ih =>
    constructor
    · -- Upper bound: C^{m+1}(H) ∈ CH_{m+3}
      rw [inCliffordLevel_succ_iff_pauliString (by omega)]
      intro a b
      by_cases hctrl : ∃ j : Fin (m + 2), j ≠ Fin.last (m + 1) ∧ a j = true
      · -- Case 1: Pauli flips some control qubit j; swap 0 ↔ j so a 0 = true
        rcases hctrl with ⟨j, hj, haj⟩
        let e : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 j
        rw [← inCliffordLevel_reindexGate_iff e, reindexGate_mul, reindexGate_mul,
          reindexGate_inv, reindexGate_swap_ctrl_multiControlledGate Gate.hadamard j hj,
          reindexGate_pauliStringGate]
        set a' := a ∘ e.symm
        set b' := b ∘ e.symm
        have ha'0 : a' 0 = true := by
          simp [a', e, haj]
        -- For a' 0 = true and W = multiControlledGate m H (with W⁻¹ = W),
        -- C(W) * P * C(W)⁻¹ = (directSum P' 1 * onTailGate W * (directSum P' 1)⁻¹) * P
        let W := multiControlledGate m Gate.hadamard
        let P' := pauliStringGate (Fin.tail a') (Fin.tail b')
        have hWinv : W⁻¹ = W := by rw [multiControlledGate_inv, hHinv]
        have hconj_id : controlledGate W * pauliStringGate a' b' * (controlledGate W)⁻¹ =
            (directSum P' 1 * onTailGate W * (directSum P' 1)⁻¹) * pauliStringGate a' b' := by
          rw [pauliStringGate_decomp_head_tail a' b', ha'0, Bool.toNat_true, pow_one]
          have hz_comm : controlledGate W * (zFirstGate (m + 1) ^ (b' 0).toNat) =
              (zFirstGate (m + 1) ^ (b' 0).toNat) * controlledGate W := by
            cases b' 0
            · simp
            · simp only [Bool.toNat_true, pow_one]
              have hz : zFirstGate (m + 1) = directSum 1 (negGate 1) :=
                zFirstGate_eq_directSum (m + 1)
              rw [hz, controlledGate_eq_directSum, directSum_mul, directSum_mul, one_mul]
              congr 1; ext y x; simp [coe_negGate]
          have hz_ds : ∀ U₁ U₂ : Gate (m + 1),
              directSum U₁ U₂ * (zFirstGate (m + 1) ^ (b' 0).toNat) =
              (zFirstGate (m + 1) ^ (b' 0).toNat) * directSum U₁ U₂ := by
            intro U₁ U₂; cases b' 0
            · simp
            · simp only [Bool.toNat_true, pow_one]
              have hz : zFirstGate (m + 1) = directSum 1 (negGate 1) :=
                zFirstGate_eq_directSum (m + 1)
              rw [hz, directSum_mul, directSum_mul, mul_one, one_mul]
              congr 1; ext y x; simp [coe_negGate]
          calc controlledGate W *
                (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat * onTailGate P') *
                (controlledGate W)⁻¹
              = directSum 1 W * (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat) *
                  (directSum P' P' * directSum 1 W⁻¹) := by
                    simp only [controlledGate_eq_directSum, onTailGate_eq_directSum, directSum_inv,
                      inv_one, mul_assoc]
            _ = directSum 1 W * (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat) *
                  directSum P' (P' * W⁻¹) := by rw [directSum_mul, mul_one]
            _ = directSum 1 W * (directSum (P' * W⁻¹) P' *
                  (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat)) := by
                    rw [mul_assoc (directSum 1 W)]
                    congr 1
                    rw [mul_assoc, ← hz_ds, ← mul_assoc, xFirstGate_mul_directSum, mul_assoc]
            _ = directSum (P' * W⁻¹) (W * P') *
                  (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat) := by
                    rw [← mul_assoc, directSum_mul, one_mul]
            _ = directSum (P' * W * P'⁻¹) W *
                  (directSum P' P' * (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat)) := by
                    rw [← mul_assoc (directSum (P' * W * P'⁻¹) W), directSum_mul, hWinv, mul_assoc,
                      inv_mul_cancel, mul_one]
            _ = directSum (P' * W * P'⁻¹) W *
                  (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat * onTailGate P') := by
                    congr 1
                    rw [onTailGate_eq_directSum, mul_assoc (xFirstGate (m + 1)), ← hz_ds,
                      ← mul_assoc (xFirstGate (m + 1)), xFirstGate_mul_directSum, mul_assoc]
            _ = (directSum P' 1 * onTailGate W * (directSum P' 1)⁻¹) *
                  (xFirstGate (m + 1) * zFirstGate (m + 1) ^ (b' 0).toNat * onTailGate P') := by
                    simp [onTailGate_eq_directSum, directSum_inv, directSum_mul]
        rw [multiControlledGate, hconj_id]
        have hW : InCliffordLevel (m + 2) (onTailGate W) := ih.1.onTailGate
        have hC : InCliffordLevel 2 (directSum P' 1) :=
          directSum_pauliString_one_mem_cliffordLevel_two _ _
        exact (hW.conj_clifford hC).mul_pauli (isPauliGate_pauliStringGate a' b')
      · -- Case 2: Pauli is diagonal on all m + 1 control qubits
        push Not at hctrl
        have ha_ctrl : ∀ i : Fin (m + 1), a i.castSucc = false := fun i ↦
          Bool.eq_false_iff.mpr (hctrl i.castSucc (Fin.castSucc_ne_last i))
        let Pt : Gate 1 := pauliStringGate (fun _ ↦ a (Fin.last (m + 1)))
          (fun _ ↦ b (Fin.last (m + 1)))
        -- C^{m+1}(H) * P * C^{m+1}(H)⁻¹ = P * C^{m+1}(Pt⁻¹ * H * Pt * H)
        have hconj_diag : multiControlledGate (m + 1) Gate.hadamard * pauliStringGate a b *
            (multiControlledGate (m + 1) Gate.hadamard)⁻¹ =
            pauliStringGate a b *
              multiControlledGate (m + 1) (Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard) := by
          have hP_entry : ∀ y x : Fin (m + 2) → Bool,
              (pauliStringGate a b).1 y x =
                if (∀ i : Fin (m + 1), y i.castSucc = x i.castSucc) then
                  (signVal (∑ i : Fin (m + 1), b i.castSucc * x i.castSucc) : ℂ) *
                    Pt.1 (fun _ ↦ y (Fin.last (m + 1)))
                      (fun _ ↦ x (Fin.last (m + 1)))
                else 0 := by
            intro y x
            simp only [coe_pauliStringGate, pauliString_apply, Pt]
            have hiff : x = y + a ↔
                (∀ i : Fin (m + 1), y i.castSucc = x i.castSucc) ∧
                  (fun _ : Fin 1 ↦ x (Fin.last (m + 1))) =
                    (fun _ ↦ y (Fin.last (m + 1))) + fun _ ↦ a (Fin.last (m + 1)) := by
              constructor
              · intro h
                refine ⟨fun i ↦ ?_, ?_⟩
                · have hi := congrFun h i.castSucc
                  simpa [ha_ctrl i, bit_add] using hi.symm
                · ext _; simpa using congrFun h (Fin.last (m + 1))
              · rintro ⟨h1, h2⟩
                ext i
                refine Fin.lastCases ?_ (fun j ↦ ?_) i
                · simpa using congrFun h2 0
                · simpa [ha_ctrl j, bit_add] using (h1 j).symm
            have hdot : b ⬝ᵥ x =
                ((∑ i : Fin (m + 1), b i.castSucc * x i.castSucc) ^^
                  ((fun _ : Fin 1 ↦ b (Fin.last (m + 1))) ⬝ᵥ
                    (fun _ : Fin 1 ↦ x (Fin.last (m + 1))))) := by
              rw [dotProduct, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_one]
              exact bit_add _ _
            simp only [hiff, hdot]
            by_cases hc : ∀ i : Fin (m + 1), y i.castSucc = x i.castSucc
            · by_cases ht : (fun _ : Fin 1 ↦ x (Fin.last (m + 1))) =
                  (fun _ ↦ y (Fin.last (m + 1))) + fun _ ↦ a (Fin.last (m + 1))
              · simp only [hc, ht, true_and, implies_true, ↓reduceIte]
                push_cast [signVal_xor]; rfl
              · simp [hc, ht]
            · simp [hc]
          -- Check equality by comparing matrix entries directly
          have hPmul : pauliStringGate a b *
              multiControlledGate (m + 1) (Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard) =
              multiControlledGate (m + 1) Gate.hadamard * pauliStringGate a b *
                (multiControlledGate (m + 1) Gate.hadamard)⁻¹ := by
            rw [multiControlledGate_inv, hHinv]
            ext y x
            rw [MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul]
            have hblock_mul : ∀ (A B : Gate (m + 2))
                (fA fB : (Fin (m + 1) → Bool) → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
                (∀ u v, A.1 u v =
                  if (∀ i : Fin (m + 1), u i.castSucc = v i.castSucc) then
                    fA (fun i ↦ v i.castSucc) (fun _ ↦ u (Fin.last (m + 1)))
                      (fun _ ↦ v (Fin.last (m + 1)))
                  else 0) →
                (∀ u v, B.1 u v =
                  if (∀ i : Fin (m + 1), u i.castSucc = v i.castSucc) then
                    fB (fun i ↦ v i.castSucc) (fun _ ↦ u (Fin.last (m + 1)))
                      (fun _ ↦ v (Fin.last (m + 1)))
                  else 0) →
                ∀ y' x' : Fin (m + 2) → Bool,
                (A.1 * B.1) y' x' =
                  if (∀ i : Fin (m + 1), y' i.castSucc = x' i.castSucc) then
                    (fA (fun i ↦ x' i.castSucc) * fB (fun i ↦ x' i.castSucc))
                      (fun _ ↦ y' (Fin.last (m + 1))) (fun _ ↦ x' (Fin.last (m + 1)))
                  else 0 := by
              intro A B fA fB hA hB y' x'
              rw [Matrix.mul_apply]
              let eqv : (Fin (m + 1) → Bool) × Bool ≃ (Fin (m + 2) → Bool) :=
                (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ Bool)
              rw [← Fintype.sum_equiv eqv (fun p ↦ A.1 y' (eqv p) *
                B.1 (eqv p) x') _ (fun _ ↦ rfl), Fintype.sum_prod_type]
              have heqv_cast : ∀ p : (Fin (m + 1) → Bool) × Bool, ∀ i : Fin (m + 1),
                  eqv p i.castSucc = p.1 i := fun p i ↦ by
                simp [eqv, Fin.snoc_castSucc]
              have heqv_last : ∀ p : (Fin (m + 1) → Bool) × Bool,
                  eqv p (Fin.last (m + 1)) = p.2 := fun p ↦ by
                simp [eqv, Fin.snoc_last]
              rw [Finset.sum_eq_single (fun i : Fin (m + 1) ↦ x' i.castSucc)]
              · by_cases hc : ∀ i : Fin (m + 1), y' i.castSucc = x' i.castSucc
                · simp only [hc, implies_true, ↓reduceIte, Matrix.mul_apply, sum_fin1_bool,
                    Fintype.sum_bool, add_comm]
                  congr 1 <;> (
                    rw [hA, hB]
                    simp only [heqv_cast, heqv_last, hc, implies_true, ↓reduceIte])
                · simp only [hc, ↓reduceIte]
                  refine Finset.sum_eq_zero fun t _ ↦ ?_
                  rw [hA]; simp [heqv_cast, hc]
              · intro c _ hcx
                refine Finset.sum_eq_zero fun t _ ↦ ?_
                rw [hB]
                have hnot : ¬ ∀ i : Fin (m + 1), c i = x' i.castSucc := fun h ↦
                  hcx (funext h)
                simp [heqv_cast, hnot]
              · simp
            have hM : ∀ U : Gate 1, ∀ u v : Fin (m + 2) → Bool,
                (multiControlledGate (m + 1) U).1 u v =
                  if (∀ i : Fin (m + 1), u i.castSucc = v i.castSucc) then
                    (if (∀ i : Fin (m + 1), v i.castSucc = true) then U.1 else 1)
                      (fun _ ↦ u (Fin.last (m + 1))) (fun _ ↦ v (Fin.last (m + 1)))
                  else 0 := by
              intro U u v
              rw [multiControlledGate_apply]
              by_cases h1 : ∀ i : Fin (m + 1), u i.castSucc = v i.castSucc
              · by_cases h2 : ∀ i : Fin (m + 1), v i.castSucc = true
                · simp [h1, h2]
                · simp only [h1, h2, ↓reduceIte, Matrix.one_apply]
                  have hiff : ((fun _ : Fin 1 ↦ u (Fin.last (m + 1))) =
                      fun _ ↦ v (Fin.last (m + 1))) ↔ u (Fin.last (m + 1)) = v (Fin.last (m + 1)) :=
                    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
                  simp only [hiff]
              · simp [h1]
            rw [hblock_mul (pauliStringGate a b)
              (multiControlledGate (m + 1) (Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard))
              (fun c ↦ (signVal (∑ i : Fin (m + 1), b i.castSucc * c i) : ℂ) • Pt.1)
              (fun c ↦ if (∀ i : Fin (m + 1), c i = true) then
                (Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard).1 else 1)
              (fun u v ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using hP_entry u v)
              (hM _) y x]
            have hMH_P : ∀ u v : Fin (m + 2) → Bool,
                (multiControlledGate (m + 1) Gate.hadamard * pauliStringGate a b).1 u v =
                if (∀ i : Fin (m + 1), u i.castSucc = v i.castSucc) then
                  ((if (∀ i : Fin (m + 1), v i.castSucc = true) then
                      Gate.hadamard.1 else 1) *
                    ((signVal (∑ i : Fin (m + 1), b i.castSucc * v i.castSucc) : ℂ) • Pt.1))
                    (fun _ ↦ u (Fin.last (m + 1))) (fun _ ↦ v (Fin.last (m + 1)))
                else 0 := by
              intro u v
              rw [MulMemClass.coe_mul]
              exact hblock_mul (multiControlledGate (m + 1) Gate.hadamard) (pauliStringGate a b)
                (fun c ↦ if (∀ i : Fin (m + 1), c i = true) then Gate.hadamard.1 else 1)
                (fun c ↦ (signVal (∑ i : Fin (m + 1), b i.castSucc * c i) : ℂ) • Pt.1)
                (hM Gate.hadamard)
                (fun u' v' ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using hP_entry u' v') u v
            have hmul_coe :
                (multiControlledGate (m + 1) Gate.hadamard).1 * (pauliStringGate a b).1 =
                  (multiControlledGate (m + 1) Gate.hadamard * pauliStringGate a b).1 := by
              simp [MulMemClass.coe_mul]
            rw [hmul_coe,
              hblock_mul (multiControlledGate (m + 1) Gate.hadamard * pauliStringGate a b)
                (multiControlledGate (m + 1) Gate.hadamard)
                (fun c ↦ (if (∀ i : Fin (m + 1), c i = true) then Gate.hadamard.1 else 1) *
                  ((signVal (∑ i : Fin (m + 1), b i.castSucc * c i) : ℂ) • Pt.1))
                (fun c ↦ if (∀ i : Fin (m + 1), c i = true) then Gate.hadamard.1 else 1)
                hMH_P (hM Gate.hadamard) y x]
            by_cases hc : ∀ i : Fin (m + 1), y i.castSucc = x i.castSucc
            · simp only [ite_eq_left hc]
              by_cases hall : ∀ i : Fin (m + 1), x i.castSucc = true
              · simp only [ite_eq_left hall, Matrix.smul_mul, Matrix.mul_smul, MulMemClass.coe_mul]
                have hP_cancel : Pt.1 * (Pt⁻¹).1 = 1 :=
                  Matrix.mem_unitaryGroup_iff.mp Pt.2
                simp only [← Matrix.mul_assoc, hP_cancel, Matrix.one_mul]
              · simp only [ite_eq_right hall, Matrix.mul_one, Matrix.one_mul]
            · simp only [ite_eq_right hc]
          exact hPmul.symm
        rw [hconj_diag]
        refine InCliffordLevel.pauli_mul (isPauliGate_pauliStringGate a b) ?_
        -- Now classify Pt ∈ {I, X, Z, XZ} and show C^{m+1}(Pt⁻¹ H Pt H) ∈ CH_{m+2}!
        have hsq2_re : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        cases haL : a (Fin.last (m + 1)) <;> cases hbL : b (Fin.last (m + 1))
        · -- Pt = I: Pt⁻¹ H Pt H = 1
          have hPt1 : Pt = 1 := by
            have h0 : (fun _ : Fin 1 ↦ false) = (0 : Fin 1 → Bool) := by
              ext; exact bit_zero.symm
            ext u v
            simp only [Pt, haL, hbL, h0, coe_pauliStringGate, OneMemClass.coe_one, pauliString,
              pauliXPow_zero, pauliZPow_zero, Matrix.mul_one]
          have htriv : Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard = 1 := by
            rw [hPt1, inv_one, one_mul, mul_one, Gate.hadamard_mul_self]
          rw [htriv]
          have h1 : multiControlledGate (m + 1) 1 = 1 := by
            induction m + 1 with
            | zero => rfl
            | succ r ihr => simp [multiControlledGate, ihr]
          rw [h1]
          exact (show InCliffordLevel 1 (1 : Gate (m + 2)) from isPauliGate_one).mono (by omega)
        · -- Pt = Z: Z H Z H = Z X = i Y = R_x * (i Z) * R_x⁻¹
          have hPtZ : Pt = pauliZ1 := by
            have h0 : (fun _ : Fin 1 ↦ false) = (0 : Fin 1 → Bool) := by
              ext; exact bit_zero.symm
            simp [Pt, pauliZ1, haL, hbL, h0]
          have hconj_Z : Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard =
              pauliExpPiDiv4 0 * (scalarGate Complex.I (by simp) * pauliZ1) *
                (pauliExpPiDiv4 0)⁻¹ := by
            rw [hPtZ, ← pauliZ1_mul_pauliExpPiDiv4_Y]
            have hZinv : pauliZ1⁻¹ = pauliZ1 := pauliAxis_inv 2
            rw [hZinv]
            have hcheck : (pauliZ1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliZ1 *
                (pauliZ1 * pauliExpPiDiv4 1)) * pauliExpPiDiv4 0 =
                pauliExpPiDiv4 0 * (scalarGate Complex.I (by simp) * pauliZ1) := by
              ext u v; rw [fin1_eq_const u, fin1_eq_const v]
              simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
                Matrix.mul_apply, sum_fin1_bool, Matrix.smul_apply, smul_eq_mul]
              cases u 0
              · cases v 0 <;> apply Complex.ext <;>
                  simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry,
                    pauliZ1_entry] <;>
                  linear_combination (1 / 2 : ℝ) * hsq2_re
              · cases v 0 <;> apply Complex.ext <;>
                  simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry,
                    pauliZ1_entry] <;>
                  linear_combination (-Real.sqrt 2 / 4) * hsq2_re
            calc pauliZ1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliZ1 * (pauliZ1 * pauliExpPiDiv4 1)
                = ((pauliZ1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliZ1 *
                    (pauliZ1 * pauliExpPiDiv4 1)) * pauliExpPiDiv4 0) * (pauliExpPiDiv4 0)⁻¹ := by
                      group
              _ = pauliExpPiDiv4 0 * (scalarGate Complex.I (by simp) * pauliZ1) *
                    (pauliExpPiDiv4 0)⁻¹ := by rw [hcheck]
          rw [hconj_Z, ← onLastGate_conj_multiControlledGate]
          refine InCliffordLevel.conj_clifford ?_
            (pauliExpPiDiv4_mem_cliffordLevel_two 0).onLastGate
          rw [multiControlledGate_succ_eq_iterControlledGate]
          have hinv_eq : controlledGate (scalarGate Complex.I (by simp) * pauliZ1) =
              (controlledGate (scalarGate (-Complex.I) (by simp) * pauliZ1))⁻¹ := by
            rw [controlledGate_inv]; congr 1
            ext u v; rw [fin1_eq_const u, fin1_eq_const v]
            change (scalarGate Complex.I (by simp) * pauliZ1).1 _ _ =
              star ((scalarGate (-Complex.I) (by simp) * pauliZ1).1 _ _)
            simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_apply, smul_eq_mul]
            cases u 0 <;> cases v 0 <;> simp [pauliZ1_entry]
          have hdiag2 : IsDiagGate (controlledGate (scalarGate Complex.I (by simp) * pauliZ1)) :=
            (IsDiagGate.mul (fun u v huv ↦ by simp [huv])
              (isDiagGate_pauliZ _)).controlledGate
          have hmem2 : InCliffordLevel 2
              (controlledGate (scalarGate Complex.I (by simp) * pauliZ1)) := by
            rw [hinv_eq]
            exact (IsDiagGate.mul (fun u v huv ↦ by simp [huv])
              (isDiagGate_pauliZ _)).controlledGate.inCliffordLevel_inv
              controlled_negI_Z_mem_cliffordLevel_two
          exact iterControlledGate_climb m _ hdiag2 (by simp [controlledGate_eq_directSum,
            directSum_apply, bit_zero]) hmem2
        · -- Pt = X: X H X H = X Z = -i Y = R_x * (-i Z) * R_x⁻¹
          have hPtX : Pt = pauliX1 := by
            have h0 : (fun _ : Fin 1 ↦ false) = (0 : Fin 1 → Bool) := by
              ext; exact bit_zero.symm
            simp [Pt, pauliX1, haL, hbL, h0]
          have hconj_X : Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard =
              pauliExpPiDiv4 0 * (scalarGate (-Complex.I) (by simp) * pauliZ1) *
                (pauliExpPiDiv4 0)⁻¹ := by
            rw [hPtX, ← pauliZ1_mul_pauliExpPiDiv4_Y]
            have hXinv : pauliX1⁻¹ = pauliX1 := pauliAxis_inv 0
            rw [hXinv]
            have hcheck : (pauliX1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliX1 *
                (pauliZ1 * pauliExpPiDiv4 1)) * pauliExpPiDiv4 0 =
                pauliExpPiDiv4 0 * (scalarGate (-Complex.I) (by simp) * pauliZ1) := by
              ext u v; rw [fin1_eq_const u, fin1_eq_const v]
              simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
                Matrix.mul_apply, sum_fin1_bool, Matrix.smul_apply, smul_eq_mul]
              cases u 0
              · cases v 0 <;> apply Complex.ext <;>
                  simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry,
                    pauliZ1_entry] <;>
                  linear_combination (-Real.sqrt 2 / 4) * hsq2_re
              · cases v 0 <;> apply Complex.ext <;>
                  simp [pauliAxis, pauliExpPiDiv4_entry, pauliX1_entry, pauliY1_entry,
                    pauliZ1_entry] <;>
                  linear_combination (1 / 2 : ℝ) * hsq2_re
            calc pauliX1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliX1 * (pauliZ1 * pauliExpPiDiv4 1)
                = ((pauliX1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliX1 *
                    (pauliZ1 * pauliExpPiDiv4 1)) * pauliExpPiDiv4 0) * (pauliExpPiDiv4 0)⁻¹ := by
                      group
              _ = pauliExpPiDiv4 0 * (scalarGate (-Complex.I) (by simp) * pauliZ1) *
                    (pauliExpPiDiv4 0)⁻¹ := by rw [hcheck]
          rw [hconj_X, ← onLastGate_conj_multiControlledGate]
          refine InCliffordLevel.conj_clifford ?_
            (pauliExpPiDiv4_mem_cliffordLevel_two 0).onLastGate
          rw [multiControlledGate_succ_eq_iterControlledGate]
          have hdiag2 : IsDiagGate (controlledGate (scalarGate (-Complex.I) (by simp) * pauliZ1)) :=
            (IsDiagGate.mul (fun u v huv ↦ by simp [huv])
              (isDiagGate_pauliZ _)).controlledGate
          exact iterControlledGate_climb m _ hdiag2 (by simp [controlledGate_eq_directSum,
            directSum_apply, bit_zero]) controlled_negI_Z_mem_cliffordLevel_two
        · -- Pt = XZ: (XZ)⁻¹ H (XZ) H = Y H Y H = -1
          have hPtXZ : Pt = scalarGate (-Complex.I) (by simp) * pauliY1 := by
            have hP : Pt = pauliStringGate (fun _ ↦ true) (fun _ ↦ true) := by simp [Pt, haL, hbL]
            rw [hP, pauliY1_eq_scalar_mul]
            ext u v
            simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
              smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
          have hconj_XZ : Pt⁻¹ * Gate.hadamard * Pt * Gate.hadamard = negGate 1 := by
            have hconjY : Pt⁻¹ * Gate.hadamard * Pt = pauliY1 * Gate.hadamard * pauliY1 := by
              have hYinv : pauliY1⁻¹ = pauliY1 := pauliAxis_inv 1
              rw [hPtXZ, _root_.mul_inv_rev, hYinv]
              have hsc_cancel : (scalarGate (ι := Fin 1) (-Complex.I) (by simp))⁻¹ *
                  Gate.hadamard * scalarGate (-Complex.I) (by simp) = Gate.hadamard := by
                have hcomm : Gate.hadamard * scalarGate (-Complex.I) (by simp) =
                    scalarGate (-Complex.I) (by simp) * Gate.hadamard := by
                  ext u v; simp [MulMemClass.coe_mul]
                rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
              calc pauliY1 * (scalarGate (-Complex.I) (by simp))⁻¹ * Gate.hadamard *
                    (scalarGate (-Complex.I) (by simp) * pauliY1)
                  = pauliY1 * ((scalarGate (-Complex.I) (by simp))⁻¹ * Gate.hadamard *
                    scalarGate (-Complex.I) (by simp)) * pauliY1 := by group
                _ = pauliY1 * Gate.hadamard * pauliY1 := by rw [hsc_cancel]
            have hYHY : pauliY1 * Gate.hadamard * pauliY1 = negGate Gate.hadamard := by
              rw [← pauliZ1_mul_pauliExpPiDiv4_Y]
              have hRY : pauliExpPiDiv4 1 * pauliY1 = pauliY1 * pauliExpPiDiv4 1 := by
                have hcs : pauliExpPiDiv4 1 * pauliY1 * (pauliExpPiDiv4 1)⁻¹ = pauliY1 :=
                  pauliExpPiDiv4_conj_self 1
                calc pauliExpPiDiv4 1 * pauliY1
                    = (pauliExpPiDiv4 1 * pauliY1 * (pauliExpPiDiv4 1)⁻¹) *
                        pauliExpPiDiv4 1 := by group
                  _ = pauliY1 * pauliExpPiDiv4 1 := by rw [hcs]
              have hYZ : pauliY1 * pauliZ1 = negGate (pauliZ1 * pauliY1) :=
                pauliAxis_anticomm (a := 1) (b := 2) (by decide)
              have hYY : pauliY1 * pauliY1 = 1 := pauliAxis_mul_self 1
              calc pauliY1 * (pauliZ1 * pauliExpPiDiv4 1) * pauliY1
                  = (pauliY1 * pauliZ1) * (pauliExpPiDiv4 1 * pauliY1) := by group
                _ = negGate (pauliZ1 * pauliY1) * (pauliY1 * pauliExpPiDiv4 1) := by rw [hYZ, hRY]
                _ = negGate (pauliZ1 * (pauliY1 * pauliY1) * pauliExpPiDiv4 1) := by
                    ext u v; simp [coe_negGate, MulMemClass.coe_mul, Matrix.mul_assoc]
                _ = negGate (pauliZ1 * pauliExpPiDiv4 1) := by rw [hYY, mul_one]
            rw [hconjY, hYHY]
            have hnegH : negGate Gate.hadamard * Gate.hadamard =
                negGate (Gate.hadamard * Gate.hadamard) := by
              ext u v; simp [coe_negGate, MulMemClass.coe_mul]
            rw [hnegH, Gate.hadamard_mul_self]
          rw [hconj_XZ, multiControlledGate_succ_eq_iterControlledGate]
          have hCneg : controlledGate (negGate (1 : Gate 1)) = zFirstGate 1 := by
            rw [controlledGate_eq_directSum, zFirstGate_eq_directSum]
          rw [hCneg]
          have hZ1_diag : IsDiagGate (zFirstGate 1) := by
            intro u v huv; simp [zFirstGate_apply, huv]
          have hZ1_0 : (zFirstGate 1).1 0 0 = 1 := by
            simp [zFirstGate_apply, bit_zero, signVal_false]
          exact iterControlledGate_climb m (zFirstGate 1) hZ1_diag hZ1_0
            (isPauliGate_zFirstGate 1).inCliffordLevel_two
    · -- Lower bound: C^{m+1}(H) ∉ CH_{m+2}
      intro hmem
      have hconj : InCliffordLevel (m + 1)
          (multiControlledGate (m + 1) Gate.hadamard * xFirstGate (m + 1) *
            (multiControlledGate (m + 1) Gate.hadamard)⁻¹) :=
        (inCliffordLevel_succ_iff (by omega) _).mp hmem (xFirstGate (m + 1))
          (isPauliGate_xFirstGate (m + 1))
      rw [multiControlledGate, controlledGate_eq_directSum, directSum_conj_xFirstGate, one_mul,
        inv_one,
        mul_one, multiControlledGate_inv, hHinv] at hconj
      have hdiag := hconj.mul_pauli (isPauliGate_xFirstGate (m + 1))
      rw [mul_assoc, xFirstGate_mul_self, mul_one] at hdiag
      exact ih.2 (inCliffordLevel_of_directSum hdiag).2

/-- **Section 3 (Hadamard-like gates, `main.tex:276-280`)**: every $U \in \mathcal{S}_H$ has exact
order $2$, belongs to $\mathcal{CH}_2$, and for every $m \ge 0$, its $m$-controlled version
${\bf C}^m(U)$ lies strictly in $\mathcal{CH}_{m + 2} \setminus \mathcal{CH}_{m + 1}$. -/
theorem hadamardLikeSet_multiControlled_climb {U : Gate 1} (hU : U ∈ hadamardLikeSet) :
    InCliffordLevel 2 U ∧ orderOf U = 2 ∧
      ∀ m : ℕ, InCliffordLevel (m + 2) (multiControlledGate m U) ∧
        ¬ InCliffordLevel (m + 1) (multiControlledGate m U) := by
  rcases hadamardLikeSet_exists_clifford_conj hU with ⟨C, hC, rfl⟩
  have hH_ord : orderOf Gate.hadamard = 2 := counterexample_adx2_hadamard.2.1
  have hord : orderOf (C * Gate.hadamard * C⁻¹) = 2 := by
    have hsq : (C * Gate.hadamard * C⁻¹) ^ 2 = 1 := by
      rw [pow_two, show C * Gate.hadamard * C⁻¹ * (C * Gate.hadamard * C⁻¹) =
        C * (Gate.hadamard * Gate.hadamard) * C⁻¹ by group, Gate.hadamard_mul_self, mul_one,
        mul_inv_cancel]
    have hne : C * Gate.hadamard * C⁻¹ ≠ 1 := by
      intro h
      have hH1 : Gate.hadamard = 1 := by
        calc Gate.hadamard = C⁻¹ * (C * Gate.hadamard * C⁻¹) * C := by group
          _ = C⁻¹ * 1 * C := by rw [h]
          _ = 1 := by group
      rw [hH1, orderOf_one] at hH_ord; omega
    exact orderOf_eq_prime hsq hne
  refine ⟨hadamard_mem_cliffordLevel_two.conj_clifford hC, hord, fun m ↦ ?_⟩
  rw [← onLastGate_conj_multiControlledGate]
  constructor
  · exact (multiControlledGate_hadamard_climb m).1.conj_clifford hC.onLastGate
  · intro hmem
    have hback := hmem.conj_clifford hC.onLastGate.clifford_inv
    have heq : (onLastGate m C)⁻¹ * (onLastGate m C * multiControlledGate m Gate.hadamard *
        (onLastGate m C)⁻¹) * ((onLastGate m C)⁻¹)⁻¹ = multiControlledGate m Gate.hadamard := by
      group
    rw [heq] at hback
    exact (multiControlledGate_hadamard_climb m).2 hback

end SingleQubitPaulis

end Papers.arxiv_2410_04711
