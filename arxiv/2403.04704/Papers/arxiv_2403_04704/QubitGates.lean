module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei
   Zhang, Xin Wang, "Quantum Algorithm for Reversing Unknown Unitary Evolutions",
   arXiv:2403.04704, https://arxiv.org/abs/2403.04704. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2403_04704.ClockShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Basis States, `R_y(t)` Rotation, and Two-Argument Tunable Angle

This module provides the single-qubit computational basis states `ketBool`, rank-1 projectors
`projBool`, the $Y$-rotation gate `ryGate`, and the smooth two-argument angle `modAngle`
used in Lemma S6 (`main.tex:1102-1105`) and Remark 3 (`main.tex:1158-1160`) of `arXiv:2403.04704`.

## Main definitions

* `Papers.arxiv_2403_04704.ketBool`, `projBool`: computational basis vectors and projectors on
  `Bool`.
* `Papers.arxiv_2403_04704.ryGate`: single-qubit $Y$-rotation $R_y(t)$.
* `Papers.arxiv_2403_04704.modAngle`: two-argument angle
  $-2\arg(\sqrt{1-\alpha^2}\sin\theta + i\cos\theta)$.

## Main results

* `Papers.arxiv_2403_04704.ryGate_mem_unitaryGroup`: $R_y(t) \in U(2)$.
* `Papers.arxiv_2403_04704.pauliZ_mul_ryGate_neg_pi`: $Z R_y(-\pi) = X$.
* `Papers.arxiv_2403_04704.pauliZ_mul_ryGate_modAngle`: exact rotation identity for
  $Z R_y(\mathrm{modAngle}\;\alpha\;\theta)$ for all $\theta \in \mathbb{R}, \alpha \in [0, 1]$.
* `Papers.arxiv_2403_04704.modAngle_eq_paper_arctan`, `modAngle_one`: agreement with
  `main.tex:1105` on $\theta \in (0, \pi) \setminus \{\pi/2\}, \alpha \in [0, 1)$ and degeneration
  to $-\pi$ at $\alpha = 1, \cos\theta > 0$.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix

section QubitGates

/-- Computational basis state `|b⟩` on a single qubit `Bool` (`false` = `|0⟩`, `true` = `|1⟩`). -/
def ketBool (b : Bool) : Bool → ℂ :=
  fun c ↦ if c = b then 1 else 0

/-- Rank-1 computational basis projector `|b⟩⟨b|` on a single qubit `Bool`. -/
def projBool (b : Bool) : Matrix Bool Bool ℂ :=
  ketBra (ketBool b) (ketBool b)

/-- Single-qubit $Y$-rotation gate
$R_y(t) = \begin{pmatrix} \cos(t/2) & -\sin(t/2) \\ \sin(t/2) & \cos(t/2) \end{pmatrix}$. -/
noncomputable def ryGate (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos (t / 2) : ℂ)
    | false, true => -(Real.sin (t / 2) : ℂ)
    | true, false => (Real.sin (t / 2) : ℂ)
    | true, true => (Real.cos (t / 2) : ℂ)

/-- Two-argument angle $t(\alpha, \theta) = -2\arg(\sqrt{1-\alpha^2}\sin\theta + i\cos\theta)$
extending `main.tex:1105` smoothly to all $\theta \in \mathbb{R}$ and $\alpha \in [0, 1]$. -/
noncomputable def modAngle (α θ : ℝ) : ℝ :=
  -2 * Complex.arg ⟨Real.sqrt (1 - α ^ 2) * Real.sin θ, Real.cos θ⟩

@[simp]
theorem ketBool_apply (b c : Bool) : ketBool b c = if c = b then 1 else 0 := by
  rfl

@[simp]
theorem projBool_apply (b c d : Bool) :
    projBool b c d = if c = b ∧ d = b then 1 else 0 := by
  unfold projBool
  cases b <;> cases c <;> cases d <;> simp

@[simp]
theorem ryGate_apply_ff (t : ℝ) : ryGate t false false = (Real.cos (t / 2) : ℂ) := by rfl

@[simp]
theorem ryGate_apply_ft (t : ℝ) : ryGate t false true = -(Real.sin (t / 2) : ℂ) := by rfl

@[simp]
theorem ryGate_apply_tf (t : ℝ) : ryGate t true false = (Real.sin (t / 2) : ℂ) := by rfl

@[simp]
theorem ryGate_apply_tt (t : ℝ) : ryGate t true true = (Real.cos (t / 2) : ℂ) := by rfl

theorem projBool_mul_self (b : Bool) : projBool b * projBool b = projBool b := by
  ext c d
  cases b <;> cases c <;> cases d <;> simp [Matrix.mul_apply]

theorem projBool_mul_not (b : Bool) : projBool b * projBool (!b) = 0 := by
  ext c d
  cases b <;> cases c <;> cases d <;> simp [Matrix.mul_apply]

theorem projBool_add_not : projBool false + projBool true = 1 := by
  ext c d
  cases c <;> cases d <;> simp

theorem projBool_conjTranspose (b : Bool) : (projBool b)ᴴ = projBool b := by
  ext c d
  cases b <;> cases c <;> cases d <;> simp [Matrix.conjTranspose_apply]

theorem projBool_mulVec_self (b : Bool) : projBool b *ᵥ ketBool b = ketBool b := by
  ext c
  cases b <;> cases c <;> simp [Matrix.mulVec, dotProduct]

theorem projBool_mulVec_not (b : Bool) : projBool b *ᵥ ketBool (!b) = 0 := by
  ext c
  cases b <;> cases c <;> simp [Matrix.mulVec, dotProduct]

theorem projBool_mulVec_true_false : projBool true *ᵥ ketBool false = 0 :=
  projBool_mulVec_not true

theorem projBool_mulVec_false_true : projBool false *ᵥ ketBool true = 0 :=
  projBool_mulVec_not false

theorem pauliX_mulVec_ketBool (b : Bool) :
    Cslib.Quantum.pauliX *ᵥ ketBool b = ketBool (!b) := by
  ext c
  cases b <;> cases c <;> simp

theorem pauliX_mulVec_ketBool_false :
    Cslib.Quantum.pauliX *ᵥ ketBool false = ketBool true :=
  pauliX_mulVec_ketBool false

theorem pauliX_mulVec_ketBool_true :
    Cslib.Quantum.pauliX *ᵥ ketBool true = ketBool false :=
  pauliX_mulVec_ketBool true

theorem ryGate_mem_unitaryGroup (t : ℝ) : ryGate t ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have htrig : ((Real.cos (t / 2) : ℂ) ^ 2) + ((Real.sin (t / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  ext b c
  cases b <;> cases c
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, ryGate_apply_ff,
      ryGate_apply_ft, Complex.star_def, map_neg, Complex.conj_ofReal, Matrix.one_apply_eq]
    linear_combination htrig
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, ryGate_apply_ff,
      ryGate_apply_ft, ryGate_apply_tf, ryGate_apply_tt, Complex.star_def, Complex.conj_ofReal,
      Matrix.one_apply_ne Bool.false_ne_true]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, ryGate_apply_ff,
      ryGate_apply_ft, ryGate_apply_tf, ryGate_apply_tt, Complex.star_def, map_neg,
      Complex.conj_ofReal, Matrix.one_apply_ne Bool.false_ne_true.symm]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, ryGate_apply_tf,
      ryGate_apply_tt, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply_eq]
    linear_combination htrig

/-- `Z · R_y(-π) = X`, underlying Remark 3 (`main.tex:1158-1160`). -/
theorem pauliZ_mul_ryGate_neg_pi :
    Cslib.Quantum.pauliZ * ryGate (-Real.pi) = Cslib.Quantum.pauliX := by
  ext b c
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  cases b <;> cases c <;> simp [Matrix.mul_apply, hcos, hsin]

/-- For all `θ : ℝ` and `α ∈ [0, 1]`, the unitary `Z · R_y(modAngle α θ)` maps
`√(1 - α²) sin θ |0⟩ + cos θ |1⟩` to `√(1 - α² sin² θ) |0⟩`. -/
theorem pauliZ_mul_ryGate_modAngle (θ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (Cslib.Quantum.pauliZ * ryGate (modAngle α θ)) *ᵥ
      ((Real.sqrt (1 - α ^ 2) * Real.sin θ : ℂ) • ketBool false +
        (Real.cos θ : ℂ) • ketBool true) =
      (Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) : ℂ) • ketBool false := by
  set a : ℝ := Real.sqrt (1 - α ^ 2) * Real.sin θ
  set b : ℝ := Real.cos θ
  set z : ℂ := ⟨a, b⟩
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hnorm_sq : a ^ 2 + b ^ 2 = 1 - α ^ 2 * Real.sin θ ^ 2 := by
    have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1α
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    dsimp only [a, b]
    rw [mul_pow, hsq]
    linear_combination hsc
  have hnorm : ‖z‖ = Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (a * a + b * b) = Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2)
    rw [← sq, ← sq, hnorm_sq]
  have hhalf : modAngle α θ / 2 = -z.arg := by
    unfold modAngle
    change (-2 * z.arg) / 2 = -z.arg
    ring
  have hcos_arg : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have hsin_arg : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  have hcos_half : Real.cos (modAngle α θ / 2) = Real.cos z.arg := by
    rw [hhalf, Real.cos_neg]
  have hsin_half : Real.sin (modAngle α θ / 2) = -Real.sin z.arg := by
    rw [hhalf, Real.sin_neg]
  set v : Bool → ℂ := (a : ℂ) • ketBool false + (b : ℂ) • ketBool true
  have hv_eq :
      (Real.sqrt (1 - α ^ 2) * Real.sin θ : ℂ) • ketBool false +
        (Real.cos θ : ℂ) • ketBool true = v := by
    simp only [v, a, b, Complex.ofReal_mul]
  rw [hv_eq]
  ext c
  rw [← Matrix.mulVec_mulVec, Cslib.Quantum.pauliZ_mulVec]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_bool, ryGate_apply_ff, ryGate_apply_ft, v, Pi.add_apply, Pi.smul_apply,
      ketBool_apply, Bool.true_eq_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [← hnorm]
    have hcalc :
        -(Real.sin (modAngle α θ / 2) : ℂ) * (b : ℂ) +
          (Real.cos (modAngle α θ / 2) : ℂ) * (a : ℂ) =
        ((Real.cos z.arg * a + Real.sin z.arg * b : ℝ) : ℂ) := by
      rw [hcos_half, hsin_half]
      push_cast
      ring
    rw [hcalc]
    congr 1
    by_cases hz : ‖z‖ = 0
    · have hz0 : z = 0 := norm_eq_zero.mp hz
      have ha0 : a = 0 := by simpa [z] using congr_arg Complex.re hz0
      have hb0 : b = 0 := by simpa [z] using congr_arg Complex.im hz0
      simp [hz, ha0, hb0]
    · have h1 : Real.cos z.arg * a + Real.sin z.arg * b =
          ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by
        rw [← hcos_arg, ← hsin_arg]; ring
      rw [h1, Real.cos_sq_add_sin_sq, mul_one]
  · simp only [↓reduceIte, neg_mul, one_mul, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      ryGate_apply_tf, ryGate_apply_tt, v, Pi.add_apply, Pi.smul_apply, ketBool_apply,
      Bool.false_eq_true, Bool.true_eq_false, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    have hcalc :
        -((Real.cos (modAngle α θ / 2) : ℂ) * (b : ℂ) +
          (Real.sin (modAngle α θ / 2) : ℂ) * (a : ℂ)) =
        ((-(-Real.sin z.arg * a + Real.cos z.arg * b) : ℝ) : ℂ) := by
      rw [hcos_half, hsin_half]
      push_cast
      ring
    rw [hcalc, Complex.ofReal_eq_zero]
    rw [← hcos_arg, ← hsin_arg]
    ring

/-- On `θ ∈ (0, π) \ {π / 2}` and `α ∈ [0, 1)`, `modAngle α θ` agrees verbatim with the paper's
formula `-2 * arctan(1 / (tan θ * √(1 - α²)))` (`main.tex:1105`). -/
theorem modAngle_eq_paper_arctan {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hθhalf : θ ≠ Real.pi / 2) :
    modAngle α θ = -2 * Real.arctan (1 / (Real.tan θ * Real.sqrt (1 - α ^ 2))) := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr h1α
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcos_ne : Real.cos θ ≠ 0 := by
    intro hcos
    rcases lt_or_gt_of_ne hθhalf with hlt | hgt
    · exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩) hcos
    · exact ne_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])) hcos
  set z : ℂ := ⟨Real.sqrt (1 - α ^ 2) * Real.sin θ, Real.cos θ⟩
  have hre : 0 < z.re := mul_pos hsqrt hsin
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have : z.re = 0 := by simp [h0]
    linarith
  have hcos_arg_pos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hz_ne]
    exact div_pos hre (norm_pos_iff.mpr hz_ne)
  have harg_lt : z.arg < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hle_pi : z.arg ≤ Real.pi := Complex.arg_le_pi z
    rcases eq_or_lt_of_le hge with hEq | hLt
    · rw [← hEq, Real.cos_pi_div_two] at hcos_arg_pos
      linarith
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt hLt (by linarith [Real.pi_pos])
      linarith
  have harg_gt : -(Real.pi / 2) < z.arg := by
    by_contra hle
    push Not at hle
    have hgt_neg_pi : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    rcases eq_or_lt_of_le hle with hEq | hLt
    · rw [hEq, Real.cos_neg, Real.cos_pi_div_two] at hcos_arg_pos
      linarith
    · have h1 : Real.pi / 2 < -z.arg := by linarith
      have h2 : -z.arg < Real.pi := by linarith
      have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [Real.pi_pos])
      rw [Real.cos_neg] at this
      linarith
  have harg_eq : z.arg = Real.arctan (z.im / z.re) := by
    rw [← Complex.tan_arg z, Real.arctan_tan harg_gt harg_lt]
  unfold modAngle
  change -2 * z.arg = _
  rw [harg_eq]
  congr 2
  change Real.cos θ / (Real.sqrt (1 - α ^ 2) * Real.sin θ) =
    1 / (Real.tan θ * Real.sqrt (1 - α ^ 2))
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- At `α = 1` and `cos θ > 0`, `modAngle 1 θ = -π`. -/
theorem modAngle_one {θ : ℝ} (hcos : 0 < Real.cos θ) :
    modAngle 1 θ = -Real.pi := by
  unfold modAngle
  have harg : (⟨Real.sqrt (1 - (1 : ℝ) ^ 2) * Real.sin θ, Real.cos θ⟩ : ℂ).arg = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, hcos⟩
  rw [harg]
  ring

end QubitGates

end Papers.arxiv_2403_04704
