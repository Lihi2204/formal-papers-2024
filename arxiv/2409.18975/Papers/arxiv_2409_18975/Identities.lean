module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Morales, "Unrestricted modified
   third-order Jacobsthal quaternions", arXiv:2409.18975 (v1), https://arxiv.org/abs/2409.18975v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion
public import Papers.arxiv_2409_18975.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Identities for Unrestricted Modified Third-Order Jacobsthal Quaternions

Definitions of the unrestricted modified third-order Jacobsthal quaternions
`\mathcal{QK}_n^{(a,b,c)}`, characteristic quaternions `\Theta`, `\Phi_1`, `\Phi_2`, periodic
quaternions `\mathcal{QM}_n^{(a,b,c)}`, and formalizations of Theorems 2.2, 2.3 (Binet-like
formula), 2.4 (negative indices), 2.5 (norm), and 2.8 (Cassini-like identity) from Gamaliel
Morales, *Unrestricted modified third-order Jacobsthal quaternions* (`arXiv:2409.18975v1`,
Section 2).

## Main declarations

* `Papers.arxiv_2409_18975.unrestrictedModJacobsthalQuat`: `\mathcal{QK}_n^{(a,b,c)} ∈ ℍ[ℝ]`.
* `Papers.arxiv_2409_18975.thetaQuat`, `phi1Quat`, `phi2Quat`, `unrestrictedModPeriodQuat`:
  characteristic quaternions `\Theta`, `\Phi_1`, `\Phi_2`, and `\mathcal{QM}_n^{(a,b,c)}`.
* `Papers.arxiv_2409_18975.unrestrictedModJacobsthalQuat_add_three` and
  `unrestrictedModJacobsthalQuat_linear_rec`: Theorem 2.2.
* `Papers.arxiv_2409_18975.unrestrictedModJacobsthalQuat_binet`: Theorem 2.3.
* `Papers.arxiv_2409_18975.unrestrictedModJacobsthalQuat_neg`: Theorem 2.4.
* `Papers.arxiv_2409_18975.normSq_unrestrictedModJacobsthalQuat`: Theorem 2.5 (repaired).
* `Papers.arxiv_2409_18975.cassini_unrestrictedModJacobsthalQuat`: Theorem 2.8.

## Source correspondence

* `modified.quaternions.tex` lines 150–160: Definition 2.1 and special cases.
* `modified.quaternions.tex` lines 164–174: Theorem 2.2.
* `modified.quaternions.tex` lines 187–194: Theorem 2.3 (Binet-like formula).
* `modified.quaternions.tex` lines 212–219: Theorem 2.4 (negative indices).
* `modified.quaternions.tex` lines 239–246: Theorem 2.5 (norm formula).
* `modified.quaternions.tex` lines 319–363: Theorem 2.8 (Cassini-like identity) and auxiliary
  decomposition of `\mathcal{QM}_n^{(a,b,c)}`.

## Formalization Notes

* Section 2 special cases (lines 156–158): setting `b = c = -n` yields `K_0^{(3)} = 3` in the `j, k`
  components rather than `0`; exact formulas are proved in `unrestrictedModJacobsthalQuat_neg_self`,
  `unrestrictedModJacobsthalQuat_neg_bc`, and `unrestrictedModJacobsthalQuat_one_neg_bc`.
* Theorem 2.5 (line 243): the printed coefficient of `M_{n-1}` includes a spurious leading `1 +`
  corresponding to `X_0 = 0`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18975

open scoped Quaternion

/-! ### Definition 2.1 and characteristic quaternions -/

/-- The unrestricted modified third-order Jacobsthal quaternion
`\mathcal{QK}_n^{(a,b,c)} = K_n^{(3)} + K_{n+a}^{(3)} \mathbf{i} + K_{n+b}^{(3)} \mathbf{j} +
K_{n+c}^{(3)} \mathbf{k}` in `ℍ[ℝ]` (Definition 2.1). -/
noncomputable def unrestrictedModJacobsthalQuat (a b c n : ℤ) : ℍ[ℝ] :=
  ⟨modThirdOrderJacobsthal n, modThirdOrderJacobsthal (n + a),
    modThirdOrderJacobsthal (n + b), modThirdOrderJacobsthal (n + c)⟩

/-- The characteristic quaternion `\Theta = 1 + 2^a \mathbf{i} + 2^b \mathbf{j} + 2^c \mathbf{k}`
in `ℍ[ℝ]`. -/
noncomputable def thetaQuat (a b c : ℤ) : ℍ[ℝ] :=
  ⟨1, (2 : ℝ) ^ a, (2 : ℝ) ^ b, (2 : ℝ) ^ c⟩

/-- The periodic residual quaternion
`\mathcal{QM}_n^{(a,b,c)} = M_n + M_{n+a} \mathbf{i} + M_{n+b} \mathbf{j} + M_{n+c} \mathbf{k}`
in `ℍ[ℝ]`. -/
def unrestrictedModPeriodQuat (a b c n : ℤ) : ℍ[ℝ] :=
  ⟨(modJacobsthalPeriod n : ℝ), (modJacobsthalPeriod (n + a) : ℝ),
    (modJacobsthalPeriod (n + b) : ℝ), (modJacobsthalPeriod (n + c) : ℝ)⟩

/-- Canonical embedding `ℍ[ℝ] →+* ℍ[ℂ]` induced coordinatewise by `Complex.ofRealHom`. -/
noncomputable def realToComplexQuat : ℍ[ℝ] →+* ℍ[ℂ] :=
  Quaternion.mapRingHom Complex.ofRealHom

/-- The first complex characteristic quaternion
`\Phi_1 = 1 + \omega_1^a \mathbf{i} + \omega_1^b \mathbf{j} + \omega_1^c \mathbf{k}` in `ℍ[ℂ]`. -/
noncomputable def phi1Quat (a b c : ℤ) : ℍ[ℂ] :=
  ⟨1, omega1 ^ a, omega1 ^ b, omega1 ^ c⟩

/-- The second complex characteristic quaternion
`\Phi_2 = 1 + \omega_2^a \mathbf{i} + \omega_2^b \mathbf{j} + \omega_2^c \mathbf{k}` in `ℍ[ℂ]`. -/
noncomputable def phi2Quat (a b c : ℤ) : ℍ[ℂ] :=
  ⟨1, omega2 ^ a, omega2 ^ b, omega2 ^ c⟩

@[simp] theorem unrestrictedModJacobsthalQuat_re (a b c n : ℤ) :
    (unrestrictedModJacobsthalQuat a b c n).re = modThirdOrderJacobsthal n := rfl
@[simp] theorem unrestrictedModJacobsthalQuat_imI (a b c n : ℤ) :
    (unrestrictedModJacobsthalQuat a b c n).imI = modThirdOrderJacobsthal (n + a) := rfl
@[simp] theorem unrestrictedModJacobsthalQuat_imJ (a b c n : ℤ) :
    (unrestrictedModJacobsthalQuat a b c n).imJ = modThirdOrderJacobsthal (n + b) := rfl
@[simp] theorem unrestrictedModJacobsthalQuat_imK (a b c n : ℤ) :
    (unrestrictedModJacobsthalQuat a b c n).imK = modThirdOrderJacobsthal (n + c) := rfl

@[simp] theorem thetaQuat_re (a b c : ℤ) : (thetaQuat a b c).re = 1 := rfl
@[simp] theorem thetaQuat_imI (a b c : ℤ) : (thetaQuat a b c).imI = (2 : ℝ) ^ a := rfl
@[simp] theorem thetaQuat_imJ (a b c : ℤ) : (thetaQuat a b c).imJ = (2 : ℝ) ^ b := rfl
@[simp] theorem thetaQuat_imK (a b c : ℤ) : (thetaQuat a b c).imK = (2 : ℝ) ^ c := rfl

@[simp] theorem unrestrictedModPeriodQuat_re (a b c n : ℤ) :
    (unrestrictedModPeriodQuat a b c n).re = (modJacobsthalPeriod n : ℝ) := rfl
@[simp] theorem unrestrictedModPeriodQuat_imI (a b c n : ℤ) :
    (unrestrictedModPeriodQuat a b c n).imI = (modJacobsthalPeriod (n + a) : ℝ) := rfl
@[simp] theorem unrestrictedModPeriodQuat_imJ (a b c n : ℤ) :
    (unrestrictedModPeriodQuat a b c n).imJ = (modJacobsthalPeriod (n + b) : ℝ) := rfl
@[simp] theorem unrestrictedModPeriodQuat_imK (a b c n : ℤ) :
    (unrestrictedModPeriodQuat a b c n).imK = (modJacobsthalPeriod (n + c) : ℝ) := rfl

@[simp] theorem phi1Quat_re (a b c : ℤ) : (phi1Quat a b c).re = 1 := rfl
@[simp] theorem phi1Quat_imI (a b c : ℤ) : (phi1Quat a b c).imI = omega1 ^ a := rfl
@[simp] theorem phi1Quat_imJ (a b c : ℤ) : (phi1Quat a b c).imJ = omega1 ^ b := rfl
@[simp] theorem phi1Quat_imK (a b c : ℤ) : (phi1Quat a b c).imK = omega1 ^ c := rfl

@[simp] theorem phi2Quat_re (a b c : ℤ) : (phi2Quat a b c).re = 1 := rfl
@[simp] theorem phi2Quat_imI (a b c : ℤ) : (phi2Quat a b c).imI = omega2 ^ a := rfl
@[simp] theorem phi2Quat_imJ (a b c : ℤ) : (phi2Quat a b c).imJ = omega2 ^ b := rfl
@[simp] theorem phi2Quat_imK (a b c : ℤ) : (phi2Quat a b c).imK = omega2 ^ c := rfl

@[simp] theorem realToComplexQuat_re (q : ℍ[ℝ]) : (realToComplexQuat q).re = (q.re : ℂ) := rfl
@[simp] theorem realToComplexQuat_imI (q : ℍ[ℝ]) : (realToComplexQuat q).imI = (q.imI : ℂ) := rfl
@[simp] theorem realToComplexQuat_imJ (q : ℍ[ℝ]) : (realToComplexQuat q).imJ = (q.imJ : ℂ) := rfl
@[simp] theorem realToComplexQuat_imK (q : ℍ[ℝ]) : (realToComplexQuat q).imK = (q.imK : ℂ) := rfl

/-- `realToComplexQuat` intertwines real scalar multiplication with complex scalar
multiplication. -/
@[simp] theorem realToComplexQuat_smul (r : ℝ) (q : ℍ[ℝ]) :
    realToComplexQuat (r • q) = (r : ℂ) • realToComplexQuat q := by
  ext <;> simp

/-- `realToComplexQuat` is injective. -/
theorem realToComplexQuat_injective : Function.Injective realToComplexQuat := by
  intro p q h
  ext
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.re h)
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.imI h)
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.imJ h)
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.imK h)

/-- Basis expansion of `\mathcal{QK}_n^{(a,b,c)}` in `{1, i, j, k}` (Definition 2.1). -/
theorem unrestrictedModJacobsthalQuat_eq_basis (a b c n : ℤ) :
    unrestrictedModJacobsthalQuat a b c n =
      (modThirdOrderJacobsthal n : ℍ[ℝ]) +
        (modThirdOrderJacobsthal (n + a) : ℍ[ℝ]) * quatI +
        (modThirdOrderJacobsthal (n + b) : ℍ[ℝ]) * quatJ +
        (modThirdOrderJacobsthal (n + c) : ℍ[ℝ]) * quatK :=
  eq_re_add_im_basis (unrestrictedModJacobsthalQuat a b c n)

/-- Basis expansion of `\Theta` in `{1, i, j, k}`. -/
theorem thetaQuat_eq_basis (a b c : ℤ) :
    thetaQuat a b c =
      1 + ((2 : ℝ) ^ a : ℍ[ℝ]) * quatI +
        ((2 : ℝ) ^ b : ℍ[ℝ]) * quatJ + ((2 : ℝ) ^ c : ℍ[ℝ]) * quatK := by
  simpa using eq_re_add_im_basis (thetaQuat a b c)

/-- Basis expansion of `\Phi_1` in `{1, i, j, k}`. -/
theorem phi1Quat_eq_basis (a b c : ℤ) :
    phi1Quat a b c =
      1 + ((omega1 ^ a : ℂ) : ℍ[ℂ]) * quatI +
        ((omega1 ^ b : ℂ) : ℍ[ℂ]) * quatJ + ((omega1 ^ c : ℂ) : ℍ[ℂ]) * quatK := by
  simpa using eq_re_add_im_basis (phi1Quat a b c)

/-- Basis expansion of `\Phi_2` in `{1, i, j, k}`. -/
theorem phi2Quat_eq_basis (a b c : ℤ) :
    phi2Quat a b c =
      1 + ((omega2 ^ a : ℂ) : ℍ[ℂ]) * quatI +
        ((omega2 ^ b : ℂ) : ℍ[ℂ]) * quatJ + ((omega2 ^ c : ℂ) : ℍ[ℂ]) * quatK := by
  simpa using eq_re_add_im_basis (phi2Quat a b c)

/-- Exact evaluation for `a = b = c = -n`:
`\mathcal{QK}_n^{(-n,-n,-n)} = K_n^{(3)} + 3 \mathbf{i} + 3 \mathbf{j} + 3 \mathbf{k}`
(Section 2, repaired from `K_n^{(3)}` since `K_0^{(3)} = 3`). -/
theorem unrestrictedModJacobsthalQuat_neg_self (n : ℤ) :
    unrestrictedModJacobsthalQuat (-n) (-n) (-n) n =
      (modThirdOrderJacobsthal n : ℍ[ℝ]) + ((3 : ℝ) : ℍ[ℝ]) * quatI +
        ((3 : ℝ) : ℍ[ℝ]) * quatJ + ((3 : ℝ) : ℍ[ℝ]) * quatK := by
  ext <;> simp

/-- Exact evaluation for `b = c = -n`:
`\mathcal{QK}_n^{(a,-n,-n)} = K_n^{(3)} + K_{n+a}^{(3)} \mathbf{i} + 3 \mathbf{j} + 3 \mathbf{k}`
(Section 2, repaired since `K_0^{(3)} = 3`). -/
theorem unrestrictedModJacobsthalQuat_neg_bc (a n : ℤ) :
    unrestrictedModJacobsthalQuat a (-n) (-n) n =
      (modThirdOrderJacobsthal n : ℍ[ℝ]) +
        (modThirdOrderJacobsthal (n + a) : ℍ[ℝ]) * quatI +
        ((3 : ℝ) : ℍ[ℝ]) * quatJ + ((3 : ℝ) : ℍ[ℝ]) * quatK := by
  ext <;> simp

/-- Exact evaluation for `a = 1, b = c = -n`:
`\mathcal{QK}_n^{(1,-n,-n)} = K_n^{(3)} + K_{n+1}^{(3)} \mathbf{i} + 3 \mathbf{j} + 3 \mathbf{k}`
(Section 2, repaired since `K_0^{(3)} = 3`). -/
theorem unrestrictedModJacobsthalQuat_one_neg_bc (n : ℤ) :
    unrestrictedModJacobsthalQuat 1 (-n) (-n) n =
      (modThirdOrderJacobsthal n : ℍ[ℝ]) +
        (modThirdOrderJacobsthal (n + 1) : ℍ[ℝ]) * quatI +
        ((3 : ℝ) : ℍ[ℝ]) * quatJ + ((3 : ℝ) : ℍ[ℝ]) * quatK :=
  unrestrictedModJacobsthalQuat_neg_bc 1 n

/-- Specialization `a = 1, b = 2, c = 3`:
`\mathcal{QK}_n^{(1,2,3)} = K_n^{(3)} + K_{n+1}^{(3)} \mathbf{i} + K_{n+2}^{(3)} \mathbf{j} +
K_{n+3}^{(3)} \mathbf{k}` (Section 2). -/
theorem unrestrictedModJacobsthalQuat_one_two_three (n : ℤ) :
    unrestrictedModJacobsthalQuat 1 2 3 n =
      (modThirdOrderJacobsthal n : ℍ[ℝ]) +
        (modThirdOrderJacobsthal (n + 1) : ℍ[ℝ]) * quatI +
        (modThirdOrderJacobsthal (n + 2) : ℍ[ℝ]) * quatJ +
        (modThirdOrderJacobsthal (n + 3) : ℍ[ℝ]) * quatK :=
  unrestrictedModJacobsthalQuat_eq_basis 1 2 3 n

/-! ### Theorem 2.2: Recurrence relations -/

/-- Additive recurrence
`\mathcal{QK}_{n+3}^{(a,b,c)} = \mathcal{QK}_n^{(a,b,c)} + 7 \cdot 2^n \Theta`
(Theorem 2.2). -/
theorem unrestrictedModJacobsthalQuat_add_three (a b c n : ℤ) :
    unrestrictedModJacobsthalQuat a b c (n + 3) =
      unrestrictedModJacobsthalQuat a b c n + (7 * (2 : ℝ) ^ n) • thetaQuat a b c := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  ext
  · simp [modThirdOrderJacobsthal_add_three]
  · simp [show n + 3 + a = (n + a) + 3 by ring, modThirdOrderJacobsthal_add_three,
      zpow_add₀ h2]; ring
  · simp [show n + 3 + b = (n + b) + 3 by ring, modThirdOrderJacobsthal_add_three,
      zpow_add₀ h2]; ring
  · simp [show n + 3 + c = (n + c) + 3 by ring, modThirdOrderJacobsthal_add_three,
      zpow_add₀ h2]; ring

/-- Three-term linear recurrence
`\mathcal{QK}_{n+3}^{(a,b,c)} = \mathcal{QK}_{n+2}^{(a,b,c)} + \mathcal{QK}_{n+1}^{(a,b,c)} +
2 \mathcal{QK}_n^{(a,b,c)}` (Theorem 2.2). -/
theorem unrestrictedModJacobsthalQuat_linear_rec (a b c n : ℤ) :
    unrestrictedModJacobsthalQuat a b c (n + 3) =
      unrestrictedModJacobsthalQuat a b c (n + 2) +
        unrestrictedModJacobsthalQuat a b c (n + 1) +
        (2 : ℝ) • unrestrictedModJacobsthalQuat a b c n := by
  ext
  · simp [modThirdOrderJacobsthal_linear_rec]
  · simp [show n + 3 + a = (n + a) + 3 by ring, show n + 2 + a = (n + a) + 2 by ring,
      show n + 1 + a = (n + a) + 1 by ring, modThirdOrderJacobsthal_linear_rec]
  · simp [show n + 3 + b = (n + b) + 3 by ring, show n + 2 + b = (n + b) + 2 by ring,
      show n + 1 + b = (n + b) + 1 by ring, modThirdOrderJacobsthal_linear_rec]
  · simp [show n + 3 + c = (n + c) + 3 by ring, show n + 2 + c = (n + c) + 2 by ring,
      show n + 1 + c = (n + c) + 1 by ring, modThirdOrderJacobsthal_linear_rec]

/-! ### Theorem 2.3: Binet-like formula -/

/-- Decomposition `\mathcal{QK}_n^{(a,b,c)} = 2^n \Theta + \mathcal{QM}_n^{(a,b,c)}` in `ℍ[ℝ]`
(Theorem 2.3). -/
theorem unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add (a b c n : ℤ) :
    unrestrictedModJacobsthalQuat a b c n =
      ((2 : ℝ) ^ n) • thetaQuat a b c + unrestrictedModPeriodQuat a b c n := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  ext
  · simp [modThirdOrderJacobsthal_def]
  · simp [modThirdOrderJacobsthal_def, zpow_add₀ h2]
  · simp [modThirdOrderJacobsthal_def, zpow_add₀ h2]
  · simp [modThirdOrderJacobsthal_def, zpow_add₀ h2]

/-- Binet representation
`\mathcal{QM}_n^{(a,b,c)} = \omega_1^n \Phi_1 + \omega_2^n \Phi_2` in `ℍ[ℂ]`
(Theorem 2.3). -/
theorem realToComplexQuat_unrestrictedModPeriodQuat (a b c n : ℤ) :
    realToComplexQuat (unrestrictedModPeriodQuat a b c n) =
      (omega1 ^ n) • phi1Quat a b c + (omega2 ^ n) • phi2Quat a b c := by
  ext
  · simp [← omega1_zpow_add_omega2_zpow]
  · simp [← omega1_zpow_add_omega2_zpow, zpow_add₀ omega1_ne_zero, zpow_add₀ omega2_ne_zero]
  · simp [← omega1_zpow_add_omega2_zpow, zpow_add₀ omega1_ne_zero, zpow_add₀ omega2_ne_zero]
  · simp [← omega1_zpow_add_omega2_zpow, zpow_add₀ omega1_ne_zero, zpow_add₀ omega2_ne_zero]

/-- Complete Binet-like formula
`\mathcal{QK}_n^{(a,b,c)} = 2^n \Theta + \omega_1^n \Phi_1 + \omega_2^n \Phi_2` in `ℍ[ℂ]`
(Theorem 2.3). -/
theorem unrestrictedModJacobsthalQuat_binet (a b c n : ℤ) :
    realToComplexQuat (unrestrictedModJacobsthalQuat a b c n) =
      ((2 : ℂ) ^ n) • realToComplexQuat (thetaQuat a b c) +
        (omega1 ^ n) • phi1Quat a b c + (omega2 ^ n) • phi2Quat a b c := by
  rw [unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add, map_add,
    realToComplexQuat_smul, Complex.ofReal_zpow,
    realToComplexQuat_unrestrictedModPeriodQuat, ← add_assoc]
  norm_num

/-! ### Theorem 2.4: Negative indices -/

/-- Auxiliary identity `M_{n - k} = -X_{k - 1} M_n + X_k M_{n - 1}` for `n, k ∈ ℤ`. -/
private theorem modJacobsthalPeriod_sub (n k : ℤ) :
    modJacobsthalPeriod (n - k) =
      -(modJacobsthalAux (k - 1)) * modJacobsthalPeriod n +
        modJacobsthalAux k * modJacobsthalPeriod (n - 1) := by
  have h := modJacobsthalPeriod_add n (-k)
  have h1 : -k + 1 = -(k - 1) := by ring
  rw [← sub_eq_add_neg, h1, modJacobsthalAux_neg, modJacobsthalAux_neg] at h
  linarith

/-- Formula for `\mathcal{QK}_{-n}^{(a,b,c)}` at negative indices (Theorem 2.4). -/
theorem unrestrictedModJacobsthalQuat_neg (a b c n : ℤ) :
    unrestrictedModJacobsthalQuat a b c (-n) =
      ((2 : ℝ) ^ (-n)) • thetaQuat a b c +
        (modJacobsthalPeriod n : ℝ) •
          ⟨1, -(modJacobsthalAux (a - 1) : ℝ), -(modJacobsthalAux (b - 1) : ℝ),
            -(modJacobsthalAux (c - 1) : ℝ)⟩ +
        (modJacobsthalPeriod (n - 1) : ℝ) •
          ⟨0, (modJacobsthalAux a : ℝ), (modJacobsthalAux b : ℝ), (modJacobsthalAux c : ℝ)⟩ := by
  rw [unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add, add_assoc]
  congr 1
  have ha : -n + a = -(n - a) := by ring
  have hb : -n + b = -(n - b) := by ring
  have hc : -n + c = -(n - c) := by ring
  ext
  · simp
  · simp only [unrestrictedModPeriodQuat_imI, ha, modJacobsthalPeriod_neg,
      modJacobsthalPeriod_sub n a, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
    ring
  · simp only [unrestrictedModPeriodQuat_imJ, hb, modJacobsthalPeriod_neg,
      modJacobsthalPeriod_sub n b, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
    ring
  · simp only [unrestrictedModPeriodQuat_imK, hc, modJacobsthalPeriod_neg,
      modJacobsthalPeriod_sub n c, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
    ring

/-! ### Theorem 2.5: Norm formula -/

/-- Intermediate norm expansion for `\mathcal{QK}_n^{(a,b,c)}` (proof of Theorem 2.5). -/
theorem normSq_unrestrictedModJacobsthalQuat_expand (a b c n : ℤ) :
    Quaternion.normSq (unrestrictedModJacobsthalQuat a b c n) =
      (2 : ℝ) ^ (2 * n) * Quaternion.normSq (thetaQuat a b c) +
        (2 : ℝ) ^ (n + 1) * ((modJacobsthalPeriod n : ℝ) +
          (2 : ℝ) ^ a * (modJacobsthalPeriod (n + a) : ℝ) +
          (2 : ℝ) ^ b * (modJacobsthalPeriod (n + b) : ℝ) +
          (2 : ℝ) ^ c * (modJacobsthalPeriod (n + c) : ℝ)) +
        ((modJacobsthalPeriod n : ℝ) ^ 2 + (modJacobsthalPeriod (n + a) : ℝ) ^ 2 +
          (modJacobsthalPeriod (n + b) : ℝ) ^ 2 + (modJacobsthalPeriod (n + c) : ℝ) ^ 2) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [unrestrictedModJacobsthalQuat_re, unrestrictedModJacobsthalQuat_imI,
    unrestrictedModJacobsthalQuat_imJ, unrestrictedModJacobsthalQuat_imK,
    thetaQuat_re, thetaQuat_imI, thetaQuat_imJ, thetaQuat_imK, modThirdOrderJacobsthal_def]
  have hp2n : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [two_mul, zpow_add₀ h2, sq]
  have hpn1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
    rw [zpow_add₀ h2, zpow_one]; ring
  rw [zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2, hp2n, hpn1]
  ring

/-- Repaired norm formula for `\mathcal{QK}_n^{(a,b,c)}` (Theorem 2.5; removing the spurious
leading `1 +` in the `M_{n-1}` coefficient since `X_0 = 0`). -/
theorem normSq_unrestrictedModJacobsthalQuat (a b c n : ℤ) :
    Quaternion.normSq (unrestrictedModJacobsthalQuat a b c n) =
      (2 : ℝ) ^ (2 * n) * Quaternion.normSq (thetaQuat a b c) +
        (2 : ℝ) ^ (n + 1) * (modJacobsthalPeriod n : ℝ) *
          (1 + (2 : ℝ) ^ a * (modJacobsthalAux (a + 1) : ℝ) +
            (2 : ℝ) ^ b * (modJacobsthalAux (b + 1) : ℝ) +
            (2 : ℝ) ^ c * (modJacobsthalAux (c + 1) : ℝ)) -
        (2 : ℝ) ^ (n + 1) * (modJacobsthalPeriod (n - 1) : ℝ) *
          ((2 : ℝ) ^ a * (modJacobsthalAux a : ℝ) +
            (2 : ℝ) ^ b * (modJacobsthalAux b : ℝ) +
            (2 : ℝ) ^ c * (modJacobsthalAux c : ℝ)) +
        (modJacobsthalPeriod (2 * n) : ℝ) + (modJacobsthalPeriod (2 * (n + a)) : ℝ) +
        (modJacobsthalPeriod (2 * (n + b)) : ℝ) + (modJacobsthalPeriod (2 * (n + c)) : ℝ) + 8 := by
  rw [normSq_unrestrictedModJacobsthalQuat_expand]
  have hMa : (modJacobsthalPeriod (n + a) : ℝ) =
      (modJacobsthalAux (a + 1) : ℝ) * (modJacobsthalPeriod n : ℝ) -
        (modJacobsthalAux a : ℝ) * (modJacobsthalPeriod (n - 1) : ℝ) := by
    exact_mod_cast modJacobsthalPeriod_add n a
  have hMb : (modJacobsthalPeriod (n + b) : ℝ) =
      (modJacobsthalAux (b + 1) : ℝ) * (modJacobsthalPeriod n : ℝ) -
        (modJacobsthalAux b : ℝ) * (modJacobsthalPeriod (n - 1) : ℝ) := by
    exact_mod_cast modJacobsthalPeriod_add n b
  have hMc : (modJacobsthalPeriod (n + c) : ℝ) =
      (modJacobsthalAux (c + 1) : ℝ) * (modJacobsthalPeriod n : ℝ) -
        (modJacobsthalAux c : ℝ) * (modJacobsthalPeriod (n - 1) : ℝ) := by
    exact_mod_cast modJacobsthalPeriod_add n c
  have hsq0 : (modJacobsthalPeriod n : ℝ) ^ 2 = (modJacobsthalPeriod (2 * n) : ℝ) + 2 := by
    exact_mod_cast modJacobsthalPeriod_sq n
  have hsqa : (modJacobsthalPeriod (n + a) : ℝ) ^ 2 =
      (modJacobsthalPeriod (2 * (n + a)) : ℝ) + 2 := by
    exact_mod_cast modJacobsthalPeriod_sq (n + a)
  have hsqb : (modJacobsthalPeriod (n + b) : ℝ) ^ 2 =
      (modJacobsthalPeriod (2 * (n + b)) : ℝ) + 2 := by
    exact_mod_cast modJacobsthalPeriod_sq (n + b)
  have hsqc : (modJacobsthalPeriod (n + c) : ℝ) ^ 2 =
      (modJacobsthalPeriod (2 * (n + c)) : ℝ) + 2 := by
    exact_mod_cast modJacobsthalPeriod_sq (n + c)
  rw [hsq0, hsqa, hsqb, hsqc, hMa, hMb, hMc]
  ring

/-! ### Theorem 2.8: Cassini-like identity and auxiliary decomposition of
`\mathcal{QM}_n^{(a,b,c)}` -/

/-- Periodicity `\mathcal{QM}_{n + 3}^{(a,b,c)} = \mathcal{QM}_n^{(a,b,c)}`. -/
@[simp] theorem unrestrictedModPeriodQuat_add_three (a b c n : ℤ) :
    unrestrictedModPeriodQuat a b c (n + 3) = unrestrictedModPeriodQuat a b c n := by
  ext
  · simp
  · simp [show n + 3 + a = (n + a) + 3 by ring]
  · simp [show n + 3 + b = (n + b) + 3 by ring]
  · simp [show n + 3 + c = (n + c) + 3 by ring]

/-- Shift relation `\mathcal{QM}_{n - 1}^{(a,b,c)} = \mathcal{QM}_{n + 2}^{(a,b,c)}`. -/
theorem unrestrictedModPeriodQuat_sub_one_eq_add_two (a b c n : ℤ) :
    unrestrictedModPeriodQuat a b c (n - 1) = unrestrictedModPeriodQuat a b c (n + 2) := by
  have h := unrestrictedModPeriodQuat_add_three a b c (n - 1)
  have heq : n - 1 + 3 = n + 2 := by ring
  rw [heq] at h
  exact h.symm

/-- Non-commutative Cassini-like identity for `\mathcal{QK}_n^{(a,b,c)}` (Theorem 2.8). -/
theorem cassini_unrestrictedModJacobsthalQuat (a b c n : ℤ) :
    unrestrictedModJacobsthalQuat a b c (n + 1) *
        unrestrictedModJacobsthalQuat a b c (n - 1) -
      unrestrictedModJacobsthalQuat a b c n ^ 2 =
      unrestrictedModPeriodQuat a b c (n + 1) *
          unrestrictedModPeriodQuat a b c (n - 1) -
        unrestrictedModPeriodQuat a b c n ^ 2 +
        ((2 : ℝ) ^ n) •
          (thetaQuat a b c *
            ((2 : ℝ) • unrestrictedModPeriodQuat a b c (n + 2) -
              unrestrictedModPeriodQuat a b c n)) +
        ((2 : ℝ) ^ (n - 1)) •
          ((unrestrictedModPeriodQuat a b c (n + 1) -
            (2 : ℝ) • unrestrictedModPeriodQuat a b c n) *
            thetaQuat a b c) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add a b c (n + 1),
    unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add a b c (n - 1),
    unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add a b c n,
    ← unrestrictedModPeriodQuat_sub_one_eq_add_two, sq, sq]
  have hp_pos : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
    rw [zpow_add₀ h2, zpow_one]; ring
  have hp_neg : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := by ring
    conv_lhs => rw [hsub, zpow_add₀ h2, zpow_one]
    ring
  rw [hp_pos, hp_neg]
  ext <;>
    simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      smul_eq_mul] <;>
    ring

/-- Auxiliary-sequence decomposition of `\mathcal{QM}_n^{(a,b,c)}` (Section 2, lines 351–356). -/
theorem unrestrictedModPeriodQuat_eq_aux (a b c n : ℤ) :
    unrestrictedModPeriodQuat a b c n =
      (modJacobsthalPeriod n : ℝ) •
          ⟨1, (modJacobsthalAux (a + 1) : ℝ), (modJacobsthalAux (b + 1) : ℝ),
            (modJacobsthalAux (c + 1) : ℝ)⟩ -
        (modJacobsthalPeriod (n - 1) : ℝ) •
          ⟨0, (modJacobsthalAux a : ℝ), (modJacobsthalAux b : ℝ), (modJacobsthalAux c : ℝ)⟩ := by
  ext
  · simp
  · simp only [unrestrictedModPeriodQuat_imI, modJacobsthalPeriod_add n a,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_smul, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]
    ring
  · simp only [unrestrictedModPeriodQuat_imJ, modJacobsthalPeriod_add n b,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_smul, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]
    ring
  · simp only [unrestrictedModPeriodQuat_imK, modJacobsthalPeriod_add n c,
      QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_smul, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]
    ring

end Papers.arxiv_2409_18975
