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

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Modified Third-Order Jacobsthal Quaternions

Foundational quaternion basis identities, primitive cube roots of unity, periodic coefficient
sequences, third-order Jacobsthal numbers, and modified third-order Jacobsthal numbers
formalized from Gamaliel Morales, *Unrestricted modified third-order Jacobsthal quaternions*
(`arXiv:2409.18975v1`, Section 1).

## Main declarations

* `Papers.arxiv_2409_18975.quatI`, `quatJ`, `quatK`: standard imaginary quaternion units in
  `ℍ[R]`, and `mul_star_eq_sum_sq` (`q * star q = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2`).
* `Papers.arxiv_2409_18975.omega1`, `omega2`: primitive cube roots of unity in `ℂ`.
* `Papers.arxiv_2409_18975.modJacobsthalPeriod`: periodic sequence `M_n ∈ {2, -1}` of period 3.
* `Papers.arxiv_2409_18975.modJacobsthalAux`: auxiliary sequence `X_n ∈ {0, 1, -1}` of period 3.
* `Papers.arxiv_2409_18975.thirdOrderJacobsthal`: third-order Jacobsthal sequence `J_n^{(3)}`.
* `Papers.arxiv_2409_18975.modThirdOrderJacobsthal`: modified third-order Jacobsthal sequence
  `K_n^{(3)} = 2^n + M_n`.

## Source correspondence

* `modified.quaternions.tex` lines 94–101: quaternion basis, conjugate, and
  norm identity `q * star q = Quaternion.normSq q`.
* `modified.quaternions.tex` lines 109–123: Binet representation
  of `K_n^{(3)} = 2^n + \omega_1^n + \omega_2^n = 2^n + M_n`.
* `modified.quaternions.tex` lines 124–146: recurrence relations and connection to `J_n^{(3)}`.

## Formalization Notes

None in Section 1; see `README.md#formalization-notes` for discrepancies in Sections 2–3.
-/

@[expose] public section

namespace Papers.arxiv_2409_18975

open scoped Quaternion

/-! ### Quaternion basis elements and norm -/

section QuaternionBasis

variable {R : Type*} [CommRing R]

/-- The first standard imaginary quaternion unit `i` in `ℍ[R]`. -/
def quatI : ℍ[R] := ⟨0, 1, 0, 0⟩

/-- The second standard imaginary quaternion unit `j` in `ℍ[R]`. -/
def quatJ : ℍ[R] := ⟨0, 0, 1, 0⟩

/-- The third standard imaginary quaternion unit `k` in `ℍ[R]`. -/
def quatK : ℍ[R] := ⟨0, 0, 0, 1⟩

@[simp] theorem re_quatI : (quatI : ℍ[R]).re = 0 := rfl
@[simp] theorem imI_quatI : (quatI : ℍ[R]).imI = 1 := rfl
@[simp] theorem imJ_quatI : (quatI : ℍ[R]).imJ = 0 := rfl
@[simp] theorem imK_quatI : (quatI : ℍ[R]).imK = 0 := rfl

@[simp] theorem re_quatJ : (quatJ : ℍ[R]).re = 0 := rfl
@[simp] theorem imI_quatJ : (quatJ : ℍ[R]).imI = 0 := rfl
@[simp] theorem imJ_quatJ : (quatJ : ℍ[R]).imJ = 1 := rfl
@[simp] theorem imK_quatJ : (quatJ : ℍ[R]).imK = 0 := rfl

@[simp] theorem re_quatK : (quatK : ℍ[R]).re = 0 := rfl
@[simp] theorem imI_quatK : (quatK : ℍ[R]).imI = 0 := rfl
@[simp] theorem imJ_quatK : (quatK : ℍ[R]).imJ = 0 := rfl
@[simp] theorem imK_quatK : (quatK : ℍ[R]).imK = 1 := rfl

/-- Hamilton relation `i ^ 2 = -1`. -/
@[simp] theorem quatI_sq : (quatI : ℍ[R]) ^ 2 = -1 := by
  rw [sq]; ext <;> simp

/-- Hamilton relation `j ^ 2 = -1`. -/
@[simp] theorem quatJ_sq : (quatJ : ℍ[R]) ^ 2 = -1 := by
  rw [sq]; ext <;> simp

/-- Hamilton relation `k ^ 2 = -1`. -/
@[simp] theorem quatK_sq : (quatK : ℍ[R]) ^ 2 = -1 := by
  rw [sq]; ext <;> simp

/-- Hamilton relation `i * j = k`. -/
@[simp] theorem quatI_mul_quatJ : (quatI : ℍ[R]) * quatJ = quatK := by
  ext <;> simp

/-- Hamilton relation `j * i = -k`. -/
@[simp] theorem quatJ_mul_quatI : (quatJ : ℍ[R]) * quatI = -quatK := by
  ext <;> simp

/-- Hamilton relation `j * k = i`. -/
@[simp] theorem quatJ_mul_quatK : (quatJ : ℍ[R]) * quatK = quatI := by
  ext <;> simp

/-- Hamilton relation `k * j = -i`. -/
@[simp] theorem quatK_mul_quatJ : (quatK : ℍ[R]) * quatJ = -quatI := by
  ext <;> simp

/-- Hamilton relation `k * i = j`. -/
@[simp] theorem quatK_mul_quatI : (quatK : ℍ[R]) * quatI = quatJ := by
  ext <;> simp

/-- Hamilton relation `i * k = -j`. -/
@[simp] theorem quatI_mul_quatK : (quatI : ℍ[R]) * quatK = -quatJ := by
  ext <;> simp

/-- Decomposition of a quaternion `q` into the standard basis `{1, i, j, k}`. -/
theorem eq_re_add_im_basis (q : ℍ[R]) :
    q = (q.re : ℍ[R]) + (q.imI : ℍ[R]) * quatI +
      (q.imJ : ℍ[R]) * quatJ + (q.imK : ℍ[R]) * quatK := by
  ext <;> simp

/-- The norm identity `q * star q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2`. -/
theorem mul_star_eq_sum_sq (q : ℍ[R]) :
    q * star q = ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : R) : ℍ[R]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_def']

end QuaternionBasis

/-! ### Cube roots of unity and periodic sequences `M_n`, `X_n` -/

/-- The primitive cube root of unity `ω₁ = (-1 + i √3) / 2` in `ℂ`. -/
noncomputable def omega1 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The primitive cube root of unity `ω₂ = (-1 - i √3) / 2` in `ℂ`. -/
noncomputable def omega2 : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

@[simp] theorem omega1_re : omega1.re = -1 / 2 := rfl
@[simp] theorem omega1_im : omega1.im = Real.sqrt 3 / 2 := rfl
@[simp] theorem omega2_re : omega2.re = -1 / 2 := rfl
@[simp] theorem omega2_im : omega2.im = -(Real.sqrt 3 / 2) := rfl

/-- Relation `ω₁ = ω₂ ^ 2`. -/
theorem omega1_eq_omega2_sq : omega1 = omega2 ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sq]
  apply Complex.ext
  · simp; nlinarith
  · simp; ring

/-- Relation `ω₂ = ω₁ ^ 2`. -/
theorem omega2_eq_omega1_sq : omega2 = omega1 ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sq]
  apply Complex.ext
  · simp; nlinarith
  · simp; ring

/-- Sum of the primitive cube roots of unity: `ω₁ + ω₂ = -1`. -/
@[simp] theorem omega1_add_omega2 : omega1 + omega2 = -1 := by
  apply Complex.ext <;> simp

/-- Product of the primitive cube roots of unity: `ω₁ * ω₂ = 1`. -/
@[simp] theorem omega1_mul_omega2 : omega1 * omega2 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp; nlinarith
  · simp; ring

/-- Product of the primitive cube roots of unity in reverse order: `ω₂ * ω₁ = 1`. -/
@[simp] theorem omega2_mul_omega1 : omega2 * omega1 = 1 := by
  rw [mul_comm, omega1_mul_omega2]

/-- Cube identity `ω₁ ^ 3 = 1`. -/
@[simp] theorem omega1_cube : omega1 ^ 3 = 1 := by
  calc
    omega1 ^ 3 = omega1 ^ 2 * omega1 := by ring
    _ = omega2 * omega1 := by rw [← omega2_eq_omega1_sq]
    _ = 1 := omega2_mul_omega1

/-- Cube identity `ω₂ ^ 3 = 1`. -/
@[simp] theorem omega2_cube : omega2 ^ 3 = 1 := by
  calc
    omega2 ^ 3 = omega2 ^ 2 * omega2 := by ring
    _ = omega1 * omega2 := by rw [← omega1_eq_omega2_sq]
    _ = 1 := omega1_mul_omega2

/-- Integer cube power identity `ω₁ ^ (3 : ℤ) = 1`. -/
theorem omega1_zpow_three : omega1 ^ (3 : ℤ) = 1 := by
  norm_cast
  exact omega1_cube

/-- Integer cube power identity `ω₂ ^ (3 : ℤ) = 1`. -/
theorem omega2_zpow_three : omega2 ^ (3 : ℤ) = 1 := by
  norm_cast
  exact omega2_cube

/-- Quadratic identity `ω₁ ^ 2 + ω₁ + 1 = 0`. -/
theorem omega1_sq_add_omega1_add_one : omega1 ^ 2 + omega1 + 1 = 0 := by
  rw [← omega2_eq_omega1_sq]
  linear_combination omega1_add_omega2

/-- Quadratic identity `ω₂ ^ 2 + ω₂ + 1 = 0`. -/
theorem omega2_sq_add_omega2_add_one : omega2 ^ 2 + omega2 + 1 = 0 := by
  rw [← omega1_eq_omega2_sq]
  linear_combination omega1_add_omega2

/-- Difference `ω₁ - ω₂ = ⟨0, √3⟩`. -/
theorem omega1_sub_omega2 : omega1 - omega2 = ⟨0, Real.sqrt 3⟩ := by
  apply Complex.ext <;> simp

/-- Non-vanishing of `ω₁ - ω₂`. -/
theorem omega1_sub_omega2_ne_zero : omega1 - omega2 ≠ 0 := by
  intro h
  have him : (omega1 - omega2).im = 0 := by rw [h]; rfl
  rw [omega1_sub_omega2] at him
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Non-zero property of `ω₁`. -/
theorem omega1_ne_zero : omega1 ≠ 0 := by
  intro h
  have h1 := omega1_cube
  rw [h] at h1
  norm_num at h1

/-- Non-zero property of `ω₂`. -/
theorem omega2_ne_zero : omega2 ≠ 0 := by
  intro h
  have h1 := omega2_cube
  rw [h] at h1
  norm_num at h1

/-- Inverse of `ω₁`: `ω₁⁻¹ = ω₂`. -/
@[simp] theorem omega1_inv : omega1⁻¹ = omega2 :=
  inv_eq_of_mul_eq_one_right omega1_mul_omega2

/-- Inverse of `ω₂`: `ω₂⁻¹ = ω₁`. -/
@[simp] theorem omega2_inv : omega2⁻¹ = omega1 :=
  inv_eq_of_mul_eq_one_right omega2_mul_omega1

/-- Periodicity of integer powers of `ω₁`: `ω₁ ^ (n + 3) = ω₁ ^ n`. -/
@[simp] theorem omega1_zpow_add_three (n : ℤ) : omega1 ^ (n + 3) = omega1 ^ n := by
  rw [zpow_add₀ omega1_ne_zero, omega1_zpow_three, mul_one]

/-- Periodicity of integer powers of `ω₂`: `ω₂ ^ (n + 3) = ω₂ ^ n`. -/
@[simp] theorem omega2_zpow_add_three (n : ℤ) : omega2 ^ (n + 3) = omega2 ^ n := by
  rw [zpow_add₀ omega2_ne_zero, omega2_zpow_three, mul_one]

/-- Reduction of `ω₁ ^ n` modulo 3. -/
theorem omega1_zpow_eq_emod (n : ℤ) :
    omega1 ^ n = if n % 3 = 0 then 1 else if n % 3 = 1 then omega1 else omega2 := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Int.mul_ediv_add_emod n 3).symm
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hpow : omega1 ^ (3 * (n / 3)) = 1 := by
    rw [zpow_mul, omega1_zpow_three, one_zpow]
  conv_lhs => rw [hdiv, zpow_add₀ omega1_ne_zero, hpow, one_mul]
  rcases hmod with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2, omega2_eq_omega1_sq]

/-- Reduction of `ω₂ ^ n` modulo 3. -/
theorem omega2_zpow_eq_emod (n : ℤ) :
    omega2 ^ n = if n % 3 = 0 then 1 else if n % 3 = 1 then omega2 else omega1 := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Int.mul_ediv_add_emod n 3).symm
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hpow : omega2 ^ (3 * (n / 3)) = 1 := by
    rw [zpow_mul, omega2_zpow_three, one_zpow]
  conv_lhs => rw [hdiv, zpow_add₀ omega2_ne_zero, hpow, one_mul]
  rcases hmod with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2, omega1_eq_omega2_sq]

/-- The periodic sequence `M_n` taking value `2` when `n ≡ 0 (mod 3)` and `-1` otherwise. -/
def modJacobsthalPeriod (n : ℤ) : ℤ :=
  if n % 3 = 0 then 2 else -1

/-- Unfolding lemma for `modJacobsthalPeriod`. -/
theorem modJacobsthalPeriod_def (n : ℤ) :
    modJacobsthalPeriod n = if n % 3 = 0 then 2 else -1 := rfl

@[simp] theorem modJacobsthalPeriod_zero : modJacobsthalPeriod 0 = 2 := rfl
@[simp] theorem modJacobsthalPeriod_one : modJacobsthalPeriod 1 = -1 := rfl
@[simp] theorem modJacobsthalPeriod_two : modJacobsthalPeriod 2 = -1 := rfl

/-- Periodicity `M_{n + 3} = M_n`. -/
@[simp] theorem modJacobsthalPeriod_add_three (n : ℤ) :
    modJacobsthalPeriod (n + 3) = modJacobsthalPeriod n := by
  simp [modJacobsthalPeriod_def]

/-- Evenness `M_{-n} = M_n`. -/
@[simp] theorem modJacobsthalPeriod_neg (n : ℤ) :
    modJacobsthalPeriod (-n) = modJacobsthalPeriod n := by
  simp only [modJacobsthalPeriod_def]
  have h : (-n) % 3 = 0 ↔ n % 3 = 0 := by omega
  simp [h]

/-- Binet representation `ω₁ ^ n + ω₂ ^ n = M_n` for all `n ∈ ℤ`. -/
theorem omega1_zpow_add_omega2_zpow (n : ℤ) :
    omega1 ^ n + omega2 ^ n = (modJacobsthalPeriod n : ℂ) := by
  rw [omega1_zpow_eq_emod, omega2_zpow_eq_emod, modJacobsthalPeriod_def]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [h0]; norm_num
  · simp [h1]
  · simp [h2, add_comm]

/-- Quadratic identity `M_n ^ 2 = M_{2n} + 2`. -/
theorem modJacobsthalPeriod_sq (n : ℤ) :
    modJacobsthalPeriod n ^ 2 = modJacobsthalPeriod (2 * n) + 2 := by
  simp only [modJacobsthalPeriod_def]
  have h : (2 * n) % 3 = 0 ↔ n % 3 = 0 := by omega
  by_cases hn : n % 3 = 0 <;> simp [hn, h]

/-- The auxiliary period-3 sequence `X_n ∈ {0, 1, -1}` defined by
`X_n = (ω₁ ^ n - ω₂ ^ n) / (ω₁ - ω₂)`. -/
def modJacobsthalAux (n : ℤ) : ℤ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- Unfolding lemma for `modJacobsthalAux`. -/
theorem modJacobsthalAux_def (n : ℤ) :
    modJacobsthalAux n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := rfl

@[simp] theorem modJacobsthalAux_zero : modJacobsthalAux 0 = 0 := rfl
@[simp] theorem modJacobsthalAux_one : modJacobsthalAux 1 = 1 := rfl
@[simp] theorem modJacobsthalAux_two : modJacobsthalAux 2 = -1 := rfl

/-- Periodicity `X_{n + 3} = X_n`. -/
@[simp] theorem modJacobsthalAux_add_three (n : ℤ) :
    modJacobsthalAux (n + 3) = modJacobsthalAux n := by
  simp [modJacobsthalAux_def]

/-- Oddness `X_{-n} = -X_n`. -/
@[simp] theorem modJacobsthalAux_neg (n : ℤ) :
    modJacobsthalAux (-n) = -modJacobsthalAux n := by
  simp only [modJacobsthalAux_def]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hn0 : (-n) % 3 = 0 := by omega
    simp [h0, hn0]
  · have hn2 : (-n) % 3 = 2 := by omega
    simp [h1, hn2]
  · have hn1 : (-n) % 3 = 1 := by omega
    simp [h2, hn1]

/-- Binet formula `(ω₁ ^ n - ω₂ ^ n) / (ω₁ - ω₂) = X_n` for all `n ∈ ℤ`. -/
theorem omega1_zpow_sub_omega2_zpow_div (n : ℤ) :
    (omega1 ^ n - omega2 ^ n) / (omega1 - omega2) = (modJacobsthalAux n : ℂ) := by
  rw [omega1_zpow_eq_emod, omega2_zpow_eq_emod, modJacobsthalAux_def]
  have hne : omega1 - omega2 ≠ 0 := omega1_sub_omega2_ne_zero
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [h0]
  · simp [h1, div_self hne]
  · suffices (omega2 - omega1) / (omega1 - omega2) = -1 by
      simpa [h2] using this
    have hneg : omega2 - omega1 = -(omega1 - omega2) := by ring
    rw [hneg, neg_div, div_self hne]

/-- Addition identity `M_{n + m} = X_{m + 1} * M_n - X_m * M_{n - 1}`. -/
theorem modJacobsthalPeriod_add (n m : ℤ) :
    modJacobsthalPeriod (n + m) =
      modJacobsthalAux (m + 1) * modJacobsthalPeriod n -
        modJacobsthalAux m * modJacobsthalPeriod (n - 1) := by
  simp only [modJacobsthalPeriod_def, modJacobsthalAux_def]
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hn with hn0 | hn1 | hn2 <;> rcases hm with hm0 | hm1 | hm2 <;>
    (have : (n + m) % 3 = (n % 3 + m % 3) % 3 := Int.add_emod n m 3;
     have : (m + 1) % 3 = (m % 3 + 1) % 3 := Int.add_emod m 1 3;
     have : (n - 1) % 3 = (n % 3 - 1) % 3 := Int.sub_emod n 1 3;
     simp_all)

/-! ### Third-order Jacobsthal and modified third-order Jacobsthal numbers -/

/-- The third-order Jacobsthal sequence `J_n^{(3)}` defined recursively by
`J_0^{(3)} = 0`, `J_1^{(3)} = 1`, `J_2^{(3)} = 1`, and
`J_{n+3}^{(3)} = J_{n+2}^{(3)} + J_{n+1}^{(3)} + 2 J_n^{(3)}`. -/
def thirdOrderJacobsthal : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 =>
      thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) + 2 * thirdOrderJacobsthal n

@[simp] theorem thirdOrderJacobsthal_zero : thirdOrderJacobsthal 0 = 0 := rfl
@[simp] theorem thirdOrderJacobsthal_one : thirdOrderJacobsthal 1 = 1 := rfl
@[simp] theorem thirdOrderJacobsthal_two : thirdOrderJacobsthal 2 = 1 := rfl

/-- Three-term linear recurrence `J_{n+3}^{(3)} = J_{n+2}^{(3)} + J_{n+1}^{(3)} + 2 J_n^{(3)}`. -/
theorem thirdOrderJacobsthal_succ_three (n : ℕ) :
    thirdOrderJacobsthal (n + 3) =
      thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) + 2 * thirdOrderJacobsthal n :=
  rfl

/-- Auxiliary period-3 sequence `B_n ∈ {-2, 3, -1}` satisfying `7 J_n^{(3)} = 2^{n+1} + B_n`. -/
private def thirdOrderJacobsthalResidue (n : ℤ) : ℤ :=
  if n % 3 = 0 then -2 else if n % 3 = 1 then 3 else -1

/-- Binet residue formula `7 * J_n^{(3)} = 2^{n+1} + B_n` for all `n ∈ ℕ`. -/
private theorem seven_mul_thirdOrderJacobsthal (n : ℕ) :
    7 * thirdOrderJacobsthal n = (2 : ℤ) ^ (n + 1) + thirdOrderJacobsthalResidue n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [thirdOrderJacobsthalResidue]
    | 1 => simp [thirdOrderJacobsthalResidue]
    | 2 => simp [thirdOrderJacobsthalResidue]
    | m + 3 =>
      rw [thirdOrderJacobsthal_succ_three, mul_add, mul_add, mul_left_comm 7 2,
        ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have hB : thirdOrderJacobsthalResidue ↑(m + 2) + thirdOrderJacobsthalResidue ↑(m + 1) +
          2 * thirdOrderJacobsthalResidue ↑m = thirdOrderJacobsthalResidue ↑(m + 3) := by
        simp only [thirdOrderJacobsthalResidue]
        have hm : (m : ℤ) % 3 = 0 ∨ (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
        have e1 : ((m + 1 : ℕ) : ℤ) % 3 = ((m : ℤ) % 3 + 1) % 3 := by
          push_cast; exact Int.add_emod m 1 3
        have e2 : ((m + 2 : ℕ) : ℤ) % 3 = ((m : ℤ) % 3 + 2) % 3 := by
          push_cast; exact Int.add_emod m 2 3
        have e3 : ((m + 3 : ℕ) : ℤ) % 3 = (m : ℤ) % 3 := by omega
        rcases hm with h0 | h1 | h2 <;> simp_all
      have hpow : (2 : ℤ) ^ (m + 3 + 1) =
          (2 : ℤ) ^ (m + 2 + 1) + (2 : ℤ) ^ (m + 1 + 1) + 2 * (2 : ℤ) ^ (m + 1) := by
        ring
      linarith

/-- Quadratic annihilator `B_{m + 2a} - M_a B_{m + a} + B_m = 0` for `B_k`. -/
private theorem thirdOrderJacobsthalResidue_quad (a m : ℤ) :
    thirdOrderJacobsthalResidue (m + 2 * a) -
      modJacobsthalPeriod a * thirdOrderJacobsthalResidue (m + a) +
      thirdOrderJacobsthalResidue m = 0 := by
  simp only [modJacobsthalPeriod_def, thirdOrderJacobsthalResidue]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have e1 : (m + a) % 3 = (m % 3 + a % 3) % 3 := Int.add_emod m a 3
  have e2 : (m + 2 * a) % 3 = (m % 3 + 2 * (a % 3)) % 3 := by omega
  rcases ha with ha0 | ha1 | ha2 <;> rcases hm with hm0 | hm1 | hm2 <;> simp_all

/-- Arithmetic progression recurrence for `J_{a(n+3)+r}^{(3)}` (Section 1). -/
theorem thirdOrderJacobsthal_arith_prog (a r n : ℕ) :
    thirdOrderJacobsthal (a * (n + 3) + r) =
      (2 ^ a + modJacobsthalPeriod a) * thirdOrderJacobsthal (a * (n + 2) + r) -
        (2 ^ a * modJacobsthalPeriod a + 1) * thirdOrderJacobsthal (a * (n + 1) + r) +
        2 ^ a * thirdOrderJacobsthal (a * n + r) := by
  apply mul_left_cancel₀ (show (7 : ℤ) ≠ 0 by norm_num)
  have h0 := seven_mul_thirdOrderJacobsthal (a * n + r)
  have h1 := seven_mul_thirdOrderJacobsthal (a * (n + 1) + r)
  have h2 := seven_mul_thirdOrderJacobsthal (a * (n + 2) + r)
  have h3 := seven_mul_thirdOrderJacobsthal (a * (n + 3) + r)
  set m : ℤ := ↑(a * n + r)
  have hm1 : ((a * (n + 1) + r : ℕ) : ℤ) = m + ↑a := by simp only [m]; push_cast; ring
  have hm2 : ((a * (n + 2) + r : ℕ) : ℤ) = m + 2 * ↑a := by simp only [m]; push_cast; ring
  have hm3 : ((a * (n + 3) + r : ℕ) : ℤ) = m + ↑a + 2 * ↑a := by simp only [m]; push_cast; ring
  have hq1 := thirdOrderJacobsthalResidue_quad ↑a m
  have hq2 := thirdOrderJacobsthalResidue_quad ↑a (m + ↑a)
  have hB1 : thirdOrderJacobsthalResidue ↑(a * (n + 2) + r) -
      modJacobsthalPeriod ↑a * thirdOrderJacobsthalResidue ↑(a * (n + 1) + r) +
      thirdOrderJacobsthalResidue ↑(a * n + r) = 0 := by
    rwa [hm1, hm2]
  have hB2 : thirdOrderJacobsthalResidue ↑(a * (n + 3) + r) -
      modJacobsthalPeriod ↑a * thirdOrderJacobsthalResidue ↑(a * (n + 2) + r) +
      thirdOrderJacobsthalResidue ↑(a * (n + 1) + r) = 0 := by
    rw [hm1, hm2, hm3]
    simpa [add_assoc, two_mul] using hq2
  have hp1 : (2 : ℤ) ^ (a * (n + 1) + r + 1) = 2 ^ a * (2 : ℤ) ^ (a * n + r + 1) := by
    rw [← pow_add]; congr 1; ring
  have hp2 : (2 : ℤ) ^ (a * (n + 2) + r + 1) = 2 ^ a * (2 ^ a * (2 : ℤ) ^ (a * n + r + 1)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hp3 : (2 : ℤ) ^ (a * (n + 3) + r + 1) =
      2 ^ a * (2 ^ a * (2 ^ a * (2 : ℤ) ^ (a * n + r + 1))) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  calc
    7 * thirdOrderJacobsthal (a * (n + 3) + r)
      = (2 : ℤ) ^ (a * (n + 3) + r + 1) + thirdOrderJacobsthalResidue ↑(a * (n + 3) + r) := h3
    _ = (2 ^ a + modJacobsthalPeriod ↑a) * (7 * thirdOrderJacobsthal (a * (n + 2) + r)) -
          (2 ^ a * modJacobsthalPeriod ↑a + 1) * (7 * thirdOrderJacobsthal (a * (n + 1) + r)) +
          2 ^ a * (7 * thirdOrderJacobsthal (a * n + r)) := by
      rw [h2, h1, h0, hp3, hp2, hp1]
      linear_combination -(2 : ℤ) ^ a * hB1 + hB2
    _ = 7 * ((2 ^ a + modJacobsthalPeriod ↑a) * thirdOrderJacobsthal (a * (n + 2) + r) -
          (2 ^ a * modJacobsthalPeriod ↑a + 1) * thirdOrderJacobsthal (a * (n + 1) + r) +
          2 ^ a * thirdOrderJacobsthal (a * n + r)) := by ring

/-- The modified third-order Jacobsthal sequence `K_n^{(3)} = 2^n + M_n` on `ℤ`. -/
noncomputable def modThirdOrderJacobsthal (n : ℤ) : ℝ :=
  (2 : ℝ) ^ n + (modJacobsthalPeriod n : ℝ)

/-- Unfolding lemma for `modThirdOrderJacobsthal`. -/
theorem modThirdOrderJacobsthal_def (n : ℤ) :
    modThirdOrderJacobsthal n = (2 : ℝ) ^ n + (modJacobsthalPeriod n : ℝ) := rfl

/-- Binet formula `K_n^{(3)} = 2^n + ω₁^n + ω₂^n` in `ℂ`. -/
theorem modThirdOrderJacobsthal_binet (n : ℤ) :
    (modThirdOrderJacobsthal n : ℂ) = (2 : ℂ) ^ n + omega1 ^ n + omega2 ^ n := by
  rw [modThirdOrderJacobsthal_def, Complex.ofReal_add, Complex.ofReal_zpow,
    Complex.ofReal_intCast, ← omega1_zpow_add_omega2_zpow]
  norm_num [add_assoc]

@[simp] theorem modThirdOrderJacobsthal_zero : modThirdOrderJacobsthal 0 = 3 := by
  simp [modThirdOrderJacobsthal_def]; norm_num

@[simp] theorem modThirdOrderJacobsthal_one : modThirdOrderJacobsthal 1 = 1 := by
  simp [modThirdOrderJacobsthal_def]; norm_num

@[simp] theorem modThirdOrderJacobsthal_two : modThirdOrderJacobsthal 2 = 3 := by
  rw [modThirdOrderJacobsthal_def]
  have hM : modJacobsthalPeriod 2 = -1 := rfl
  rw [hM]
  norm_num

/-- Connection `K_n^{(3)} = J_n^{(3)} + 2 J_{n-1}^{(3)} + 6 J_{n-2}^{(3)}` for `n ≥ 2`. -/
theorem modThirdOrderJacobsthal_eq_thirdOrderJacobsthal (n : ℕ) :
    modThirdOrderJacobsthal (n + 2) =
      (thirdOrderJacobsthal (n + 2) + 2 * thirdOrderJacobsthal (n + 1) +
        6 * thirdOrderJacobsthal n : ℤ) := by
  have h2 := seven_mul_thirdOrderJacobsthal (n + 2)
  have h1 := seven_mul_thirdOrderJacobsthal (n + 1)
  have h0 := seven_mul_thirdOrderJacobsthal n
  have hB : thirdOrderJacobsthalResidue ↑(n + 2) + 2 * thirdOrderJacobsthalResidue ↑(n + 1) +
      6 * thirdOrderJacobsthalResidue ↑n = 7 * modJacobsthalPeriod ↑(n + 2) := by
    simp only [thirdOrderJacobsthalResidue, modJacobsthalPeriod_def]
    have hm : (n : ℤ) % 3 = 0 ∨ (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2 := by omega
    have e1 : ((n + 1 : ℕ) : ℤ) % 3 = ((n : ℤ) % 3 + 1) % 3 := by
      push_cast; exact Int.add_emod n 1 3
    have e2 : ((n + 2 : ℕ) : ℤ) % 3 = ((n : ℤ) % 3 + 2) % 3 := by
      push_cast; exact Int.add_emod n 2 3
    rcases hm with h0' | h1' | h2' <;> simp_all
  have hint : 7 * (thirdOrderJacobsthal (n + 2) + 2 * thirdOrderJacobsthal (n + 1) +
      6 * thirdOrderJacobsthal n) = 7 * ((2 : ℤ) ^ (n + 2) + modJacobsthalPeriod ↑(n + 2)) := by
    have hp : (2 : ℤ) ^ (n + 2 + 1) + 2 * (2 : ℤ) ^ (n + 1 + 1) + 6 * (2 : ℤ) ^ (n + 1) =
        7 * (2 : ℤ) ^ (n + 2) := by
      ring
    linarith
  have hint' : thirdOrderJacobsthal (n + 2) + 2 * thirdOrderJacobsthal (n + 1) +
      6 * thirdOrderJacobsthal n = (2 : ℤ) ^ (n + 2) + modJacobsthalPeriod ↑(n + 2) := by
    linarith
  rw [hint', modThirdOrderJacobsthal_def]
  push_cast
  norm_cast

/-- Recurrence relation `K_{n+3}^{(3)} = K_n^{(3)} + 7 * 2^n` for all `n ∈ ℤ`. -/
theorem modThirdOrderJacobsthal_add_three (n : ℤ) :
    modThirdOrderJacobsthal (n + 3) = modThirdOrderJacobsthal n + 7 * (2 : ℝ) ^ n := by
  rw [modThirdOrderJacobsthal_def, modThirdOrderJacobsthal_def, modJacobsthalPeriod_add_three,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

/-- Shifted recurrence `K_{n+4}^{(3)} = K_{n+1}^{(3)} + 7 * 2^{n+1}`. -/
theorem modThirdOrderJacobsthal_add_four (n : ℤ) :
    modThirdOrderJacobsthal (n + 4) = modThirdOrderJacobsthal (n + 1) + 7 * (2 : ℝ) ^ (n + 1) := by
  have h := modThirdOrderJacobsthal_add_three (n + 1)
  have heq : n + 1 + 3 = n + 4 := by ring
  rwa [heq] at h

/-- Shifted recurrence `K_{n+5}^{(3)} = K_{n+2}^{(3)} + 7 * 2^{n+2}`. -/
theorem modThirdOrderJacobsthal_add_five (n : ℤ) :
    modThirdOrderJacobsthal (n + 5) = modThirdOrderJacobsthal (n + 2) + 7 * (2 : ℝ) ^ (n + 2) := by
  have h := modThirdOrderJacobsthal_add_three (n + 2)
  have heq : n + 2 + 3 = n + 5 := by ring
  rwa [heq] at h

/-- Three-term linear recurrence `K_{n+3}^{(3)} = K_{n+2}^{(3)} + K_{n+1}^{(3)} + 2 K_n^{(3)}`. -/
theorem modThirdOrderJacobsthal_linear_rec (n : ℤ) :
    modThirdOrderJacobsthal (n + 3) =
      modThirdOrderJacobsthal (n + 2) + modThirdOrderJacobsthal (n + 1) +
        2 * modThirdOrderJacobsthal n := by
  simp only [modThirdOrderJacobsthal_def]
  have hp1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  have hp2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  have hp3 : (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  have hM : (modJacobsthalPeriod (n + 3) : ℝ) =
      (modJacobsthalPeriod (n + 2) : ℝ) + (modJacobsthalPeriod (n + 1) : ℝ) +
        2 * (modJacobsthalPeriod n : ℝ) := by
    exact_mod_cast (show modJacobsthalPeriod (n + 3) =
      modJacobsthalPeriod (n + 2) + modJacobsthalPeriod (n + 1) + 2 * modJacobsthalPeriod n by
      simp only [modJacobsthalPeriod_def]
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have e1 : (n + 1) % 3 = (n % 3 + 1) % 3 := Int.add_emod n 1 3
      have e2 : (n + 2) % 3 = (n % 3 + 2) % 3 := Int.add_emod n 2 3
      have e3 : (n + 3) % 3 = n % 3 := by omega
      rcases hm with h0 | h1 | h2 <;> simp_all)
  rw [hp3, hp2, hp1, hM]
  ring

/-- Five-step linear recurrence
`K_{n+5}^{(3)} = K_{n+4}^{(3)} + K_{n+3}^{(3)} + 2 K_{n+2}^{(3)}`. -/
theorem modThirdOrderJacobsthal_linear_rec_five (n : ℤ) :
    modThirdOrderJacobsthal (n + 5) =
      modThirdOrderJacobsthal (n + 4) + modThirdOrderJacobsthal (n + 3) +
        2 * modThirdOrderJacobsthal (n + 2) := by
  have h := modThirdOrderJacobsthal_linear_rec (n + 2)
  have e1 : n + 2 + 3 = n + 5 := by ring
  have e2 : n + 2 + 2 = n + 4 := by ring
  have e3 : n + 2 + 1 = n + 3 := by ring
  rwa [e1, e2, e3] at h

end Papers.arxiv_2409_18975
