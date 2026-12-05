module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei
   Zhang, Chenghong Zhu, "Physical Implementability for Reversible Magic State Manipulation",
   arXiv:2405.17356, https://arxiv.org/abs/2405.17356. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Discrete Wigner Function, Phase-Space Point Operators, and Magic Mana

Formalization of the odd-dimensional discrete Wigner function, Heisenberg–Weyl operators,
phase-space point operators, and magic mana from Section 2 (`sec:preliminary`, `main.tex:557-586`)
and Appendix A (`appendix:Wigner function`, `main.tex:958-988`) of Yu-Ao Chen, Gilad Gour,
Xin Wang, Lei Zhang, and Chenghong Zhu, *Physical Implementability for Reversible Magic State
Manipulation* (`arXiv:2405.17356`).

## Main definitions

* `zmodChar`: primitive additive character `x ↦ exp(2πi · x.val / d)` on `ZMod d`.
* `shiftOp`, `clockOp`: unitary shift `X|j⟩ = |j + 1⟩` and boost `Z|j⟩ = ω^j |j⟩` on `ZMod d`.
* `heisenbergWeyl`: Heisenberg–Weyl displacement operators `T_u = τ^{-u₁ u₂} Z^{u₁} X^{u₂}`.
* `phaseSpacePoint`: phase-space point operators `A_0 = (1/d) ∑_u T_u`, `A_u = T_u A_0 T_uᴴ`.
* `wignerFunc`, `HasPositiveWigner`, `wignerL1Norm`, `magicMana`: single-qudit discrete Wigner
  function, positivity predicate (PWF), Wigner `ℓ₁`-norm, and magic mana `ℳ(ρ) = log₂ ‖W_ρ‖₁`.
* `OddBasis`, `OddPhase`, `oddDim`, `tensorPhaseSpacePoint`, `tensorWignerFunc`,
  `TensorHasPositiveWigner`, `tensorWignerL1Norm`, `tensorMagicMana`, `tensorPow`: composite
  odd-dimensional tensor-product systems `⨂_i ℋ_{d_i}` and `n`-copy tensor powers `ρ^{⊗ n}`.

## Main results

* All six properties of `{A_u}` from Appendix A (`main.tex:976-983`), for both single odd-dim
  qudits and composite tensor-product odd-dimensional systems:
  Hermiticity, resolution of the identity `(1/d) ∑_u A_u = I`, Hilbert–Schmidt orthogonality
  `Tr(A_u A_v) = d δ_{u, v}`, unit trace `Tr(A_u) = 1`, operator expansion
  `X = ∑_u 𝒲_X(u) A_u`, and transpose closure `A_{(u₁, u₂)}ᵀ = A_{(-u₁, u₂)}`.
* `magicMana_nonneg`, `magicMana_eq_zero_iff`: non-negativity of mana and characterization of
  zero-mana states as PWF states.
* `tensorMagicMana_tensorPow`: additivity of magic mana under tensor powers,
  `ℳ(ρ^{⊗ n}) = n · ℳ(ρ)`.
-/

public section

namespace Papers.arxiv_2405_17356

open Matrix Finset ZMod Cslib.Quantum
open scoped ComplexOrder Real

/-! ### Odd-dimension arithmetic and additive character on `ZMod d` -/

/-- The multiplicative inverse `(d + 1) / 2` of `2` in `ZMod d` for odd `d`. -/
def halfTwo (d : ℕ) : ZMod d := (((d + 1) / 2 : ℕ) : ZMod d)

/-- Every odd natural number is nonzero. -/
theorem neZero_of_odd {d : ℕ} (hd : Odd d) : NeZero d :=
  ⟨by obtain ⟨k, rfl⟩ := hd; omega⟩

/-- For odd `d`, `2 * halfTwo d = 1` in `ZMod d`. -/
theorem two_mul_halfTwo {d : ℕ} (hd : Odd d) : (2 : ZMod d) * halfTwo d = 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [halfTwo, hdiv]
  have hnat : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) := by
    push_cast; ring
  rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- For odd `d`, `halfTwo d * 2 = 1` in `ZMod d`. -/
theorem halfTwo_mul_two {d : ℕ} (hd : Odd d) : halfTwo d * (2 : ZMod d) = 1 := by
  rw [mul_comm, two_mul_halfTwo hd]

/-- For odd `d`, `2 * x = 0` in `ZMod d` iff `x = 0`. -/
theorem two_mul_eq_zero_iff {d : ℕ} (hd : Odd d) {x : ZMod d} :
    (2 : ZMod d) * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg (halfTwo d * ·) h
    rw [← mul_assoc, halfTwo_mul_two hd, one_mul, mul_zero] at this
    exact this
  · rintro rfl; simp

/-- For odd `d`, `halfTwo d * x = 0` in `ZMod d` iff `x = 0`. -/
theorem halfTwo_mul_eq_zero_iff {d : ℕ} (hd : Odd d) {x : ZMod d} :
    halfTwo d * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg ((2 : ZMod d) * ·) h
    rw [← mul_assoc, two_mul_halfTwo hd, one_mul, mul_zero] at this
    exact this
  · rintro rfl; simp

/-- The standard primitive additive character `x ↦ exp(2πi · x.val / d)` on `ZMod d`. -/
noncomputable def zmodChar (d : ℕ) (x : ZMod d) : ℂ :=
  Complex.exp (2 * π * Complex.I * (x.val : ℂ) / (d : ℂ))

/-- Evaluation of `zmodChar` at any natural-number cast `(n : ZMod d)`. -/
theorem zmodChar_natCast (d : ℕ) [NeZero d] (n : ℕ) :
    zmodChar d (n : ZMod d) = Complex.exp (2 * π * Complex.I * (n : ℂ) / (d : ℂ)) := by
  rw [zmodChar, ZMod.val_natCast]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdiv : (n : ℂ) = ((n % d : ℕ) : ℂ) + ((n / d : ℕ) : ℂ) * (d : ℂ) := by
    have hnat : n = n % d + n / d * d := by
      rw [add_comm, mul_comm, Nat.div_add_mod]
    exact_mod_cast hnat
  have hexp :
      2 * π * Complex.I * (n : ℂ) / (d : ℂ) =
        2 * π * Complex.I * ((n % d : ℕ) : ℂ) / (d : ℂ) +
          ((n / d : ℕ) : ℂ) * (2 * π * Complex.I) := by
    rw [hdiv]
    field_simp [hd]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `zmodChar d 0 = 1`. -/
theorem zmodChar_zero (d : ℕ) : zmodChar d 0 = 1 := by
  simp [zmodChar]

/-- Additivity of `zmodChar`: `zmodChar d (x + y) = zmodChar d x * zmodChar d y`. -/
theorem zmodChar_add (d : ℕ) [NeZero d] (x y : ZMod d) :
    zmodChar d (x + y) = zmodChar d x * zmodChar d y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod d) := by
    simp [Nat.cast_add]
  rw [hxy, zmodChar_natCast, zmodChar, zmodChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Complex conjugation of `zmodChar`: `star (zmodChar d x) = zmodChar d (-x)`. -/
theorem star_zmodChar (d : ℕ) [NeZero d] (x : ZMod d) :
    star (zmodChar d x) = zmodChar d (-x) := by
  have hmul : zmodChar d x * zmodChar d (-x) = 1 := by
    rw [← zmodChar_add, add_neg_cancel, zmodChar_zero]
  have hnorm : zmodChar d x * star (zmodChar d x) = 1 := by
    rw [zmodChar, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg :
        2 * π * Complex.I * (x.val : ℂ) / (d : ℂ) +
          (starRingEnd ℂ) (2 * π * Complex.I * (x.val : ℂ) / (d : ℂ)) = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg, Complex.exp_zero]
  have hne : zmodChar d x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

/-- Power law: `(zmodChar d x) ^ n = zmodChar d ((n : ZMod d) * x)`. -/
theorem zmodChar_pow (d : ℕ) [NeZero d] (n : ℕ) (x : ZMod d) :
    (zmodChar d x) ^ n = zmodChar d ((n : ZMod d) * x) := by
  induction n with
  | zero => simp [zmodChar_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← zmodChar_add]
    congr 1
    push_cast; ring

/-- Character orthogonality on `ZMod d`: `∑ x, zmodChar d (x * a) = if a = 0 then d else 0`. -/
theorem sum_zmodChar_mul (d : ℕ) [NeZero d] (a : ZMod d) :
    ∑ x : ZMod d, zmodChar d (x * a) = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [zmodChar_zero, ZMod.card]
  · rw [ite_eq_right ha]
    have hne1 : zmodChar d a ≠ 1 := by
      intro h1
      rw [zmodChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hdiv : ((a.val : ℂ) / (d : ℂ)) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 * π * Complex.I : ℂ) * ((a.val : ℂ) / (d : ℂ))
            = 2 * π * Complex.I * (a.val : ℂ) / (d : ℂ) := by ring
          _ = (k : ℂ) * (2 * π * Complex.I) := hk
          _ = (2 * π * Complex.I) * (k : ℂ) := by ring
      have hreal : (a.val : ℝ) / (d : ℝ) = (k : ℝ) := by
        have hcast : (((a.val : ℝ) / (d : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast] using hdiv
        exact Complex.ofReal_injective hcast
      have hlt : (a.val : ℝ) / (d : ℝ) < 1 := (div_lt_one hdpos).mpr (by exact_mod_cast a.val_lt)
      have hpos : 0 < (a.val : ℝ) / (d : ℝ) := by
        have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
        exact div_pos (Nat.cast_pos.mpr ha_pos) hdpos
      have hk0 : (0 : ℤ) < k := by exact_mod_cast hreal ▸ hpos
      have hk1 : k < (1 : ℤ) := by exact_mod_cast hreal ▸ hlt
      omega
    have hshift :
        zmodChar d a * ∑ x : ZMod d, zmodChar d (x * a) =
          ∑ x : ZMod d, zmodChar d (x * a) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod d, zmodChar d a * zmodChar d (x * a)
          = ∑ x : ZMod d, zmodChar d ((x + 1) * a) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← zmodChar_add]; congr 1; ring
        _ = ∑ x : ZMod d, zmodChar d (x * a) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ fun _ => rfl
    have hprod : (zmodChar d a - 1) * ∑ x : ZMod d, zmodChar d (x * a) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne1)

/-- Standard primitive `d`-th root `ω = e^{2πi / d}` equals `zmodChar d 1`. -/
theorem zmodChar_one_eq_exp (d : ℕ) [NeZero d] :
    zmodChar d (1 : ZMod d) = Complex.exp (2 * π * Complex.I / d) := by
  have h1 : (1 : ZMod d) = ((1 : ℕ) : ZMod d) := by simp
  rw [h1, zmodChar_natCast]
  simp

/-- The phase factor `τ = e^{(d+1)πi / d}` (`main.tex:566`, `main.tex:966`) equals
`zmodChar d (halfTwo d)` for odd `d`. -/
theorem zmodChar_halfTwo_eq_exp {d : ℕ} [NeZero d] (hd : Odd d) :
    zmodChar d (halfTwo d) = Complex.exp ((d + 1) * π * Complex.I / d) := by
  obtain ⟨k, rfl⟩ := hd
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [halfTwo, hdiv, zmodChar_natCast]
  congr 1
  push_cast
  ring

/-! ### Shift, clock, and Heisenberg–Weyl operators -/

/-- The unitary shift operator `X |j⟩ = |j + 1⟩` on `ZMod d` (`main.tex:961`). -/
def shiftOp (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun j k => if j = k + 1 then 1 else 0

/-- The unitary boost (clock) operator `Z |j⟩ = ω^j |j⟩` on `ZMod d` (`main.tex:961`). -/
noncomputable def clockOp (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun j : ZMod d => zmodChar d j

/-- Entry formula for powers of `shiftOp`. -/
theorem shiftOp_pow_apply (d : ℕ) [NeZero d] (n : ℕ) (j k : ZMod d) :
    ((shiftOp d) ^ n) j k = if j = k + (n : ZMod d) then 1 else 0 := by
  induction n generalizing j k with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hstep (l : ZMod d) :
        ((shiftOp d) ^ n) j l * shiftOp d l k =
          if l = k + 1 then (if j = l + (n : ZMod d) then 1 else 0) else 0 := by
      rw [ih j l, shiftOp, Matrix.of_apply]
      by_cases hl : l = k + 1 <;> simp [hl]
    simp_rw [hstep]
    rw [Finset.sum_eq_single (k + 1) (fun l _ hl => by simp [hl]) (by simp)]
    simp only [ite_true, Nat.cast_add, Nat.cast_one]
    have heq : (j = k + 1 + (n : ZMod d)) ↔ (j = k + ((n : ZMod d) + 1)) := by
      constructor <;> intro h <;> rw [h] <;> ring
    simp [heq]

/-- Entry formula for powers of `clockOp`. -/
theorem clockOp_pow_apply (d : ℕ) [NeZero d] (n : ℕ) (j k : ZMod d) :
    ((clockOp d) ^ n) j k = if j = k then zmodChar d ((n : ZMod d) * j) else 0 := by
  rw [clockOp, Matrix.diagonal_pow, Matrix.diagonal_apply]
  by_cases h : j = k
  · simp only [h, ite_true, Pi.pow_apply, zmodChar_pow]
  · simp [h]

/-- `shiftOp` is unitary. -/
theorem shiftOp_mem_unitaryGroup (d : ℕ) [NeZero d] :
    shiftOp d ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (l : ZMod d) :
      shiftOp d j l * star (shiftOp d) l k =
        if l = j - 1 then (if k = l + 1 then 1 else 0) else 0 := by
    simp only [shiftOp, star_apply, Matrix.of_apply]
    have hjl : (j = l + 1) ↔ (l = j - 1) := by
      constructor <;> intro h <;> [exact eq_sub_of_add_eq h.symm; exact eq_add_of_sub_eq h.symm]
    by_cases hl : l = j - 1
    · have h1 : j = l + 1 := hjl.mpr hl
      rw [ite_eq_left hl, ite_eq_left h1, one_mul]
      by_cases hk : k = l + 1 <;> simp [hk]
    · have h1 : j ≠ l + 1 := fun h => hl (hjl.mp h)
      rw [ite_eq_right hl, ite_eq_right h1, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (j - 1) (fun l _ hl => by simp [hl]) (by simp)]
  simp only [ite_true, sub_add_cancel]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- `clockOp` is unitary. -/
theorem clockOp_mem_unitaryGroup (d : ℕ) [NeZero d] :
    clockOp d ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  simp only [clockOp, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply,
    star_zmodChar, ← zmodChar_add, add_neg_cancel, zmodChar_zero]

/-- The **Heisenberg–Weyl operator** `T_u = τ^{-u₁ u₂} Z^{u₁} X^{u₂}` for
`u = (u₁, u₂) ∈ ZMod d × ZMod d` (`main.tex:566`, `main.tex:964`). -/
noncomputable def heisenbergWeyl (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  zmodChar d (-(halfTwo d * u.1 * u.2)) • ((clockOp d) ^ u.1.val * (shiftOp d) ^ u.2.val)

/-- Closed-form entry formula for the Heisenberg–Weyl operator `T_u` in odd dimension `d`. -/
theorem heisenbergWeyl_apply {d : ℕ} [NeZero d] (hd : Odd d) (u : ZMod d × ZMod d)
    (j k : ZMod d) :
    heisenbergWeyl d u j k =
      if j = k + u.2 then zmodChar d (halfTwo d * u.1 * (j + k)) else 0 := by
  simp only [heisenbergWeyl, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    clockOp_pow_apply, shiftOp_pow_apply, ZMod.natCast_zmod_val]
  have hsum : (∑ x : ZMod d,
      (if j = x then zmodChar d (u.1 * j) else 0) * (if x = k + u.2 then 1 else 0)) =
      if j = k + u.2 then zmodChar d (u.1 * j) else 0 := by
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  rw [hsum]
  by_cases hj : j = k + u.2
  · simp only [hj, ite_true, ← zmodChar_add]
    congr 1
    have h2 := two_mul_halfTwo hd
    have hsub : (1 : ZMod d) - halfTwo d = halfTwo d := by
      calc (1 : ZMod d) - halfTwo d = (2 : ZMod d) * halfTwo d - halfTwo d := by rw [h2]
        _ = halfTwo d := by ring
    calc -(halfTwo d * u.1 * u.2) + u.1 * (k + u.2)
        = (1 : ZMod d) * (u.1 * k) + ((1 : ZMod d) - halfTwo d) * u.1 * u.2 := by ring
      _ = ((2 : ZMod d) * halfTwo d) * (u.1 * k) + halfTwo d * u.1 * u.2 := by rw [h2, hsub]
      _ = halfTwo d * u.1 * (k + u.2 + k) := by ring
  · simp [hj]

/-- Adjoint of a Heisenberg–Weyl operator: `T_uᴴ = T_{-u}`. -/
theorem heisenbergWeyl_conjTranspose {d : ℕ} [NeZero d] (hd : Odd d) (u : ZMod d × ZMod d) :
    (heisenbergWeyl d u)ᴴ = heisenbergWeyl d (-u) := by
  ext j k
  rw [conjTranspose_apply, heisenbergWeyl_apply hd u k j, heisenbergWeyl_apply hd (-u) j k]
  simp only [Prod.snd_neg, Prod.fst_neg]
  have heq : (k = j + u.2) ↔ (j = k + -u.2) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases h : j = k + -u.2
  · have h' : k = j + u.2 := heq.mpr h
    rw [ite_eq_left h', ite_eq_left h, star_zmodChar]
    congr 1; ring
  · have h' : k ≠ j + u.2 := fun hk => h (heq.mp hk)
    simp [h, h']

/-- Weyl composition law: `T_u T_v = τ^{u₁ v₂ - u₂ v₁} T_{u + v}`. -/
theorem heisenbergWeyl_mul {d : ℕ} [NeZero d] (hd : Odd d) (u v : ZMod d × ZMod d) :
    heisenbergWeyl d u * heisenbergWeyl d v =
      zmodChar d (halfTwo d * (u.1 * v.2 - u.2 * v.1)) • heisenbergWeyl d (u + v) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, heisenbergWeyl_apply hd (u + v)]
  simp only [Prod.fst_add, Prod.snd_add]
  have hterm (l : ZMod d) :
      heisenbergWeyl d u j l * heisenbergWeyl d v l k =
        if l = k + v.2 then
          if j = l + u.2 then
            zmodChar d (halfTwo d * u.1 * (j + l) + halfTwo d * v.1 * (l + k))
          else 0
        else 0 := by
    rw [heisenbergWeyl_apply hd u j l, heisenbergWeyl_apply hd v l k]
    by_cases hl : l = k + v.2
    · by_cases hj : j = l + u.2
      · rw [ite_eq_left hl, ite_eq_left hj, ite_eq_left hl, ite_eq_left hj, zmodChar_add]
      · rw [ite_eq_left hl, ite_eq_right hj, ite_eq_left hl, ite_eq_right hj, zero_mul]
    · simp [hl]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (k + v.2) (fun l _ hl => by simp [hl]) (by simp)]
  simp only [ite_true]
  have hcond : (j = k + v.2 + u.2) ↔ (j = k + (u.2 + v.2)) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases hj : j = k + (u.2 + v.2)
  · have hj' : j = k + v.2 + u.2 := hcond.mpr hj
    rw [ite_eq_left hj', ite_eq_left hj, ← zmodChar_add]
    congr 1; rw [hj]; ring
  · have hj' : j ≠ k + v.2 + u.2 := fun h => hj (hcond.mp h)
    rw [ite_eq_right hj', ite_eq_right hj, mul_zero]

/-- Conjugation law of Heisenberg–Weyl operators: `T_u T_v T_uᴴ = ω^{u₁ v₂ - u₂ v₁} T_v`. -/
theorem heisenbergWeyl_conj {d : ℕ} [NeZero d] (hd : Odd d) (u v : ZMod d × ZMod d) :
    heisenbergWeyl d u * heisenbergWeyl d v * (heisenbergWeyl d u)ᴴ =
      zmodChar d (u.1 * v.2 - u.2 * v.1) • heisenbergWeyl d v := by
  rw [heisenbergWeyl_conjTranspose hd u, heisenbergWeyl_mul hd u v, Matrix.smul_mul,
    heisenbergWeyl_mul hd (u + v) (-u), smul_smul, ← zmodChar_add]
  have hadd : u + v + -u = v := by abel
  rw [hadd]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  calc halfTwo d * (u.1 * v.2 - u.2 * v.1) +
        halfTwo d * ((u.1 + v.1) * -u.2 - (u.2 + v.2) * -u.1)
      = ((2 : ZMod d) * halfTwo d) * (u.1 * v.2 - u.2 * v.1) := by ring
    _ = u.1 * v.2 - u.2 * v.1 := by rw [two_mul_halfTwo hd, one_mul]

/-! ### Phase-space point operators and Appendix A properties -/

/-- The origin phase-space point operator `A_0 = (1 / d) ∑_u T_u`
(`main.tex:566`, `main.tex:968`). -/
noncomputable def phaseSpacePointZero (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  ((d : ℂ)⁻¹) • ∑ u : ZMod d × ZMod d, heisenbergWeyl d u

/-- The **phase-space point operator** `A_u = T_u A_0 T_uᴴ` (`main.tex:566`, `main.tex:968`). -/
noncomputable def phaseSpacePoint (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  heisenbergWeyl d u * phaseSpacePointZero d * (heisenbergWeyl d u)ᴴ

/-- The origin phase-space point operator is the parity matrix `(A_0)_{j, k} = δ_{j, -k}`. -/
theorem phaseSpacePointZero_apply {d : ℕ} [NeZero d] (hd : Odd d) (j k : ZMod d) :
    phaseSpacePointZero d j k = if j = -k then 1 else 0 := by
  simp only [phaseSpacePointZero, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fintype.sum_prod_type, heisenbergWeyl_apply hd]
  have hinner (u₁ : ZMod d) :
      (∑ u₂ : ZMod d,
        if j = k + u₂ then zmodChar d (halfTwo d * u₁ * (j + k)) else 0) =
      zmodChar d (u₁ * (halfTwo d * (j + k))) := by
    rw [Finset.sum_eq_single (j - k) (fun u₂ _ hu₂ => by
      have hne : j ≠ k + u₂ := fun h => hu₂ (eq_sub_of_add_eq' h.symm)
      simp [hne]) (by simp)]
    simp only [add_sub_cancel, ite_true]
    congr 1; ring
  simp_rw [hinner]
  rw [sum_zmodChar_mul d]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcond : (halfTwo d * (j + k) = 0) ↔ (j = -k) := by
    rw [halfTwo_mul_eq_zero_iff hd, add_eq_zero_iff_eq_neg]
  by_cases h : j = -k
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, inv_mul_cancel₀ hd0]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h, mul_zero]

/-- Closed-form entry formula for the phase-space point operator `A_u`:
`(A_{(u₁, u₂)})_{j, k} = ω^{2 u₁ (u₂ - k)} δ_{j, 2 u₂ - k}`. -/
theorem phaseSpacePoint_apply {d : ℕ} [NeZero d] (hd : Odd d) (u : ZMod d × ZMod d)
    (j k : ZMod d) :
    phaseSpacePoint d u j k =
      if j = 2 * u.2 - k then zmodChar d (2 * u.1 * (u.2 - k)) else 0 := by
  rw [phaseSpacePoint, heisenbergWeyl_conjTranspose hd u, Matrix.mul_apply]
  have hleft (b : ZMod d) :
      (heisenbergWeyl d u * phaseSpacePointZero d) j b = heisenbergWeyl d u j (-b) := by
    rw [Matrix.mul_apply]
    simp_rw [phaseSpacePointZero_apply hd]
    rw [Finset.sum_eq_single (-b) (fun a _ ha => by simp [ha]) (by simp)]
    simp
  simp_rw [hleft, heisenbergWeyl_apply hd (-u), Prod.fst_neg, Prod.snd_neg]
  rw [Finset.sum_eq_single (k - u.2) (fun b _ hb => by
    have hne : b ≠ k + -u.2 := by simpa [sub_eq_add_neg] using hb
    simp [hne]) (by simp)]
  have hbk : k - u.2 = k + -u.2 := sub_eq_add_neg k u.2
  simp only [hbk, ite_true, heisenbergWeyl_apply hd u]
  have hcond : (j = -(k + -u.2) + u.2) ↔ (j = 2 * u.2 - k) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases hj : j = 2 * u.2 - k
  · have hj' : j = -(k + -u.2) + u.2 := hcond.mpr hj
    rw [ite_eq_left hj', ite_eq_left hj, ← zmodChar_add]
    congr 1
    rw [hj]
    calc halfTwo d * u.1 * (2 * u.2 - k + -(k + -u.2)) +
          halfTwo d * -u.1 * (k + -u.2 + k)
        = ((2 : ZMod d) * halfTwo d) * (2 * u.1 * (u.2 - k)) := by ring
      _ = 2 * u.1 * (u.2 - k) := by rw [two_mul_halfTwo hd, one_mul]
  · have hj' : j ≠ -(k + -u.2) + u.2 := fun h => hj (hcond.mp h)
    rw [ite_eq_right hj', ite_eq_right hj, zero_mul]

/-- Expansion of `A_u` in terms of Heisenberg–Weyl operators:
`A_u = (1 / d) ∑_v ω^{u₁ v₂ - u₂ v₁} T_v`. -/
theorem phaseSpacePoint_eq_sum_heisenbergWeyl {d : ℕ} [NeZero d] (hd : Odd d)
    (u : ZMod d × ZMod d) :
    phaseSpacePoint d u =
      ((d : ℂ)⁻¹) • ∑ v : ZMod d × ZMod d,
        zmodChar d (u.1 * v.2 - u.2 * v.1) • heisenbergWeyl d v := by
  rw [phaseSpacePoint, phaseSpacePointZero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => heisenbergWeyl_conj hd u v

/-- **Appendix A, Property 1 (`main.tex:977`)**: `A_u` is Hermitian. -/
theorem phaseSpacePoint_isHermitian {d : ℕ} [NeZero d] (hd : Odd d) (u : ZMod d × ZMod d) :
    (phaseSpacePoint d u).IsHermitian := by
  ext j k
  rw [conjTranspose_apply, phaseSpacePoint_apply hd u k j, phaseSpacePoint_apply hd u j k]
  have hcond : (k = 2 * u.2 - j) ↔ (j = 2 * u.2 - k) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases hj : j = 2 * u.2 - k
  · have hk : k = 2 * u.2 - j := hcond.mpr hj
    rw [ite_eq_left hk, ite_eq_left hj, star_zmodChar]
    congr 1
    rw [hj]; ring
  · have hk : k ≠ 2 * u.2 - j := fun h => hj (hcond.mp h)
    rw [ite_eq_right hk, ite_eq_right hj, star_zero]

/-- **Appendix A, Property 2 (`main.tex:978`)**: `(1 / d) ∑_u A_u = I`. -/
theorem sum_phaseSpacePoint {d : ℕ} [NeZero d] (hd : Odd d) :
    ((d : ℂ)⁻¹) • ∑ u : ZMod d × ZMod d, phaseSpacePoint d u = 1 := by
  ext j k
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.sum_prod_type,
    phaseSpacePoint_apply hd, Matrix.one_apply]
  have hinner (u₂ : ZMod d) :
      (∑ u₁ : ZMod d,
        if j = 2 * u₂ - k then zmodChar d (2 * u₁ * (u₂ - k)) else 0) =
      if j = 2 * u₂ - k then
        if u₂ = k then (d : ℂ) else 0
      else 0 := by
    by_cases hj : j = 2 * u₂ - k
    · simp only [hj, ite_true]
      have hrw : (∑ u₁ : ZMod d, zmodChar d (2 * u₁ * (u₂ - k))) =
          ∑ u₁ : ZMod d, zmodChar d (u₁ * (2 * (u₂ - k))) := by
        refine Finset.sum_congr rfl fun u₁ _ => by congr 1; ring
      rw [hrw, sum_zmodChar_mul d]
      simp only [two_mul_eq_zero_iff hd, sub_eq_zero]
    · simp [hj]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_eq_single k (fun u₂ _ hu₂ => by simp [hu₂]) (by simp)]
  have h2k : 2 * k - k = k := by ring
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [h2k, ite_true]
  by_cases hjk : j = k <;> simp [hjk, inv_mul_cancel₀ hd0]

/-- **Appendix A, Property 3 (`main.tex:979`)**: `Tr(A_u A_v) = d δ_{u, v}`. -/
theorem trace_phaseSpacePoint_mul {d : ℕ} [NeZero d] (hd : Odd d) (u v : ZMod d × ZMod d) :
    (phaseSpacePoint d u * phaseSpacePoint d v).trace = if u = v then (d : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, phaseSpacePoint_apply hd]
  have hterm (j : ZMod d) :
      (∑ l : ZMod d,
        (if j = 2 * u.2 - l then zmodChar d (2 * u.1 * (u.2 - l)) else 0) *
        (if l = 2 * v.2 - j then zmodChar d (2 * v.1 * (v.2 - j)) else 0)) =
      if u.2 = v.2 then zmodChar d (2 * (v.1 - u.1) * (v.2 - j)) else 0 := by
    rw [Finset.sum_eq_single (2 * v.2 - j) (fun l _ hl => by simp [hl]) (by simp)]
    simp only [ite_true]
    have hcond : (j = 2 * u.2 - (2 * v.2 - j)) ↔ (u.2 = v.2) := by
      have h1 : (j = 2 * u.2 - (2 * v.2 - j)) ↔ (2 * (u.2 - v.2) = 0) := by
        constructor <;> intro h
        · calc 2 * (u.2 - v.2) = (2 * u.2 - (2 * v.2 - j)) - j := by ring
            _ = j - j := by rw [← h]
            _ = 0 := sub_self j
        · calc j = j + 2 * (u.2 - v.2) := by rw [h, add_zero]
            _ = 2 * u.2 - (2 * v.2 - j) := by ring
      rw [h1, two_mul_eq_zero_iff hd, sub_eq_zero]
    by_cases h2 : u.2 = v.2
    · have hj : j = 2 * u.2 - (2 * v.2 - j) := hcond.mpr h2
      rw [ite_eq_left hj, ite_eq_left h2, ← zmodChar_add]
      congr 1; rw [h2]; ring
    · have hj : j ≠ 2 * u.2 - (2 * v.2 - j) := fun h => h2 (hcond.mp h)
      rw [ite_eq_right hj, ite_eq_right h2, zero_mul]
  simp_rw [hterm]
  by_cases h2 : u.2 = v.2
  · simp only [h2, ite_true]
    have hsum : (∑ j : ZMod d, zmodChar d (2 * (v.1 - u.1) * (v.2 - j))) =
        ∑ m : ZMod d, zmodChar d (m * (2 * (v.1 - u.1))) := by
      refine Fintype.sum_equiv (Equiv.subLeft v.2) _ _ fun j => by
        simp only [Equiv.subLeft_apply]
        congr 1; ring
    rw [hsum, sum_zmodChar_mul d]
    simp only [two_mul_eq_zero_iff hd, sub_eq_zero]
    by_cases h1 : u.1 = v.1
    · have huv : u = v := Prod.ext h1 h2
      rw [ite_eq_left h1.symm, ite_eq_left huv]
    · have huv : u ≠ v := fun h => h1 (congrArg Prod.fst h)
      rw [ite_eq_right (Ne.symm h1), ite_eq_right huv]
  · have huv : u ≠ v := fun h => h2 (congrArg Prod.snd h)
    simp [h2, huv]

/-- **Appendix A, Property 4 (`main.tex:980`)**: `Tr(A_u) = 1`. -/
theorem trace_phaseSpacePoint {d : ℕ} [NeZero d] (hd : Odd d) (u : ZMod d × ZMod d) :
    (phaseSpacePoint d u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, phaseSpacePoint_apply hd]
  have hcond (j : ZMod d) : (j = 2 * u.2 - j) ↔ (j = u.2) := by
    have h1 : (j = 2 * u.2 - j) ↔ (2 * (j - u.2) = 0) := by
      constructor <;> intro h
      · calc 2 * (j - u.2) = j - (2 * u.2 - j) := by ring
          _ = j - j := by rw [← h]
          _ = 0 := sub_self j
      · calc j = (2 * u.2 - j) + 2 * (j - u.2) := by ring
          _ = 2 * u.2 - j := by rw [h, add_zero]
    rw [h1, two_mul_eq_zero_iff hd, sub_eq_zero]
  rw [Finset.sum_eq_single u.2 (fun j _ hj => by simp [mt (hcond j).mp hj]) (by simp)]
  rw [ite_eq_left ((hcond u.2).mpr rfl), sub_self, mul_zero, zmodChar_zero]

/-- **Appendix A, Property 6 (`main.tex:982`)**: `A_{(u₁, u₂)}ᵀ = A_{(-u₁, u₂)}`. -/
theorem transpose_phaseSpacePoint {d : ℕ} [NeZero d] (hd : Odd d) (u : ZMod d × ZMod d) :
    (phaseSpacePoint d u)ᵀ = phaseSpacePoint d (-u.1, u.2) := by
  ext j k
  rw [transpose_apply, phaseSpacePoint_apply hd u k j, phaseSpacePoint_apply hd (-u.1, u.2) j k]
  have hcond : (k = 2 * u.2 - j) ↔ (j = 2 * u.2 - k) := by
    constructor <;> intro h <;> rw [h] <;> ring
  by_cases hj : j = 2 * u.2 - k
  · have hk : k = 2 * u.2 - j := hcond.mpr hj
    rw [ite_eq_left hk, ite_eq_left hj]
    congr 1; rw [hj]; ring
  · have hk : k ≠ 2 * u.2 - j := fun h => hj (hcond.mp h)
    rw [ite_eq_right hk, ite_eq_right hj]

/-- The transpose involution `(u₁, u₂) ↦ (-u₁, u₂)` on discrete phase space `ZMod d × ZMod d`. -/
def phaseTransposeEquiv (d : ℕ) : (ZMod d × ZMod d) ≃ (ZMod d × ZMod d) where
  toFun u := (-u.1, u.2)
  invFun u := (-u.1, u.2)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

/-- Action of `phaseTransposeEquiv`. -/
theorem phaseTransposeEquiv_apply (d : ℕ) (u : ZMod d × ZMod d) :
    phaseTransposeEquiv d u = (-u.1, u.2) := by rfl

/-- `phaseTransposeEquiv` is an involution. -/
theorem phaseTransposeEquiv_involutive (d : ℕ) (u : ZMod d × ZMod d) :
    phaseTransposeEquiv d (phaseTransposeEquiv d u) = u := by
  ext <;> simp [phaseTransposeEquiv_apply]

/-! ### Single-qudit discrete Wigner function and magic mana -/

/-- The **discrete Wigner function** `𝒲_X(u) = Tr[A_u X] / d` (`main.tex:564`, `main.tex:972`). -/
noncomputable def wignerFunc (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) * (phaseSpacePoint d u * X).trace

/-- Explicit trace formula for `wignerFunc`. -/
theorem wignerFunc_eq_trace (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    wignerFunc d X u = ((d : ℂ)⁻¹) * (phaseSpacePoint d u * X).trace := by rfl

/-- The Wigner function of the zero matrix is zero. -/
theorem wignerFunc_zero (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    wignerFunc d 0 u = 0 := by
  simp [wignerFunc]

/-- Linearity of `wignerFunc` in `X` (addition). -/
theorem wignerFunc_add (d : ℕ) [NeZero d] (X Y : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    wignerFunc d (X + Y) u = wignerFunc d X u + wignerFunc d Y u := by
  simp [wignerFunc, trace_add, mul_add]

/-- Linearity of `wignerFunc` in `X` (subtraction). -/
theorem wignerFunc_sub (d : ℕ) [NeZero d] (X Y : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    wignerFunc d (X - Y) u = wignerFunc d X u - wignerFunc d Y u := by
  simp [wignerFunc, trace_sub, mul_sub]

/-- Linearity of `wignerFunc` in `X` (scalar multiplication). -/
theorem wignerFunc_smul (d : ℕ) [NeZero d] (c : ℂ) (X : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    wignerFunc d (c • X) u = c * wignerFunc d X u := by
  simp only [wignerFunc, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

/-- Linearity of `wignerFunc` in `X` (finite sum). -/
theorem wignerFunc_sum (d : ℕ) [NeZero d] {α : Type*} (s : Finset α)
    (X : α → Matrix (ZMod d) (ZMod d) ℂ) (u : ZMod d × ZMod d) :
    wignerFunc d (∑ a ∈ s, X a) u = ∑ a ∈ s, wignerFunc d (X a) u := by
  simp [wignerFunc, trace_sum, Finset.mul_sum]

/-- The Wigner function of `A_v` is the Kronecker delta `δ_{u, v}`. -/
theorem wignerFunc_phaseSpacePoint {d : ℕ} [NeZero d] (hd : Odd d) (u v : ZMod d × ZMod d) :
    wignerFunc d (phaseSpacePoint d v) u = if u = v then 1 else 0 := by
  rw [wignerFunc, trace_phaseSpacePoint_mul hd u v]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  by_cases h : u = v <;> simp [h, inv_mul_cancel₀ hd0]

/-- Sum of the Wigner function equals the trace: `∑_u 𝒲_X(u) = Tr(X)`. -/
theorem sum_wignerFunc {d : ℕ} [NeZero d] (hd : Odd d) (X : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ u : ZMod d × ZMod d, wignerFunc d X u = X.trace := by
  calc ∑ u : ZMod d × ZMod d, wignerFunc d X u
      = ((d : ℂ)⁻¹) * ∑ u : ZMod d × ZMod d, (phaseSpacePoint d u * X).trace := by
          simp only [wignerFunc, ← Finset.mul_sum]
    _ = ((d : ℂ)⁻¹) • ((∑ u : ZMod d × ZMod d, phaseSpacePoint d u) * X).trace := by
          rw [smul_eq_mul, ← trace_sum, ← Matrix.sum_mul]
    _ = ((((d : ℂ)⁻¹) • ∑ u : ZMod d × ZMod d, phaseSpacePoint d u) * X).trace := by
          rw [← trace_smul, ← Matrix.smul_mul]
    _ = X.trace := by rw [sum_phaseSpacePoint hd, Matrix.one_mul]

/-- **Appendix A, Property 5 (`main.tex:981`)**: operator expansion `X = ∑_u 𝒲_X(u) A_u`. -/
theorem eq_sum_wignerFunc_smul_phaseSpacePoint {d : ℕ} [NeZero d] (hd : Odd d)
    (X : Matrix (ZMod d) (ZMod d) ℂ) :
    X = ∑ u : ZMod d × ZMod d, wignerFunc d X u • phaseSpacePoint d u := by
  ext j k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wignerFunc, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  have hexpand :
      (∑ u : ZMod d × ZMod d,
        (d : ℂ)⁻¹ * (∑ a : ZMod d, ∑ b : ZMod d, phaseSpacePoint d u a b * X b a) *
          phaseSpacePoint d u j k) =
      ∑ b : ZMod d, ∑ a : ZMod d, X b a *
        ((d : ℂ)⁻¹ * ∑ u₂ : ZMod d, ∑ u₁ : ZMod d,
          phaseSpacePoint d (u₁, u₂) a b * phaseSpacePoint d (u₁, u₂) j k) := by
    calc ∑ u : ZMod d × ZMod d,
          (d : ℂ)⁻¹ * (∑ a : ZMod d, ∑ b : ZMod d, phaseSpacePoint d u a b * X b a) *
            phaseSpacePoint d u j k
        = ∑ u : ZMod d × ZMod d, ∑ a : ZMod d, ∑ b : ZMod d,
            X b a * ((d : ℂ)⁻¹ * (phaseSpacePoint d u a b * phaseSpacePoint d u j k)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : ZMod d, ∑ b : ZMod d, ∑ u : ZMod d × ZMod d,
            X b a * ((d : ℂ)⁻¹ * (phaseSpacePoint d u a b * phaseSpacePoint d u j k)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b : ZMod d, ∑ a : ZMod d, X b a *
            ((d : ℂ)⁻¹ * ∑ u₂ : ZMod d, ∑ u₁ : ZMod d,
              phaseSpacePoint d (u₁, u₂) a b * phaseSpacePoint d (u₁, u₂) j k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hexpand]
  have hdelta (b a : ZMod d) :
      ((d : ℂ)⁻¹ * ∑ u₂ : ZMod d, ∑ u₁ : ZMod d,
        phaseSpacePoint d (u₁, u₂) a b * phaseSpacePoint d (u₁, u₂) j k) =
      if b = j ∧ a = k then 1 else 0 := by
    have hinner (u₂ : ZMod d) :
        (∑ u₁ : ZMod d, phaseSpacePoint d (u₁, u₂) a b * phaseSpacePoint d (u₁, u₂) j k) =
        if a = 2 * u₂ - b ∧ j = 2 * u₂ - k then
          if 2 * u₂ = b + k then (d : ℂ) else 0
        else 0 := by
      simp_rw [phaseSpacePoint_apply hd]
      by_cases hcond : a = 2 * u₂ - b ∧ j = 2 * u₂ - k
      · rw [ite_eq_left hcond]
        have hrw :
            (∑ u₁ : ZMod d,
              (if a = 2 * u₂ - b then zmodChar d (2 * u₁ * (u₂ - b)) else 0) *
              (if j = 2 * u₂ - k then zmodChar d (2 * u₁ * (u₂ - k)) else 0)) =
            ∑ u₁ : ZMod d, zmodChar d (u₁ * (2 * (2 * u₂ - (b + k)))) := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ← zmodChar_add]
          congr 1; ring
        rw [hrw, sum_zmodChar_mul d]
        simp only [two_mul_eq_zero_iff hd, sub_eq_zero]
      · rw [ite_eq_right hcond]
        exact Finset.sum_eq_zero fun u₁ _ => by
          by_cases ha : a = 2 * u₂ - b
          · have hj : j ≠ 2 * u₂ - k := fun h => hcond ⟨ha, h⟩
            rw [ite_eq_right hj, mul_zero]
          · rw [ite_eq_right ha, zero_mul]
    simp_rw [hinner]
    let u₀ : ZMod d := halfTwo d * (b + k)
    have hu₀ : 2 * u₀ = b + k := by
      simp only [u₀, ← mul_assoc, two_mul_halfTwo hd, one_mul]
    rw [Finset.sum_eq_single u₀ (fun u₂ _ hu₂ => by
      have hne : 2 * u₂ ≠ b + k := by
        intro h
        apply hu₂
        have : 2 * (u₂ - u₀) = 0 := by rw [mul_sub, h, hu₀, sub_self]
        exact sub_eq_zero.mp ((two_mul_eq_zero_iff hd).mp this)
      simp [hne]) (by simp)]
    rw [hu₀, ite_eq_left rfl]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hcond2 : (a = b + k - b ∧ j = b + k - k) ↔ (b = j ∧ a = k) := by
      simp only [add_sub_cancel_left, add_sub_cancel_right]
      tauto
    by_cases hbj : b = j ∧ a = k
    · rw [ite_eq_left (hcond2.mpr hbj), ite_eq_left hbj, inv_mul_cancel₀ hd0]
    · rw [ite_eq_right (mt hcond2.mp hbj), ite_eq_right hbj, mul_zero]
  simp_rw [hdelta]
  rw [Finset.sum_eq_single j (fun b _ hb => by
    exact Finset.sum_eq_zero fun a _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
  simp

/-- A matrix `X` has a **positive discrete Wigner function (PWF)** if `𝒲_X(u) ≥ 0`
(real and non-negative) for all `u ∈ ZMod d × ZMod d` (`main.tex:569`, `main.tex:985`). -/
def HasPositiveWigner (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ) : Prop :=
  ∀ u : ZMod d × ZMod d, (0 : ℂ) ≤ wignerFunc d X u

/-- Characterization of `HasPositiveWigner`. -/
theorem hasPositiveWigner_iff (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ) :
    HasPositiveWigner d X ↔ ∀ u : ZMod d × ZMod d, (0 : ℂ) ≤ wignerFunc d X u :=
  Iff.rfl

/-- The Wigner `ℓ₁`-norm `‖W_X‖₁ = ∑_u |𝒲_X(u)|` (`main.tex:583`, `main.tex:765`). -/
noncomputable def wignerL1Norm (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ) : ℝ :=
  ∑ u : ZMod d × ZMod d, ‖wignerFunc d X u‖

/-- Sum formula for `wignerL1Norm`. -/
theorem wignerL1Norm_eq_sum (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ) :
    wignerL1Norm d X = ∑ u : ZMod d × ZMod d, ‖wignerFunc d X u‖ := by rfl

/-- The **magic mana** `ℳ(ρ) = log₂ ∑_u |𝒲_ρ(u)|` (`main.tex:583`). -/
noncomputable def magicMana (d : ℕ) [NeZero d] (ρ : Matrix (ZMod d) (ZMod d) ℂ) : ℝ :=
  Real.logb 2 (wignerL1Norm d ρ)

/-- Logarithm formula for `magicMana`. -/
theorem magicMana_eq_logb (d : ℕ) [NeZero d] (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    magicMana d ρ = Real.logb 2 (wignerL1Norm d ρ) := by rfl

/-- For any trace-one matrix (in particular, any quantum state), `1 ≤ ‖W_ρ‖₁`. -/
theorem one_le_wignerL1Norm {d : ℕ} [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (htr : ρ.trace = 1) :
    1 ≤ wignerL1Norm d ρ := by
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∑ u : ZMod d × ZMod d, wignerFunc d ρ u‖ := by rw [sum_wignerFunc hd, htr]
    _ ≤ ∑ u : ZMod d × ZMod d, ‖wignerFunc d ρ u‖ := norm_sum_le _ _

/-- Magic mana is non-negative for every trace-one matrix (hence every density matrix). -/
theorem magicMana_nonneg {d : ℕ} [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (htr : ρ.trace = 1) :
    0 ≤ magicMana d ρ :=
  Real.logb_nonneg (by norm_num) (one_le_wignerL1Norm hd htr)

/-- A Hermitian trace-one matrix has `‖W_ρ‖₁ = 1` iff it has a positive Wigner function. -/
theorem wignerL1Norm_eq_one_iff_hasPositiveWigner {d : ℕ} [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    wignerL1Norm d ρ = 1 ↔ HasPositiveWigner d ρ := by
  have him (u : ZMod d × ZMod d) : (wignerFunc d ρ u).im = 0 := by
    have hconj : star (wignerFunc d ρ u) = wignerFunc d ρ u := by
      rw [wignerFunc, star_mul']
      congr 1
      · simp
      · rw [← trace_conjTranspose, conjTranspose_mul, hH.eq,
          (phaseSpacePoint_isHermitian hd u).eq, trace_mul_comm]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hnorm (u : ZMod d × ZMod d) : ‖wignerFunc d ρ u‖ = |(wignerFunc d ρ u).re| := by
    have heq : wignerFunc d ρ u = ((wignerFunc d ρ u).re : ℂ) :=
      Complex.ext rfl (by simp [him u])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hsum_re : ∑ u : ZMod d × ZMod d, (wignerFunc d ρ u).re = 1 := by
    have := congrArg Complex.re (sum_wignerFunc hd ρ)
    simpa [htr] using this
  constructor
  · intro hl1 u
    have hdiff :
        ∑ v : ZMod d × ZMod d, (|(wignerFunc d ρ v).re| - (wignerFunc d ρ v).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_re]
      simp_rw [← hnorm]
      change wignerL1Norm d ρ - 1 = 0
      linarith
    have hnonneg : ∀ v ∈ (Finset.univ : Finset (ZMod d × ZMod d)),
        0 ≤ |(wignerFunc d ρ v).re| - (wignerFunc d ρ v).re :=
      fun v _ => sub_nonneg.mpr (le_abs_self _)
    have hu := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff u (Finset.mem_univ u)
    have hre : 0 ≤ (wignerFunc d ρ u).re := by
      have habs : |(wignerFunc d ρ u).re| = (wignerFunc d ρ u).re := sub_eq_zero.mp hu
      rw [← habs]; exact abs_nonneg _
    exact Complex.le_def.mpr ⟨hre, (him u).symm⟩
  · intro hpwf
    rw [wignerL1Norm]
    calc ∑ u : ZMod d × ZMod d, ‖wignerFunc d ρ u‖
        = ∑ u : ZMod d × ZMod d, (wignerFunc d ρ u).re := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hnorm u, abs_of_nonneg (Complex.le_def.mp (hpwf u)).1]
      _ = 1 := hsum_re

/-- A density matrix has zero mana iff it has a positive Wigner function. -/
theorem magicMana_eq_zero_iff {d : ℕ} [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : IsDensityMatrix ρ) :
    magicMana d ρ = 0 ↔ HasPositiveWigner d ρ := by
  rw [magicMana, ← wignerL1Norm_eq_one_iff_hasPositiveWigner hd hρ.posSemidef.isHermitian
    hρ.trace_eq_one]
  have hpos : 0 < wignerL1Norm d ρ :=
    lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hd hρ.trace_eq_one)
  constructor
  · intro h
    have h2 : (2 : ℝ) ^ (Real.logb 2 (wignerL1Norm d ρ)) = (2 : ℝ) ^ (0 : ℝ) := by rw [h]
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_zero] at h2
    exact h2
  · intro h
    rw [h, Real.logb_one]

/-! ### Composite odd-dimensional tensor-product systems -/

/-- Computational basis of a composite odd-dimensional system `⨂_{i : Fin k} ℋ_{d_i}`
(`main.tex:559`, `main.tex:966`). -/
abbrev OddBasis {k : ℕ} (ds : Fin k → ℕ) : Type := ∀ i : Fin k, ZMod (ds i)

/-- Discrete phase space of a composite odd-dimensional system `⨂_{i : Fin k} ℋ_{d_i}`. -/
abbrev OddPhase {k : ℕ} (ds : Fin k → ℕ) : Type := ∀ i : Fin k, ZMod (ds i) × ZMod (ds i)

/-- Total Hilbert-space dimension `∏ i, d_i` of a composite odd-dimensional system. -/
def oddDim {k : ℕ} (ds : Fin k → ℕ) : ℕ := ∏ i : Fin k, ds i

/-- Product formula for `oddDim`. -/
theorem oddDim_eq_prod {k : ℕ} (ds : Fin k → ℕ) : oddDim ds = ∏ i : Fin k, ds i := by rfl

/-- Cardinality of `OddBasis ds` equals `oddDim ds`. -/
theorem card_oddBasis {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)] :
    Fintype.card (OddBasis ds) = oddDim ds := by
  simp [OddBasis, oddDim, Fintype.card_pi, ZMod.card]

/-- `oddDim ds` is nonzero when every factor `ds i` is nonzero. -/
theorem oddDim_ne_zero {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)] :
    oddDim ds ≠ 0 := by
  rw [oddDim, Finset.prod_ne_zero_iff]
  exact fun i _ => NeZero.ne (ds i)

/-- Phase-space point operator `A_{u₁, ..., u_k} = ⨂_i A_{u_i}^{(d_i)}` on a composite
odd-dimensional system (`main.tex:559`, `main.tex:966`). -/
noncomputable def tensorPhaseSpacePoint {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (u : OddPhase ds) : Matrix (OddBasis ds) (OddBasis ds) ℂ :=
  Matrix.of fun j l => ∏ i : Fin k, phaseSpacePoint (ds i) (u i) (j i) (l i)

/-- Entry evaluation of `tensorPhaseSpacePoint`. -/
theorem tensorPhaseSpacePoint_apply {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (u : OddPhase ds) (j l : OddBasis ds) :
    tensorPhaseSpacePoint ds u j l =
      ∏ i : Fin k, phaseSpacePoint (ds i) (u i) (j i) (l i) := by rfl

/-- Product-matrix multiplication factors coordinatewise via `Fintype.prod_sum`. -/
private theorem matrix_mul_pi_prod {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (M N : ∀ i : Fin k, Matrix (ZMod (ds i)) (ZMod (ds i)) ℂ) (j l : OddBasis ds) :
    ((Matrix.of fun a b : OddBasis ds => ∏ i, M i (a i) (b i)) *
      (Matrix.of fun a b : OddBasis ds => ∏ i, N i (a i) (b i))) j l =
      ∏ i : Fin k, (M i * N i) (j i) (l i) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i m => M i (j i) m * N i m (l i))).symm

/-- Trace of a coordinatewise product matrix equals the product of traces. -/
private theorem matrix_trace_pi_prod {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (M : ∀ i : Fin k, Matrix (ZMod (ds i)) (ZMod (ds i)) ℂ) :
    (Matrix.of fun a b : OddBasis ds => ∏ i, M i (a i) (b i)).trace =
      ∏ i : Fin k, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum (fun i m => M i m m)).symm

/-- **Appendix A, Property 1** for composite odd systems:
`tensorPhaseSpacePoint ds u` is Hermitian. -/
theorem tensorPhaseSpacePoint_isHermitian {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) (u : OddPhase ds) :
    (tensorPhaseSpacePoint ds u).IsHermitian := by
  ext j l
  rw [conjTranspose_apply, tensorPhaseSpacePoint_apply, tensorPhaseSpacePoint_apply,
    Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [conjTranspose_apply, Complex.star_def] using
    congr_fun (congr_fun (phaseSpacePoint_isHermitian (hds i) (u i)).eq (j i)) (l i)

/-- **Appendix A, Property 2** for composite odd systems: `(1 / D) ∑_u A_u = I`. -/
theorem sum_tensorPhaseSpacePoint {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) :
    ((oddDim ds : ℂ)⁻¹) • ∑ u : OddPhase ds, tensorPhaseSpacePoint ds u = 1 := by
  ext j l
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, tensorPhaseSpacePoint_apply,
    oddDim, Nat.cast_prod, Matrix.one_apply]
  rw [← Finset.prod_inv_distrib,
    ← Fintype.prod_sum (fun i ui => phaseSpacePoint (ds i) ui (j i) (l i)),
    ← Finset.prod_mul_distrib]
  have hcoord (i : Fin k) :
      ((ds i : ℂ)⁻¹) *
        (∑ ui : ZMod (ds i) × ZMod (ds i), phaseSpacePoint (ds i) ui (j i) (l i)) =
        if j i = l i then 1 else 0 := by
    have h := congr_fun (congr_fun (sum_phaseSpacePoint (hds i)) (j i)) (l i)
    simpa [Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply] using h
  simp_rw [hcoord]
  by_cases hjl : j = l
  · subst hjl; simp
  · rw [ite_eq_right hjl]
    have hex : ∃ i, j i ≠ l i := by
      by_contra hall
      push Not at hall
      exact hjl (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Appendix A, Property 3** for composite odd systems: `Tr(A_u A_v) = D δ_{u, v}`. -/
theorem trace_tensorPhaseSpacePoint_mul {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) (u v : OddPhase ds) :
    (tensorPhaseSpacePoint ds u * tensorPhaseSpacePoint ds v).trace =
      if u = v then (oddDim ds : ℂ) else 0 := by
  have hmul : tensorPhaseSpacePoint ds u * tensorPhaseSpacePoint ds v =
      Matrix.of fun j l =>
        ∏ i, (phaseSpacePoint (ds i) (u i) * phaseSpacePoint (ds i) (v i)) (j i) (l i) := by
    ext j l
    exact matrix_mul_pi_prod ds (fun i => phaseSpacePoint (ds i) (u i))
      (fun i => phaseSpacePoint (ds i) (v i)) j l
  rw [hmul, matrix_trace_pi_prod ds]
  simp_rw [trace_phaseSpacePoint_mul (hds _)]
  by_cases huv : u = v
  · subst huv; simp [oddDim]
  · rw [ite_eq_right huv]
    have hex : ∃ i, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Appendix A, Property 4** for composite odd systems: `Tr(A_u) = 1`. -/
theorem trace_tensorPhaseSpacePoint {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) (u : OddPhase ds) :
    (tensorPhaseSpacePoint ds u).trace = 1 := by
  rw [tensorPhaseSpacePoint, matrix_trace_pi_prod ds]
  simp [trace_phaseSpacePoint (hds _)]

/-- Coordinatewise phase-space transpose involution on `OddPhase ds`. -/
def tensorPhaseTransposeEquiv {k : ℕ} (ds : Fin k → ℕ) : OddPhase ds ≃ OddPhase ds where
  toFun u i := (phaseTransposeEquiv (ds i)) (u i)
  invFun u i := (phaseTransposeEquiv (ds i)).symm (u i)
  left_inv u := funext fun i => (phaseTransposeEquiv (ds i)).left_inv (u i)
  right_inv u := funext fun i => (phaseTransposeEquiv (ds i)).right_inv (u i)

/-- `tensorPhaseTransposeEquiv` is an involution. -/
theorem tensorPhaseTransposeEquiv_involutive {k : ℕ} (ds : Fin k → ℕ) (u : OddPhase ds) :
    tensorPhaseTransposeEquiv ds (tensorPhaseTransposeEquiv ds u) = u := by
  funext i
  exact phaseTransposeEquiv_involutive (ds i) (u i)

/-- **Appendix A, Property 6** for composite odd systems:
`(tensorPhaseSpacePoint ds u)ᵀ = tensorPhaseSpacePoint ds (tensorPhaseTransposeEquiv ds u)`. -/
theorem transpose_tensorPhaseSpacePoint {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) (u : OddPhase ds) :
    (tensorPhaseSpacePoint ds u)ᵀ =
      tensorPhaseSpacePoint ds (tensorPhaseTransposeEquiv ds u) := by
  ext j l
  simp only [transpose_apply, tensorPhaseSpacePoint_apply, tensorPhaseTransposeEquiv,
    Equiv.coe_fn_mk, phaseTransposeEquiv]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [transpose_apply] using
    congr_fun (congr_fun (transpose_phaseSpacePoint (hds i) (u i)) (j i)) (l i)

/-- Discrete Wigner function on a composite odd-dimensional system `⨂_i ℋ_{d_i}`. -/
noncomputable def tensorWignerFunc {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) : ℂ :=
  ((oddDim ds : ℂ)⁻¹) * (tensorPhaseSpacePoint ds u * X).trace

/-- Trace formula for `tensorWignerFunc`. -/
theorem tensorWignerFunc_eq_trace {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) :
    tensorWignerFunc ds X u = ((oddDim ds : ℂ)⁻¹) * (tensorPhaseSpacePoint ds u * X).trace := by rfl

/-- Linearity of `tensorWignerFunc` (zero). -/
theorem tensorWignerFunc_zero {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)] (u : OddPhase ds) :
    tensorWignerFunc ds 0 u = 0 := by
  simp [tensorWignerFunc]

/-- Linearity of `tensorWignerFunc` (addition). -/
theorem tensorWignerFunc_add {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X Y : Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) :
    tensorWignerFunc ds (X + Y) u = tensorWignerFunc ds X u + tensorWignerFunc ds Y u := by
  simp [tensorWignerFunc, trace_add, mul_add]

/-- Linearity of `tensorWignerFunc` (subtraction). -/
theorem tensorWignerFunc_sub {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X Y : Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) :
    tensorWignerFunc ds (X - Y) u = tensorWignerFunc ds X u - tensorWignerFunc ds Y u := by
  simp [tensorWignerFunc, trace_sub, mul_sub]

/-- Linearity of `tensorWignerFunc` (scalar multiplication). -/
theorem tensorWignerFunc_smul {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)] (c : ℂ)
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) :
    tensorWignerFunc ds (c • X) u = c * tensorWignerFunc ds X u := by
  simp only [tensorWignerFunc, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

/-- Linearity of `tensorWignerFunc` (finite sum). -/
theorem tensorWignerFunc_sum {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)] {α : Type*}
    (s : Finset α) (X : α → Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) :
    tensorWignerFunc ds (∑ a ∈ s, X a) u = ∑ a ∈ s, tensorWignerFunc ds (X a) u := by
  simp [tensorWignerFunc, trace_sum, Finset.mul_sum]

/-- The composite Wigner function of `A_v` is `δ_{u, v}`. -/
theorem tensorWignerFunc_tensorPhaseSpacePoint {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) (u v : OddPhase ds) :
    tensorWignerFunc ds (tensorPhaseSpacePoint ds v) u = if u = v then 1 else 0 := by
  rw [tensorWignerFunc, trace_tensorPhaseSpacePoint_mul hds u v]
  have hD0 : (oddDim ds : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDim_ne_zero ds)
  by_cases h : u = v <;> simp [h, inv_mul_cancel₀ hD0]

/-- Sum of `tensorWignerFunc` equals the trace. -/
theorem sum_tensorWignerFunc {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
    ∑ u : OddPhase ds, tensorWignerFunc ds X u = X.trace := by
  calc ∑ u : OddPhase ds, tensorWignerFunc ds X u
      = ((oddDim ds : ℂ)⁻¹) * ∑ u : OddPhase ds, (tensorPhaseSpacePoint ds u * X).trace := by
          simp only [tensorWignerFunc, ← Finset.mul_sum]
    _ = ((oddDim ds : ℂ)⁻¹) • ((∑ u : OddPhase ds, tensorPhaseSpacePoint ds u) * X).trace := by
          rw [smul_eq_mul, ← trace_sum, ← Matrix.sum_mul]
    _ = ((((oddDim ds : ℂ)⁻¹) • ∑ u : OddPhase ds, tensorPhaseSpacePoint ds u) * X).trace := by
          rw [← trace_smul, ← Matrix.smul_mul]
    _ = X.trace := by rw [sum_tensorPhaseSpacePoint hds, Matrix.one_mul]

/-- **Appendix A, Property 5** for composite odd systems: `X = ∑_u 𝒲_X(u) A_u`. -/
theorem eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint {k : ℕ} {ds : Fin k → ℕ}
    [∀ i, NeZero (ds i)] (hds : ∀ i, Odd (ds i))
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
    X = ∑ u : OddPhase ds, tensorWignerFunc ds X u • tensorPhaseSpacePoint ds u := by
  have hsingle (a b : OddBasis ds) :
      Matrix.single a b (1 : ℂ) =
        ∑ u : OddPhase ds,
          tensorWignerFunc ds (Matrix.single a b (1 : ℂ)) u • tensorPhaseSpacePoint ds u := by
    ext j l
    have hcoord (i : Fin k) :
        Matrix.single (a i) (b i) (1 : ℂ) (j i) (l i) =
          ∑ ui : ZMod (ds i) × ZMod (ds i),
            wignerFunc (ds i) (Matrix.single (a i) (b i) 1) ui *
              phaseSpacePoint (ds i) ui (j i) (l i) := by
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congr_fun (congr_fun (eq_sum_wignerFunc_smul_phaseSpacePoint (hds i)
          (Matrix.single (a i) (b i) 1)) (j i)) (l i)
    have hprod_single :
        Matrix.single a b (1 : ℂ) j l =
          ∏ i : Fin k, Matrix.single (a i) (b i) (1 : ℂ) (j i) (l i) := by
      simp only [Matrix.single_apply]
      by_cases h : a = j ∧ b = l
      · rcases h with ⟨rfl, rfl⟩; simp
      · rw [ite_eq_right h]
        have hex : ∃ i, ¬(a i = j i ∧ b i = l i) := by
          by_contra hall
          push Not at hall
          exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    have hw_single (u : OddPhase ds) :
        tensorWignerFunc ds (Matrix.single a b (1 : ℂ)) u =
          ∏ i : Fin k, wignerFunc (ds i) (Matrix.single (a i) (b i) 1) (u i) := by
      have htr_one (M : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
          (M * Matrix.single a b (1 : ℂ)).trace = M b a := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single b (fun x _ hx => by
          exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp)]
        rw [Finset.sum_eq_single a (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
        simp
      have htr_i (i : Fin k) (M : Matrix (ZMod (ds i)) (ZMod (ds i)) ℂ) :
          (M * Matrix.single (a i) (b i) (1 : ℂ)).trace = M (b i) (a i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single (b i) (fun x _ hx => by
          exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp)]
        rw [Finset.sum_eq_single (a i) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
        simp
      simp only [tensorWignerFunc, wignerFunc, htr_one, htr_i, tensorPhaseSpacePoint_apply,
        oddDim, Nat.cast_prod]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    rw [hprod_single]
    simp_rw [hcoord, Fintype.prod_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hw_single, tensorPhaseSpacePoint_apply, ← Finset.prod_mul_distrib]
  have hdecomp : X = ∑ a : OddBasis ds, ∑ b : OddBasis ds, X a b • Matrix.single a b (1 : ℂ) := by
    ext j l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun a _ ha => by
      exact Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  conv_lhs => rw [hdecomp]
  have hrhs :
      (∑ u : OddPhase ds, tensorWignerFunc ds X u • tensorPhaseSpacePoint ds u) =
      ∑ a : OddBasis ds, ∑ b : OddBasis ds, X a b •
        (∑ u : OddPhase ds,
          tensorWignerFunc ds (Matrix.single a b 1) u • tensorPhaseSpacePoint ds u) := by
    have hlin (u : OddPhase ds) :
        tensorWignerFunc ds X u =
          ∑ a : OddBasis ds, ∑ b : OddBasis ds,
            X a b * tensorWignerFunc ds (Matrix.single a b 1) u := by
      conv_lhs => rw [hdecomp]
      simp only [tensorWignerFunc, trace_sum, Finset.mul_sum,
        Matrix.mul_smul, trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hlin, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [← hsingle a b]

/-- Positive Wigner function predicate on a composite odd-dimensional system. -/
def TensorHasPositiveWigner {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) : Prop :=
  ∀ u : OddPhase ds, (0 : ℂ) ≤ tensorWignerFunc ds X u

/-- Characterization of `TensorHasPositiveWigner`. -/
theorem tensorHasPositiveWigner_iff {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
    TensorHasPositiveWigner ds X ↔ ∀ u : OddPhase ds, (0 : ℂ) ≤ tensorWignerFunc ds X u :=
  Iff.rfl

/-- Wigner `ℓ₁`-norm on a composite odd-dimensional system. -/
noncomputable def tensorWignerL1Norm {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) : ℝ :=
  ∑ u : OddPhase ds, ‖tensorWignerFunc ds X u‖

/-- Sum formula for `tensorWignerL1Norm`. -/
theorem tensorWignerL1Norm_eq_sum {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
    tensorWignerL1Norm ds X = ∑ u : OddPhase ds, ‖tensorWignerFunc ds X u‖ := by rfl

/-- Magic mana on a composite odd-dimensional system. -/
noncomputable def tensorMagicMana {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (ρ : Matrix (OddBasis ds) (OddBasis ds) ℂ) : ℝ :=
  Real.logb 2 (tensorWignerL1Norm ds ρ)

/-- Logarithm formula for `tensorMagicMana`. -/
theorem tensorMagicMana_eq_logb {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (ρ : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
    tensorMagicMana ds ρ = Real.logb 2 (tensorWignerL1Norm ds ρ) := by rfl

/-- For any trace-one matrix on a composite odd system, `1 ≤ tensorWignerL1Norm ds ρ`. -/
theorem one_le_tensorWignerL1Norm {k : ℕ} {ds : Fin k → ℕ} [∀ i, NeZero (ds i)]
    (hds : ∀ i, Odd (ds i)) {ρ : Matrix (OddBasis ds) (OddBasis ds) ℂ} (htr : ρ.trace = 1) :
    1 ≤ tensorWignerL1Norm ds ρ := by
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∑ u : OddPhase ds, tensorWignerFunc ds ρ u‖ := by rw [sum_tensorWignerFunc hds, htr]
    _ ≤ ∑ u : OddPhase ds, ‖tensorWignerFunc ds ρ u‖ := norm_sum_le _ _

/-! ### Tensor powers `ρ^{⊗ n}` and additivity of magic mana -/

/-- The `n`-fold tensor power `ρ^{⊗ n}` on `(Fin n → ZMod d)`. -/
def tensorPow (n : ℕ) {d : ℕ} (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  Matrix.of fun j l => ∏ i : Fin n, ρ (j i) (l i)

/-- Entry evaluation of `tensorPow`. -/
theorem tensorPow_apply (n : ℕ) {d : ℕ} (ρ : Matrix (ZMod d) (ZMod d) ℂ)
    (j l : Fin n → ZMod d) :
    tensorPow n ρ j l = ∏ i : Fin n, ρ (j i) (l i) := by rfl

/-- The `n`-fold tensor power of a density matrix is a density matrix. -/
theorem isDensityMatrix_tensorPow (n : ℕ) {d : ℕ} [NeZero d]
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorPow n ρ) := by
  constructor
  · let K : Fin n → (Fin n → ZMod d) → (Fin n → ZMod d) → ℂ :=
      fun i => ρ.submatrix (fun j => j i) (fun j => j i)
    have hpsd := TauCeti.posSemidef_schur_finset_prod (s := Finset.univ) (K := K)
      fun i _ => hρ.posSemidef.submatrix (fun j : Fin n → ZMod d => j i)
    exact hpsd
  · rw [tensorPow, matrix_trace_pi_prod (fun _ : Fin n => d)]
    simp [hρ.trace_eq_one]

/-- The discrete Wigner function of `ρ^{⊗ n}` factors multiplicatively across copies. -/
theorem tensorWignerFunc_tensorPow (n : ℕ) {d : ℕ} [NeZero d]
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) (u : OddPhase (fun _ : Fin n => d)) :
    tensorWignerFunc (fun _ : Fin n => d) (tensorPow n ρ) u =
      ∏ i : Fin n, wignerFunc d ρ (u i) := by
  have hmul :
      tensorPhaseSpacePoint (fun _ : Fin n => d) u * tensorPow n ρ =
        Matrix.of fun j l => ∏ i : Fin n, (phaseSpacePoint d (u i) * ρ) (j i) (l i) := by
    ext j l
    exact matrix_mul_pi_prod (fun _ : Fin n => d) (fun i => phaseSpacePoint d (u i))
      (fun _ => ρ) j l
  rw [tensorWignerFunc, hmul, matrix_trace_pi_prod (fun _ : Fin n => d)]
  simp only [wignerFunc, oddDim, Nat.cast_prod]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

/-- Multiplicativity of the Wigner `ℓ₁`-norm under tensor powers:
`‖W_{ρ^{⊗ n}}‖₁ = ‖W_ρ‖₁ ^ n`. -/
theorem tensorWignerL1Norm_tensorPow (n : ℕ) {d : ℕ} [NeZero d]
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    tensorWignerL1Norm (fun _ : Fin n => d) (tensorPow n ρ) = (wignerL1Norm d ρ) ^ n := by
  simp only [tensorWignerL1Norm, tensorWignerFunc_tensorPow, norm_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) u => ‖wignerFunc d ρ u‖)]
  simp [wignerL1Norm]

/-- **Additivity of magic mana under tensor powers** (`main.tex:585`):
`ℳ(ρ^{⊗ n}) = n · ℳ(ρ)`. -/
theorem tensorMagicMana_tensorPow (n : ℕ) {d : ℕ} [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : IsDensityMatrix ρ) :
    tensorMagicMana (fun _ : Fin n => d) (tensorPow n ρ) = n * magicMana d ρ := by
  have hpos : 0 < wignerL1Norm d ρ :=
    lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hd hρ.trace_eq_one)
  rw [tensorMagicMana, tensorWignerL1Norm_tensorPow, magicMana, Real.logb_pow]

/-! ### Single-qudit to `Fin 1` composite bridge -/

/-- Canonical basis equivalence `ZMod d ≃ OddBasis (fun _ : Fin 1 => d)`. -/
def singleOddBasisEquiv (d : ℕ) : ZMod d ≃ OddBasis (fun _ : Fin 1 => d) :=
  (Equiv.funUnique (Fin 1) (ZMod d)).symm

/-- Canonical phase-space equivalence `(ZMod d × ZMod d) ≃ OddPhase (fun _ : Fin 1 => d)`. -/
def singleOddPhaseEquiv (d : ℕ) : (ZMod d × ZMod d) ≃ OddPhase (fun _ : Fin 1 => d) :=
  (Equiv.funUnique (Fin 1) (ZMod d × ZMod d)).symm

/-- Under the `Fin 1` equivalence, `tensorPhaseSpacePoint` matches `phaseSpacePoint`. -/
theorem tensorPhaseSpacePoint_finOne (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    (tensorPhaseSpacePoint (fun _ : Fin 1 => d) (singleOddPhaseEquiv d u)).submatrix
        (singleOddBasisEquiv d) (singleOddBasisEquiv d) =
      phaseSpacePoint d u := by
  ext j l
  simp [tensorPhaseSpacePoint_apply, singleOddBasisEquiv, singleOddPhaseEquiv]

/-- Under the `Fin 1` equivalence, `tensorWignerFunc` matches `wignerFunc`. -/
theorem tensorWignerFunc_finOne (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    tensorWignerFunc (fun _ : Fin 1 => d)
        (X.submatrix (singleOddBasisEquiv d).symm (singleOddBasisEquiv d).symm)
        (singleOddPhaseEquiv d u) =
      wignerFunc d X u := by
  have hodd : oddDim (fun _ : Fin 1 => d) = d := by simp [oddDim]
  simp only [tensorWignerFunc, hodd, wignerFunc]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (singleOddBasisEquiv d).symm _ _ fun j => ?_
  refine Fintype.sum_equiv (singleOddBasisEquiv d).symm _ _ fun l => ?_
  simp [tensorPhaseSpacePoint_apply, singleOddBasisEquiv, singleOddPhaseEquiv]

end Papers.arxiv_2405_17356
