module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangwu Xu, Yanze Yang, Yiran Jia, "A CRT
   Framework for Montgomery-Type Modular Reduction", arXiv:2402.00675,
   https://arxiv.org/abs/2402.00675. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Modular Arithmetic and Qin's CRT Identity (`arXiv:2402.00675`)

This module formalizes the foundational modular arithmetic primitives and the Chinese Remainder
Theorem (CRT) identity from Sections 2.2 and 3 of `arXiv:2402.00675`:

* `modInv`: the canonical positive modular inverse `a⁻¹ mod m` in `{0, …, m - 1}` (and in
  `{1, …, m - 1}` when `1 < m` and `Nat.Coprime a m`), backed by `ZMod.inv`.
* `signedMod`: the symmetric signed residue `a mod± N` lying in `[-N / 2, N / 2)` (Section 2.2.2,
  `main.tex:335-336`, and Section 3.3, `main.tex:705-725`), together with its bridge to
  `ZMod.valMinAbs` for odd moduli.
* `signedFloor`: the signed floor `⌊x⌋_s = sgn(x) ⌊|x|⌋` (Section 2.2.4, `main.tex:388-395`)
  and its identification with `Int.tdiv` on rational quotients.
* `twosComplementArithShift_eq_floor`: the two's-complement arithmetic right-shift identity
  (Section 2.2.4, `main.tex:417-427`).
* `qin_identity`: Proposition 3.1 (`\label{qin:iden}`, `main.tex:559-573`),
  `p⁻¹ p + R⁻¹ R = 1 + p R`, and its CRT consequences (`\label{eq:crt0}`,
  `main.tex:575-585`).
-/

public section

namespace Papers.arxiv_2402_00675

/-! ### Canonical positive modular inverse -/

/-- Canonical modular inverse of `a` modulo `m` in `{0, …, m - 1}`, defined as
`((a : ZMod m)⁻¹).val`. For `1 < m` and `Nat.Coprime a m`, it lies in `{1, …, m - 1}`. -/
@[expose] def modInv (a m : ℕ) : ℕ :=
  ((a : ZMod m)⁻¹).val

/-- The canonical modular inverse `modInv a m` is strictly less than `m` when `0 < m`. -/
theorem modInv_lt {a m : ℕ} (hm : 0 < m) : modInv a m < m := by
  have : NeZero m := ⟨hm.ne'⟩
  exact ZMod.val_lt _

/-- For coprime `a` and `m` with `1 < m`, `modInv a m` is strictly positive. -/
theorem modInv_pos {a m : ℕ} (hm : 1 < m) (hcop : a.Coprime m) : 0 < modInv a m := by
  have : NeZero m := ⟨by omega⟩
  by_contra h
  have hzero : ((a : ZMod m)⁻¹).val = 0 := by
    change modInv a m = 0
    omega
  have hinv0 : (a : ZMod m)⁻¹ = 0 := by
    rw [← ZMod.natCast_zmod_val ((a : ZMod m)⁻¹), hzero, Nat.cast_zero]
  have hmul : (a : ZMod m) * (a : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one a hcop
  rw [hinv0, mul_zero] at hmul
  have h1 : (1 : ZMod m) = 0 := hmul.symm
  rw [ZMod.one_eq_zero_iff] at h1
  omega

/-- `modInv a m * a ≡ 1 [MOD m]` whenever `a` and `m` are coprime. -/
theorem modInv_mul_modEq {a m : ℕ} (hcop : a.Coprime m) : modInv a m * a ≡ 1 [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.val_inv_mul hcop

/-- `a * modInv a m ≡ 1 [MOD m]` whenever `a` and `m` are coprime. -/
theorem mul_modInv_modEq {a m : ℕ} (hcop : a.Coprime m) : a * modInv a m ≡ 1 [MOD m] := by
  simpa [mul_comm] using modInv_mul_modEq hcop

/-- Integer-cast form of `modInv_mul_modEq`: `(modInv a m : ℤ) * a ≡ 1 [ZMOD m]`. -/
theorem modInv_mul_modEq_int {a m : ℕ} (hcop : a.Coprime m) :
    (modInv a m : ℤ) * (a : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
  exact_mod_cast modInv_mul_modEq hcop

/-- Integer-cast form of `mul_modInv_modEq`: `(a : ℤ) * modInv a m ≡ 1 [ZMOD m]`. -/
theorem mul_modInv_modEq_int {a m : ℕ} (hcop : a.Coprime m) :
    (a : ℤ) * (modInv a m : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
  exact_mod_cast mul_modInv_modEq hcop

/-- Uniqueness of `modInv a m`: any `x < m` with `x * a ≡ 1 [MOD m]` equals `modInv a m`. -/
theorem modInv_eq_of_mul_modEq {a m x : ℕ} (hm : 0 < m) (hcop : a.Coprime m)
    (hx : x < m) (hxa : x * a ≡ 1 [MOD m]) : modInv a m = x := by
  have h1 : modInv a m * a ≡ x * a [MOD m] := (modInv_mul_modEq hcop).trans hxa.symm
  have h2 : modInv a m ≡ x [MOD m] := Nat.ModEq.cancel_right_of_coprime hcop.symm h1
  exact h2.eq_of_lt_of_lt (modInv_lt hm) hx

/-! ### Signed modular reduction `a mod± N` in `[-N / 2, N / 2)` -/

/-- The signed modular residue `a mod± N` in `[-N / 2, N / 2)` as defined in Section 2.2.2
(`main.tex:335-336`) and Section 3.3 (`main.tex:705-725`): given the least nonnegative remainder
`r = a % N`, it returns `r` if `2 * r < N` and `r - N` otherwise. -/
@[expose] def signedMod (a : ℤ) (N : ℕ) : ℤ :=
  let r := a % (N : ℤ)
  if 2 * r < (N : ℤ) then r else r - (N : ℤ)

/-- `signedMod a N` is congruent to `a` modulo `N`. -/
theorem signedMod_modEq (a : ℤ) (N : ℕ) : signedMod a N ≡ a [ZMOD (N : ℤ)] := by
  dsimp only [signedMod]
  split_ifs
  · exact Int.mod_modEq a N
  · have h1 : a % (N : ℤ) - (N : ℤ) ≡ a % (N : ℤ) [ZMOD (N : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    exact h1.trans (Int.mod_modEq a N)

/-- `signedMod a N` lies in the half-open symmetric interval `[-N / 2, N / 2)`, written in
integer arithmetic as `-N ≤ 2 * signedMod a N ∧ 2 * signedMod a N < N`. -/
theorem signedMod_bounds (a : ℤ) {N : ℕ} (hN : 0 < N) :
    -(N : ℤ) ≤ 2 * signedMod a N ∧ 2 * signedMod a N < (N : ℤ) := by
  have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hlo : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a hN0.ne'
  have hhi : a % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos a hN0
  dsimp only [signedMod]
  split_ifs with h
  · constructor <;> linarith
  · constructor <;> linarith

/-- For an even modulus `N = 2 * k` with `0 < k`, `signedMod a (2 * k)` lies in `[-k, k)`. -/
theorem signedMod_bounds_even (a : ℤ) {k : ℕ} (hk : 0 < k) :
    -(k : ℤ) ≤ signedMod a (2 * k) ∧ signedMod a (2 * k) < (k : ℤ) := by
  have hb := signedMod_bounds a (N := 2 * k) (by omega)
  push_cast at hb
  constructor <;> linarith

/-- For an odd modulus `p`, `signedMod a p` satisfies the strict symmetric bounds
`-p < 2 * signedMod a p ∧ 2 * signedMod a p < p` (i.e., `-p / 2 < signedMod a p < p / 2`). -/
theorem signedMod_bounds_odd (a : ℤ) {p : ℕ} (hp : Odd p) :
    -(p : ℤ) < 2 * signedMod a p ∧ 2 * signedMod a p < (p : ℤ) := by
  have hpos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  have hb := signedMod_bounds a hpos
  refine ⟨?_, hb.2⟩
  rcases hp with ⟨k, rfl⟩
  have hne : -(2 * (k : ℤ) + 1) ≠ 2 * signedMod a (2 * k + 1) := by omega
  push_cast at hb ⊢
  omega

/-- Unique characterization of `signedMod a N`: `signedMod a N = y` iff `y ≡ a [ZMOD N]` and
`-N ≤ 2 * y < N`. -/
theorem signedMod_eq_iff (a : ℤ) {N : ℕ} (hN : 0 < N) (y : ℤ) :
    signedMod a N = y ↔ y ≡ a [ZMOD (N : ℤ)] ∧ -(N : ℤ) ≤ 2 * y ∧ 2 * y < (N : ℤ) := by
  constructor
  · rintro rfl
    exact ⟨signedMod_modEq a N, signedMod_bounds a hN⟩
  · rintro ⟨hmod, hlo, hhi⟩
    have hdiff : signedMod a N ≡ y [ZMOD (N : ℤ)] := (signedMod_modEq a N).trans hmod.symm
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hdiff
    have hb := signedMod_bounds a hN
    have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    linarith

/-- Any integer `y` already in `[-N / 2, N / 2)` is fixed by `signedMod · N`. -/
theorem signedMod_self_of_bounds {N : ℕ} (hN : 0 < N) {y : ℤ}
    (hlo : -(N : ℤ) ≤ 2 * y) (hhi : 2 * y < (N : ℤ)) : signedMod y N = y :=
  (signedMod_eq_iff y hN y).2 ⟨Int.ModEq.rfl, hlo, hhi⟩

/-- Congruent integers modulo `N` have equal signed residues modulo `N`. -/
theorem signedMod_eq_of_modEq {a b : ℤ} {N : ℕ} (hN : 0 < N) (h : a ≡ b [ZMOD (N : ℤ)]) :
    signedMod a N = signedMod b N :=
  (signedMod_eq_iff a hN (signedMod b N)).2
    ⟨(signedMod_modEq b N).trans h.symm, signedMod_bounds b hN⟩

/-- For an odd modulus `p`, `signedMod a p` coincides with Mathlib's `ZMod.valMinAbs (a : ZMod p)`.
-/
theorem signedMod_eq_valMinAbs_of_odd (a : ℤ) {p : ℕ} (hp : Odd p) :
    signedMod a p = (a : ZMod p).valMinAbs := by
  have hpos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  have : NeZero p := ⟨hpos.ne'⟩
  symm
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, ?_⟩
  · have hmod := signedMod_modEq a p
    exact ((ZMod.intCast_eq_intCast_iff _ _ p).2 hmod).symm
  · have hb := signedMod_bounds_odd a hp
    exact ⟨by linarith, by linarith⟩

/-- Explicit piecewise formula for `signedMod (modInv p R) R` matching Section 3.3
(`main.tex:705-706`): it equals `p⁻¹` if `2 * p⁻¹ < R` and `p⁻¹ - R` otherwise. -/
theorem signedMod_modInv_eq_ite {p R : ℕ} (hR : 0 < R) :
    signedMod (modInv p R : ℤ) R =
      if 2 * modInv p R < R then (modInv p R : ℤ) else (modInv p R : ℤ) - (R : ℤ) := by
  have hlt : modInv p R < R := modInv_lt hR
  have hmod : (modInv p R : ℤ) % (R : ℤ) = (modInv p R : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  dsimp only [signedMod]
  rw [hmod]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

/-! ### Signed floor and two's-complement arithmetic right shift (Section 2.2.4) -/

/-- The signed floor operation `⌊x⌋_s` defined in Section 2.2.4 (`main.tex:388-395`):
`⌊x⌋` when `x ≥ 0` and `⌈x⌉` when `x < 0` (truncation toward zero). -/
@[expose] def signedFloor {R : Type*} [Ring R] [LinearOrder R] [FloorRing R] (x : R) : ℤ :=
  if 0 ≤ x then ⌊x⌋ else ⌈x⌉

/-- For `0 ≤ x`, `signedFloor x = ⌊x⌋`. -/
@[simp] theorem signedFloor_of_nonneg {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    {x : R} (hx : 0 ≤ x) : signedFloor x = ⌊x⌋ :=
  ite_eq_left hx

/-- For `x < 0`, `signedFloor x = ⌈x⌉`. -/
@[simp] theorem signedFloor_of_neg {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    {x : R} (hx : x < 0) : signedFloor x = ⌈x⌉ :=
  ite_eq_right (not_le.mpr hx)

/-- `signedFloor 0 = 0`. -/
theorem signedFloor_zero {R : Type*} [Ring R] [LinearOrder R] [FloorRing R] :
    signedFloor (0 : R) = 0 := by
  simp [signedFloor]

/-- Equivalence with the paper's sign-times-floor-of-absolute-value formula
`⌊x⌋_s = sgn(x) * ⌊|x|⌋` (`main.tex:390-395`). -/
theorem signedFloor_eq_sign_mul_floor_abs {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (x : R) :
    signedFloor x = (if 0 < x then (1 : ℤ) else if x = 0 then 0 else -1) * ⌊|x|⌋ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hceil : ⌈x⌉ = -⌊-x⌋ := by
      have h : ⌊-x⌋ = -⌈x⌉ := Int.floor_neg
      linarith
    rw [signedFloor_of_neg hx, ite_eq_right (not_lt.mpr hx.le), ite_eq_right hx.ne, abs_of_neg hx,
      hceil]
    ring
  · simp
  · rw [signedFloor_of_nonneg hx.le, ite_eq_left hx, abs_of_pos hx, one_mul]

/-- On rational quotients `a / b` with `0 < b`, `signedFloor` coincides with Lean's truncating
integer division `Int.tdiv a b`. -/
theorem signedFloor_intCast_div_natCast_eq_tdiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    signedFloor ((a : ℚ) / (b : ℚ)) = a.tdiv (b : ℤ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  by_cases ha : 0 ≤ a
  · have hq : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := div_nonneg (by exact_mod_cast ha) hbQ.le
    rw [signedFloor_of_nonneg hq, Rat.floor_intCast_div_natCast]
    exact (Int.tdiv_eq_ediv_of_nonneg ha).symm
  · push Not at ha
    have hq : (a : ℚ) / (b : ℚ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast ha) hbQ
    rw [signedFloor_of_neg hq, Rat.ceil_intCast_div_natCast]
    have hneg : 0 ≤ -a := by omega
    have h1 : (-a).tdiv (b : ℤ) = (-a) / (b : ℤ) := Int.tdiv_eq_ediv_of_nonneg hneg
    rw [← h1, Int.neg_tdiv]
    ring

/-- The two's-complement arithmetic right shift of a negative `m`-bit signed integer `X` by `l`
bits (`main.tex:419-421`): `ζ₁ = (2^l - 1) * 2^(m - l) + ⌊(2^m + X) / 2^l⌋`. -/
@[expose] def twosComplementArithShift (m l : ℕ) (X : ℤ) : ℤ :=
  ((2 ^ l : ℤ) - 1) * (2 ^ (m - l) : ℤ) + ((2 ^ m : ℤ) + X) / (2 ^ l : ℤ)

/-- Two's-complement arithmetic right-shift identity (`main.tex:417-427`): for `l ≤ m`, the
`m`-bit two's-complement arithmetic right shift of `X` by `l` bits represents the usual floor
`⌊X / 2^l⌋` (i.e., `ζ₁ = 2^m + X / 2^l` with Euclidean/floor division). -/
theorem twosComplementArithShift_eq_floor {m l : ℕ} (hlm : l ≤ m) (X : ℤ) :
    twosComplementArithShift m l X = (2 ^ m : ℤ) + X / (2 ^ l : ℤ) := by
  unfold twosComplementArithShift
  have hpow : (2 ^ m : ℤ) = (2 ^ (m - l) : ℤ) * (2 ^ l : ℤ) := by
    rw [← pow_add, Nat.sub_add_cancel hlm]
  have hdiv : ((2 ^ m : ℤ) + X) / (2 ^ l : ℤ) = (2 ^ (m - l) : ℤ) + X / (2 ^ l : ℤ) := by
    rw [hpow, Int.mul_add_ediv_right _ _ (by positivity)]
  rw [hdiv]
  linarith [hpow]

/-! ### Proposition 3.1 (Qin's Identity) and CRT Consequences (Section 3) -/

/-- **Proposition 3.1** (`\label{qin:iden}`, eq. `\label{eq:qin}`, `main.tex:559-573`):
For coprime integers `p, R > 1` with positive modular inverses `p⁻¹ = modInv p R` and
`R⁻¹ = modInv R p`, we have `p⁻¹ * p + R⁻¹ * R = 1 + p * R`. -/
theorem qin_identity {p R : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R) :
    modInv p R * p + modInv R p * R = 1 + p * R := by
  have hpinv_pos : 0 < modInv p R := modInv_pos hR hcop
  have hpinv_lt : modInv p R < R := modInv_lt (by omega)
  have hmod1 : modInv p R * p ≡ 1 [MOD R] := modInv_mul_modEq hcop
  have hge1 : 1 ≤ modInv p R * p := Nat.mul_pos hpinv_pos (by omega)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, modInv p R * p = 1 + ℓ * R := by
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hge1).1 hmod1.symm
    exact ⟨t, by simpa [mul_comm] using ht⟩
  have hℓ_pos : 0 < ℓ := by
    by_contra h
    have h0 : ℓ = 0 := by omega
    rw [h0, zero_mul, add_zero] at hℓ
    have : p ≤ 1 := by nlinarith
    omega
  have hℓ_lt : ℓ < p := by
    have h1 : 1 + ℓ * R < R * p := by nlinarith
    nlinarith
  have hRinv : modInv R p = p - ℓ := by
    refine modInv_eq_of_mul_modEq (by omega) hcop.symm (by omega) ?_
    rw [Nat.modEq_iff_dvd]
    have hz : ((p - ℓ : ℕ) : ℤ) * (R : ℤ) - 1 = (p : ℤ) * (R - modInv p R : ℤ) := by
      have hℓz : (modInv p R : ℤ) * (p : ℤ) = 1 + (ℓ : ℤ) * (R : ℤ) := by exact_mod_cast hℓ
      have hsub : ((p - ℓ : ℕ) : ℤ) = (p : ℤ) - (ℓ : ℤ) := by
        exact_mod_cast Nat.cast_sub hℓ_lt.le
      rw [hsub]
      linarith
    refine ⟨((modInv p R : ℤ) - (R : ℤ)), ?_⟩
    push_cast
    linarith
  rw [hRinv, hℓ]
  have hsub : (p - ℓ) * R + ℓ * R = p * R := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hℓ_lt.le]
  omega

/-- Integer-cast version of **Proposition 3.1**:
`(p⁻¹ : ℤ) * p + (R⁻¹ : ℤ) * R = 1 + p * R`. -/
theorem qin_identity_int {p R : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R) :
    (modInv p R : ℤ) * (p : ℤ) + (modInv R p : ℤ) * (R : ℤ) = 1 + (p : ℤ) * (R : ℤ) := by
  exact_mod_cast qin_identity hp hR hcop

/-- Scaled Qin identity (`\label{eq:crt0}`, `main.tex:579`): multiplying Proposition 3.1 by `x₀`
yields `x₀ * p⁻¹ * p + x₀ * R⁻¹ * R = x₀ + x₀ * p * R`. -/
theorem crt_scaled_identity {p R : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R) (x₀ : ℤ) :
    x₀ * (modInv p R : ℤ) * (p : ℤ) + x₀ * (modInv R p : ℤ) * (R : ℤ) =
      x₀ + x₀ * (p : ℤ) * (R : ℤ) := by
  have hq := qin_identity_int hp hR hcop
  calc
    x₀ * (modInv p R : ℤ) * (p : ℤ) + x₀ * (modInv R p : ℤ) * (R : ℤ)
      = x₀ * ((modInv p R : ℤ) * (p : ℤ) + (modInv R p : ℤ) * (R : ℤ)) := by ring
    _ = x₀ * (1 + (p : ℤ) * (R : ℤ)) := by rw [hq]
    _ = x₀ + x₀ * (p : ℤ) * (R : ℤ) := by ring

/-- Two-modulus CRT reconstruction formula (`\label{eq:crt}`, `main.tex:584`): if `x₀ ≡ r₁ [ZMOD p]`
and `x₀ ≡ r₂ [ZMOD R]` for coprime `p, R > 1`, then
`r₂ * p⁻¹ * p + r₁ * R⁻¹ * R ≡ x₀ [ZMOD (p * R)]`. -/
theorem crt_two_moduli_modEq {p R : ℕ} (hp : 1 < p) (hR : 1 < R) (hcop : p.Coprime R)
    {x₀ r₁ r₂ : ℤ} (h₁ : x₀ ≡ r₁ [ZMOD (p : ℤ)]) (h₂ : x₀ ≡ r₂ [ZMOD (R : ℤ)]) :
    r₂ * (modInv p R : ℤ) * (p : ℤ) + r₁ * (modInv R p : ℤ) * (R : ℤ) ≡
      x₀ [ZMOD ((p : ℤ) * (R : ℤ))] := by
  obtain ⟨k₁, hk₁⟩ := Int.modEq_iff_dvd.mp h₁
  obtain ⟨k₂, hk₂⟩ := Int.modEq_iff_dvd.mp h₂
  have hscaled := crt_scaled_identity hp hR hcop x₀
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k₂ * (modInv p R : ℤ) + k₁ * (modInv R p : ℤ) + x₀), ?_⟩
  have hr1 : r₁ = x₀ + (p : ℤ) * k₁ := by linarith
  have hr2 : r₂ = x₀ + (R : ℤ) * k₂ := by linarith
  rw [hr1, hr2]
  linarith

/-- Bridge between the two-modulus CRT formula and Mathlib's ring isomorphism
`ZMod.chineseRemainder`. -/
theorem crt_two_moduli_zmod {p R : ℕ} (hcop : p.Coprime R) (r₁ r₂ : ℤ) :
    ZMod.chineseRemainder hcop
        ((r₂ * (modInv p R : ℤ) * (p : ℤ) + r₁ * (modInv R p : ℤ) * (R : ℤ) : ℤ) :
          ZMod (p * R)) =
      ((r₁ : ZMod p), (r₂ : ZMod R)) := by
  rw [map_intCast]
  ext
  · change ((r₂ * (modInv p R : ℤ) * (p : ℤ) + r₁ * (modInv R p : ℤ) * (R : ℤ) : ℤ) : ZMod p) =
      (r₁ : ZMod p)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_add]
    have hRinv : ((modInv R p : ZMod p) * (R : ZMod p)) = 1 := ZMod.val_inv_mul hcop.symm
    rw [mul_assoc, hRinv, mul_one]
  · change ((r₂ * (modInv p R : ℤ) * (p : ℤ) + r₁ * (modInv R p : ℤ) * (R : ℤ) : ℤ) : ZMod R) =
      (r₂ : ZMod R)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
    have hpinv : ((modInv p R : ZMod R) * (p : ZMod R)) = 1 := ZMod.val_inv_mul hcop
    rw [mul_assoc, hpinv, mul_one]

end Papers.arxiv_2402_00675

end
