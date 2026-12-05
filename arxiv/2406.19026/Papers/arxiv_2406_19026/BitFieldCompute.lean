module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2406_19026.Defs

import all Papers.arxiv_2406_19026.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Papers.arxiv_2406_19026.DirectSumDecomp
import Papers.arxiv_2406_19026.RankCodesGeometry
import Papers.arxiv_2406_19026.WeightDistribution

/-!
# Bitmask Polynomials, Fast `GF(2^m)` Arithmetic, and Echelon Rank over `ZMod 2`

Computable bitmask representations for polynomials over `ZMod 2`, irreducible trinomials
`X^m + X + 1`, field arithmetic in `AdjoinRoot (X^m + X + 1)`, exact `ZMod 2` rank computation
via triangular XOR echelon reduction (`xorRank`), and algebra-equivalence transport to
`GaloisField 2 m`, supporting Examples 1 and 2 (`mainnew2.tex` L1301–1334) of Paolo Santonastaso,
*"Completely decomposable rank-metric codes"* (`arXiv:2406.19026`).
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule

/-! ### 1. Bitmask Polynomials and Irreducibility over `ZMod 2` -/

section BitmaskPolynomials

private lemma testBit_zero_eq (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma testBit_succ_eq (n i : ℕ) : n.testBit (i + 1) = (n / 2).testBit i := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul]

private lemma add_two_pow_eq_xor {m r : ℕ} (hr : r < 2 ^ m) : 2 ^ m + r = 2 ^ m ^^^ r := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ m ih =>
    have hr2 : r / 2 < 2 ^ m := by rw [pow_succ'] at hr; omega
    have hpow : 2 ^ (m + 1) = Nat.bit false (2 ^ m) := by simp [Nat.bit, pow_succ']
    have hr_bit : r = Nat.bit r.bodd r.div2 := (Nat.bit_bodd_div2 r).symm
    have hdiv : r.div2 = r / 2 := Nat.div2_val r
    rw [hpow, hr_bit, hdiv, Nat.xor_bit, Bool.false_bne, Nat.bit_val, Nat.bit_val,
      Nat.bit_val, Bool.toNat_false, ← ih hr2]
    omega

/-- Binary-encoded polynomial over `ZMod 2` whose `i`-th coefficient is bit `i` of `n`. -/
noncomputable def maskPoly (n : ℕ) : Polynomial (ZMod 2) :=
  if n = 0 then 0 else (if n % 2 = 1 then 1 else 0) + X * maskPoly (n / 2)

@[simp]
theorem maskPoly_zero : maskPoly 0 = 0 := by
  rw [maskPoly]
  rfl

private lemma maskPoly_ne_zero {n : ℕ} (hn : n ≠ 0) :
    maskPoly n = (if n % 2 = 1 then 1 else 0) + X * maskPoly (n / 2) := by
  rw [maskPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

theorem coeff_maskPoly (n i : ℕ) : (maskPoly n).coeff i = if n.testBit i then 1 else 0 := by
  induction i generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [maskPoly_ne_zero hn, coeff_add, coeff_X_mul_zero, add_zero, testBit_zero_eq]
      by_cases hmod : n % 2 = 1 <;> simp [hmod]
  | succ i ih =>
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [maskPoly_ne_zero hn, coeff_add, coeff_X_mul, ih (n / 2), testBit_succ_eq]
      have hc0 : (if n % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0).coeff (i + 1) = 0 := by
        split_ifs <;> simp [coeff_one]
      rw [hc0, zero_add]

theorem maskPoly_injective : Function.Injective maskPoly := by
  intro a b h
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i) h
  rw [coeff_maskPoly, coeff_maskPoly] at hc
  by_cases ha : a.testBit i <;> by_cases hb : b.testBit i <;> simp_all

theorem maskPoly_xor (a b : ℕ) : maskPoly (a ^^^ b) = maskPoly a + maskPoly b := by
  ext i
  rw [coeff_add, coeff_maskPoly, coeff_maskPoly, coeff_maskPoly, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem maskPoly_two_mul (a : ℕ) : maskPoly (2 * a) = X * maskPoly a := by
  ext i
  cases i with
  | zero => simp [coeff_maskPoly]
  | succ i =>
    rw [coeff_maskPoly, coeff_X_mul, coeff_maskPoly, testBit_succ_eq,
      Nat.mul_div_right _ (by decide : 0 < 2)]

theorem maskPoly_two_pow (m : ℕ) : maskPoly (2 ^ m) = X ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, maskPoly_ne_zero (by decide)]
    simp
  | succ m ih =>
    rw [pow_succ', pow_succ', maskPoly_two_mul, ih]

/-- Structural-recursion helper for carryless polynomial multiplication over `ZMod 2`. -/
@[expose] def bmulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    if b = 0 then 0 else (if b % 2 = 1 then a else 0) ^^^ bmulAux k (2 * a) (b / 2)

/-- Carryless polynomial multiplication over `ZMod 2` on binary masks. -/
@[expose] def bmul (a b : ℕ) : ℕ := bmulAux b a b

private lemma bmulAux_congr {k₁ k₂ a b : ℕ} (h1 : b ≤ k₁) (h2 : b ≤ k₂) :
    bmulAux k₁ a b = bmulAux k₂ a b := by
  induction k₁ generalizing k₂ a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    cases k₂ <;> rfl
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      have hb0 : b = 0 := by omega
      subst hb0
      rfl
    | succ k₂ =>
      by_cases hb0 : b = 0
      · subst hb0
        rfl
      · simp only [bmulAux, ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
        congr 1
        exact ih (by omega) (by omega)

private lemma bmul_eq (a b : ℕ) :
    bmul a b = if b = 0 then 0 else (if b % 2 = 1 then a else 0) ^^^ bmul (2 * a) (b / 2) := by
  by_cases hb0 : b = 0
  · subst hb0
    rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [bmul, bmulAux, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
    congr 1
    exact bmulAux_congr (by omega) le_rfl

theorem maskPoly_bmul (a b : ℕ) : maskPoly (bmul a b) = maskPoly a * maskPoly b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      simp [bmul_eq]
    · rw [bmul_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hb, maskPoly_xor,
        ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)) (2 * a),
        maskPoly_two_mul]
      conv_rhs => rw [maskPoly_ne_zero hb]
      split_ifs
      · ring
      · rw [maskPoly_zero]
        ring

private noncomputable def polyMaskShift (p : Polynomial (ZMod 2)) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => (if p.coeff k = 1 then 1 else 0) + 2 * polyMaskShift p (k + 1) d

private lemma testBit_polyMaskShift (p : Polynomial (ZMod 2)) (k d i : ℕ) :
    (polyMaskShift p k d).testBit i = decide (i < d ∧ p.coeff (k + i) = 1) := by
  induction d generalizing k i with
  | zero => simp [polyMaskShift]
  | succ d ih =>
    rw [polyMaskShift]
    cases i with
    | zero =>
      rw [testBit_zero_eq]
      split_ifs with h <;> simp [h]
    | succ i =>
      rw [testBit_succ_eq, Nat.add_div_eq_of_add_mod_lt (by split_ifs <;> omega),
        Nat.div_eq_of_lt (by split_ifs <;> omega), Nat.zero_add,
        Nat.mul_div_right _ (by decide : 0 < 2), ih (k + 1) i]
      simp [add_assoc, add_comm 1 i]

private lemma polyMaskShift_lt (p : Polynomial (ZMod 2)) (k d : ℕ) :
    polyMaskShift p k d < 2 ^ d := by
  induction d generalizing k with
  | zero => simp [polyMaskShift]
  | succ d ih =>
    rw [polyMaskShift, pow_succ']
    have := ih (k + 1)
    split_ifs <;> omega

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma maskPoly_polyMaskShift {p : Polynomial (ZMod 2)} {d : ℕ} (hp : p.natDegree < d) :
    maskPoly (polyMaskShift p 0 d) = p := by
  ext i
  rw [coeff_maskPoly, testBit_polyMaskShift, Nat.zero_add]
  by_cases hi : i < d
  · rcases zmod2_eq_zero_or_one (p.coeff i) with h0 | h1
    · simp [hi, h0]
    · simp [hi, h1]
  · have hdeg : p.natDegree < i := by omega
    simp [hi, coeff_eq_zero_of_natDegree_lt hdeg]

private lemma two_le_polyMaskShift {p : Polynomial (ZMod 2)} {d : ℕ} (hp : p.natDegree < d)
    (hp1 : 1 ≤ p.natDegree) : 2 ≤ polyMaskShift p 0 d := by
  by_contra hlt
  have hlt2 : polyMaskShift p 0 d < 2 := by omega
  have hpow : 2 ≤ 2 ^ p.natDegree := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ p.natDegree := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hp1
  have htb : (polyMaskShift p 0 d).testBit p.natDegree = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt2 hpow)
  rw [testBit_polyMaskShift, Nat.zero_add] at htb
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp1
  have hlead : p.coeff p.natDegree = 1 := by
    rcases zmod2_eq_zero_or_one (p.coeff p.natDegree) with h0 | h1
    · exact False.elim (leadingCoeff_ne_zero.mpr hp0 h0)
    · exact h1
  simp [hp, hlead] at htb

theorem irreducible_of_maskPoly {f : Polynomial (ZMod 2)} {m fMask : ℕ} (_hm : 2 ≤ m)
    (hf : f = maskPoly fMask) (hdeg : f.natDegree = m)
    (hcheck : ∀ a < 2 ^ (m / 2 + 1), ∀ b < 2 ^ m, a < 2 ∨ b < 2 ∨ bmul a b ≠ fMask) :
    Irreducible f := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg; omega
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  by_contra hnot
  push Not at hnot
  have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by simp [hgh, h0])
  have hh0 : h ≠ 0 := fun h0 ↦ hf0 (by simp [hgh, h0])
  have hg1 : 1 ≤ g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hgc : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hnz : g.coeff 0 ≠ 0 := fun hz ↦ hg0 (by rw [hgc, hz, map_zero])
    rcases zmod2_eq_zero_or_one (g.coeff 0) with h0' | h1'
    · exact hnz h0'
    · exact hnot.1 (by rw [hgc, h1', map_one]; exact isUnit_one)
  have hh1 : 1 ≤ h.natDegree := by
    by_contra h0
    have hdeg0 : h.natDegree = 0 := by omega
    have hhc : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hnz : h.coeff 0 ≠ 0 := fun hz ↦ hh0 (by rw [hhc, hz, map_zero])
    rcases zmod2_eq_zero_or_one (h.coeff 0) with h0' | h1'
    · exact hnz h0'
    · exact hnot.2 (by rw [hhc, h1', map_one]; exact isUnit_one)
  have hsum_deg : g.natDegree + h.natDegree = m := by
    rw [← hdeg, hgh, natDegree_mul hg0 hh0]
  have hpair : ∀ (p q : Polynomial (ZMod 2)),
      p * q = f → 1 ≤ p.natDegree → 1 ≤ q.natDegree →
        p.natDegree ≤ m / 2 → q.natDegree < m → False := by
    intro p q hpq hp1 hq1 hpm hqm
    let a := polyMaskShift p 0 (m / 2 + 1)
    let b := polyMaskShift q 0 m
    have ha_lt : a < 2 ^ (m / 2 + 1) := polyMaskShift_lt p 0 (m / 2 + 1)
    have hb_lt : b < 2 ^ m := polyMaskShift_lt q 0 m
    have ha2 : 2 ≤ a := two_le_polyMaskShift (by omega) hp1
    have hb2 : 2 ≤ b := two_le_polyMaskShift hqm hq1
    have hbm : bmul a b = fMask := maskPoly_injective (by
      rw [maskPoly_bmul, maskPoly_polyMaskShift (by omega), maskPoly_polyMaskShift hqm, hpq, hf])
    rcases hcheck a ha_lt b hb_lt with h1 | h2 | h3
    · omega
    · omega
    · exact h3 hbm
  by_cases hgm : g.natDegree ≤ m / 2
  · exact hpair g h hgh.symm hg1 hh1 hgm (by omega)
  · exact hpair h g (by rw [mul_comm, ← hgh]) hh1 hg1 (by omega) (by omega)

end BitmaskPolynomials

/-! ### 2. Fast Arithmetic in `AdjoinRoot (X^m + X + 1)` -/

section AdjoinRootMask

/-- Multiplication by `X` modulo `X^m + X + 1` on `m`-bit masks. -/
@[expose] def mulXMask (m a : ℕ) : ℕ :=
  if a < 2 ^ (m - 1) then 2 * a else (2 * a) ^^^ (2 ^ m + 3)

theorem mulXMask_lt {m a : ℕ} (hm : 2 ≤ m) (ha : a < 2 ^ m) : mulXMask m a < 2 ^ m := by
  dsimp only [mulXMask]
  split_ifs with h
  · calc 2 * a < 2 * 2 ^ (m - 1) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  · have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    let r := 2 * a - 2 ^ m
    have hr_lt : r < 2 ^ m := by omega
    have h2a_eq : 2 * a = 2 ^ m + r := by omega
    have h3_lt : 3 < 2 ^ m := by
      calc 3 < 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    rw [h2a_eq, add_two_pow_eq_xor hr_lt, add_two_pow_eq_xor h3_lt, Nat.xor_comm (2 ^ m) r,
      Nat.xor_assoc, ← Nat.xor_assoc (2 ^ m) (2 ^ m) 3, Nat.xor_self, Nat.zero_xor]
    exact Nat.xor_lt_two_pow hr_lt h3_lt

/-- Structural-recursion helper for `GF(2^m)` mask multiplication modulo `X^m + X + 1`. -/
@[expose] def fmulAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    if b = 0 then 0 else (if b % 2 = 1 then a else 0) ^^^ fmulAux m k (mulXMask m a) (b / 2)

/-- Multiplication in `GF(2^m) = AdjoinRoot (X^m + X + 1)` on `m`-bit masks. -/
@[expose] def fmul (m a b : ℕ) : ℕ := fmulAux m b a b

private lemma fmulAux_congr {m k₁ k₂ a b : ℕ} (h1 : b ≤ k₁) (h2 : b ≤ k₂) :
    fmulAux m k₁ a b = fmulAux m k₂ a b := by
  induction k₁ generalizing k₂ a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    cases k₂ <;> rfl
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      have hb0 : b = 0 := by omega
      subst hb0
      rfl
    | succ k₂ =>
      by_cases hb0 : b = 0
      · subst hb0
        rfl
      · simp only [fmulAux, ite_eq_right_iff.mpr fun h ↦ absurd h hb0]
        congr 1
        exact ih (by omega) (by omega)

private lemma fmul_eq (m a b : ℕ) :
    fmul m a b = if b = 0 then 0 else
      (if b % 2 = 1 then a else 0) ^^^ fmul m (mulXMask m a) (b / 2) := by
  by_cases hb0 : b = 0
  · subst hb0
    rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [fmul, fmulAux, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
    congr 1
    exact fmulAux_congr (by omega) le_rfl

theorem fmul_lt {m a : ℕ} (hm : 2 ≤ m) (ha : a < 2 ^ m) (b : ℕ) : fmul m a b < 2 ^ m := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      simp [fmul_eq]
    · rw [fmul_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      refine Nat.xor_lt_two_pow (by split_ifs <;> [exact ha; exact Nat.two_pow_pos m]) ?_
      exact ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)) (mulXMask_lt hm ha)

/-- Maps a natural-number bitmask to `AdjoinRoot f`. -/
noncomputable def elemOfMask (f : Polynomial (ZMod 2)) (n : ℕ) : AdjoinRoot f :=
  AdjoinRoot.mk f (maskPoly n)

@[simp]
theorem elemOfMask_zero (f : Polynomial (ZMod 2)) : elemOfMask f 0 = 0 := by
  simp [elemOfMask]

@[simp]
theorem elemOfMask_one (f : Polynomial (ZMod 2)) : elemOfMask f 1 = 1 := by
  have h1 : maskPoly 1 = 1 := by
    rw [maskPoly_ne_zero (by decide)]
    simp
  simp [elemOfMask, h1]

theorem elemOfMask_xor (f : Polynomial (ZMod 2)) (a b : ℕ) :
    elemOfMask f (a ^^^ b) = elemOfMask f a + elemOfMask f b := by
  simp [elemOfMask, maskPoly_xor, map_add]

theorem elemOfMask_mulX {f : Polynomial (ZMod 2)} {m a : ℕ} (hm : 2 ≤ m)
    (hf : f = X ^ m + X + 1) (_ha : a < 2 ^ m) :
    elemOfMask f (mulXMask m a) = AdjoinRoot.root f * elemOfMask f a := by
  dsimp only [mulXMask]
  split_ifs with h
  · rw [elemOfMask, elemOfMask, maskPoly_two_mul, map_mul, AdjoinRoot.root]
  · have h3_lt : 3 < 2 ^ m := by
      calc 3 < 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    have h3_poly : maskPoly 3 = X + 1 := by
      rw [maskPoly_ne_zero (by decide), maskPoly_ne_zero (by decide : (3 / 2 : ℕ) ≠ 0)]
      simp [add_comm]
    have hm_poly : maskPoly (2 ^ m + 3) = f := by
      rw [add_two_pow_eq_xor h3_lt, maskPoly_xor, maskPoly_two_pow, h3_poly, hf, add_assoc]
    rw [elemOfMask, maskPoly_xor, hm_poly, maskPoly_two_mul, map_add, AdjoinRoot.mk_self,
      add_zero, map_mul]
    rfl

theorem elemOfMask_fmul {f : Polynomial (ZMod 2)} {m a : ℕ} (hm : 2 ≤ m)
    (hf : f = X ^ m + X + 1) (ha : a < 2 ^ m) (b : ℕ) :
    elemOfMask f (fmul m a b) = elemOfMask f a * elemOfMask f b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      simp [fmul_eq]
    · rw [fmul_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hb, elemOfMask_xor,
        ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)) (mulXMask_lt hm ha),
        elemOfMask_mulX hm hf ha]
      have hmb : elemOfMask f b = (if b % 2 = 1 then 1 else 0) +
          AdjoinRoot.root f * elemOfMask f (b / 2) := by
        dsimp only [elemOfMask]
        rw [maskPoly_ne_zero hb, map_add, map_mul, AdjoinRoot.mk_X]
        split_ifs <;> simp
      rw [hmb]
      split_ifs
      · ring
      · rw [elemOfMask_zero]
        ring

theorem maskPoly_degree_lt {m a : ℕ} (ha : a < 2 ^ m) :
    (maskPoly a).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_maskPoly, Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))]
  rfl

theorem elemOfMask_injective {f : Polynomial (ZMod 2)} {m : ℕ} (hf : f.Monic)
    (hdeg : f.natDegree = m) :
    ∀ {a b : ℕ}, a < 2 ^ m → b < 2 ^ m → elemOfMask f a = elemOfMask f b → a = b := by
  intro a b ha hb heq
  rw [elemOfMask, elemOfMask, AdjoinRoot.mk_eq_mk] at heq
  by_cases h0 : maskPoly a - maskPoly b = 0
  · exact maskPoly_injective (sub_eq_zero.mp h0)
  · have hdvd := Polynomial.degree_le_of_dvd heq h0
    have hlt : (maskPoly a - maskPoly b).degree < (m : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (maskPoly_degree_lt ha)
        (maskPoly_degree_lt hb))
    have hfd : f.degree = (m : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hf.ne_zero, hdeg]
    exact False.elim (lt_irrefl _ (lt_of_le_of_lt (hfd ▸ hdvd) hlt))

theorem elemOfMask_bijective {f : Polynomial (ZMod 2)} {m : ℕ} (hf : f.Monic)
    (hdeg : f.natDegree = m) :
    Function.Bijective (fun a : Fin (2 ^ m) ↦ elemOfMask f a.1) := by
  let pb := AdjoinRoot.powerBasis' hf
  let _ : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hinj : Function.Injective (fun a : Fin (2 ^ m) ↦ elemOfMask f a.1) :=
    fun a b h ↦ Fin.ext (elemOfMask_injective hf hdeg a.2 b.2 h)
  have hcard : Fintype.card (Fin (2 ^ m)) = Fintype.card (AdjoinRoot f) := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, show pb.dim = f.natDegree from rfl, hdeg]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

end AdjoinRootMask

/-! ### 3. Triangular XOR Echelon Rank over `ZMod 2` -/

section XorEchelonRank

/-- Index of the least significant set bit of `x` below `k`. -/
@[expose] def firstBitAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x % 2 = 1 then 0 else 1 + firstBitAux k (x / 2)

private lemma firstBitAux_spec {k x : ℕ} (hx0 : x ≠ 0) (hx : x < 2 ^ k) :
    firstBitAux k x < k ∧ x.testBit (firstBitAux k x) = true := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [firstBitAux]
    split_ifs with hmod
    · refine ⟨Nat.zero_lt_succ k, ?_⟩
      rw [testBit_zero_eq]
      simp [hmod]
    · have hdiv0 : x / 2 ≠ 0 := by omega
      have hdiv_lt : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
      obtain ⟨h1, h2⟩ := ih hdiv0 hdiv_lt
      refine ⟨by omega, ?_⟩
      rw [add_comm 1, testBit_succ_eq]
      exact h2

/-- Maps a binary mask to a vector in `Fin m → ZMod 2`. -/
def eVecOfMask (m n : ℕ) : Fin m → ZMod 2 :=
  fun i ↦ if n.testBit i.1 then 1 else 0

@[simp]
theorem eVecOfMask_zero (m : ℕ) : eVecOfMask m 0 = 0 := by
  ext i
  simp [eVecOfMask]

theorem eVecOfMask_xor (m a b : ℕ) : eVecOfMask m (a ^^^ b) = eVecOfMask m a + eVecOfMask m b := by
  ext i
  simp only [eVecOfMask, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> decide

private noncomputable def eVecEquiv {f : Polynomial (ZMod 2)} (hf : f.Monic) {m : ℕ}
    (hdeg : f.natDegree = m) : AdjoinRoot f ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  (AdjoinRoot.powerBasis' hf).basis.equivFun.trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdeg)).symm

private lemma eVecEquiv_elemOfMask {f : Polynomial (ZMod 2)} (hf : f.Monic) {m a : ℕ}
    (hdeg : f.natDegree = m) (ha : a < 2 ^ m) :
    eVecEquiv hf hdeg (elemOfMask f a) = eVecOfMask m a := by
  ext i
  have hmod : AdjoinRoot.modByMonicHom hf (AdjoinRoot.mk f (maskPoly a)) = maskPoly a := by
    rw [AdjoinRoot.modByMonicHom_mk, Polynomial.modByMonic_eq_self_iff hf,
      Polynomial.degree_eq_natDegree hf.ne_zero, hdeg]
    exact maskPoly_degree_lt ha
  change ((AdjoinRoot.powerBasisAux' hf).equivFun (elemOfMask f a))
      (finCongr hdeg.symm i) = eVecOfMask m a i
  rw [Module.Basis.equivFun_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun, elemOfMask, hmod,
    finCongr_apply, Fin.val_cast, coeff_maskPoly, eVecOfMask]

/-- Reduces a bitmask `x` against an echelon basis list of `(pivotBit, mask)` pairs. -/
@[expose] def reduceVec : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (p, b) :: bs, x => reduceVec bs (if x.testBit p then x ^^^ b else x)

/-- Inserts a bitmask `x` into an echelon basis list after reduction. -/
@[expose] def xorBasisStep (m : ℕ) (bs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  let x' := reduceVec bs x
  if x' = 0 then bs else bs ++ [(firstBitAux m x', x')]

/-- Rank over `ZMod 2` of a list of bitmasks, computed via triangular XOR echelon reduction. -/
@[expose] def xorRank (m : ℕ) (xs : List ℕ) : ℕ :=
  (xs.foldl (xorBasisStep m) []).length

private def Echelon (m : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, b) :: bs =>
    p < m ∧ b < 2 ^ m ∧ b.testBit p = true ∧
      (∀ pb ∈ bs, pb.2.testBit p = false) ∧ Echelon m bs

private noncomputable def spanOfList (m : ℕ) (xs : List ℕ) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin xs.length ↦ eVecOfMask m xs[i.1])

private lemma spanOfList_nil (m : ℕ) : spanOfList m [] = ⊥ := by
  rw [spanOfList, Submodule.span_eq_bot]
  rintro _ ⟨i, _⟩
  exact Fin.elim0 i

private lemma spanOfList_cons (m x : ℕ) (xs : List ℕ) :
    spanOfList m (x :: xs) = Submodule.span (ZMod 2) {eVecOfMask m x} ⊔ spanOfList m xs := by
  apply le_antisymm
  · rw [spanOfList, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    | succ j => exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ rfl
      exact Submodule.subset_span ⟨0, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.succ, rfl⟩

private lemma spanOfList_append (m : ℕ) (xs ys : List ℕ) :
    spanOfList m (xs ++ ys) = spanOfList m xs ⊔ spanOfList m ys := by
  induction xs with
  | nil => simp [spanOfList_nil]
  | cons x xs ih => rw [List.cons_append, spanOfList_cons, spanOfList_cons, ih, sup_assoc]

private lemma eVecOfMask_mem_spanOfList_of_mem {m x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    eVecOfMask m x ∈ spanOfList m xs := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
  rw [← hi]
  exact Submodule.subset_span ⟨⟨i.1, i.2⟩, rfl⟩

private lemma spanOfList_mono_of_subset {m : ℕ} {xs ys : List ℕ} (hsub : ∀ x ∈ xs, x ∈ ys) :
    spanOfList m xs ≤ spanOfList m ys := by
  rw [spanOfList, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact eVecOfMask_mem_spanOfList_of_mem (hsub _ (List.get_mem _ _))

private lemma reduceVec_preserves_bit_false {bs : List (ℕ × ℕ)} {q y : ℕ}
    (hfalse : ∀ pb ∈ bs, pb.2.testBit q = false) (hy : y.testBit q = false) :
    (reduceVec bs y).testBit q = false := by
  induction bs generalizing y with
  | nil => exact hy
  | cons pb bs ih =>
    rcases pb with ⟨p, b⟩
    dsimp only [reduceVec]
    apply ih (fun z hz ↦ hfalse z (List.mem_cons_of_mem _ hz))
    split_ifs
    · rw [Nat.testBit_xor, hy, hfalse (p, b) (List.mem_cons_self ..)]
      rfl
    · exact hy

private lemma reduceVec_spec {m : ℕ} {bs : List (ℕ × ℕ)} {x : ℕ}
    (hbs : Echelon m bs) (hx : x < 2 ^ m) :
    reduceVec bs x < 2 ^ m ∧ (∀ pb ∈ bs, (reduceVec bs x).testBit pb.1 = false) ∧
      eVecOfMask m (reduceVec bs x) - eVecOfMask m x ∈ spanOfList m (bs.map Prod.snd) := by
  induction bs generalizing x with
  | nil =>
    refine ⟨hx, fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
    dsimp only [reduceVec]
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons pb bs ih =>
    rcases pb with ⟨p, b⟩
    rcases hbs with ⟨_, hb_lt, hb_tb, hfalse, hbs'⟩
    let y := if x.testBit p then x ^^^ b else x
    have hy_lt : y < 2 ^ m := by
      dsimp only [y]
      split_ifs
      · exact Nat.xor_lt_two_pow hx hb_lt
      · exact hx
    have hy_p : y.testBit p = false := by
      dsimp only [y]
      split_ifs with hxp
      · rw [Nat.testBit_xor, hxp, hb_tb]
        rfl
      · exact Bool.eq_false_iff.mpr hxp
    obtain ⟨h1, h2, h3⟩ := ih hbs' hy_lt
    refine ⟨h1, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · change (reduceVec bs y).testBit p = false
        exact reduceVec_preserves_bit_false hfalse hy_p
      · exact h2 z hz'
    · have hsub_y : eVecOfMask m y - eVecOfMask m x ∈ spanOfList m (b :: bs.map Prod.snd) := by
        dsimp only [y]
        split_ifs
        · rw [eVecOfMask_xor, add_sub_cancel_left]
          exact eVecOfMask_mem_spanOfList_of_mem (List.mem_cons_self ..)
        · rw [sub_self]
          exact Submodule.zero_mem _
      have hsub_r : eVecOfMask m (reduceVec bs y) - eVecOfMask m y ∈
          spanOfList m (b :: bs.map Prod.snd) := by
        rw [spanOfList_cons]
        exact Submodule.mem_sup_right h3
      have heq : eVecOfMask m (reduceVec bs y) - eVecOfMask m x =
          (eVecOfMask m (reduceVec bs y) - eVecOfMask m y) + (eVecOfMask m y - eVecOfMask m x) := by
        abel
      simpa only [reduceVec, List.map_cons, Prod.snd] using
        (heq ▸ Submodule.add_mem _ hsub_r hsub_y)

private lemma echelon_append_singleton {m p b : ℕ} {bs : List (ℕ × ℕ)} (hbs : Echelon m bs)
    (hp : p < m) (hb_lt : b < 2 ^ m) (hb_tb : b.testBit p = true)
    (hprev : ∀ pb ∈ bs, b.testBit pb.1 = false) : Echelon m (bs ++ [(p, b)]) := by
  induction bs with
  | nil => exact ⟨hp, hb_lt, hb_tb, fun _ h ↦ False.elim (List.not_mem_nil h), trivial⟩
  | cons pb bs ih =>
    rcases pb with ⟨p₀, b₀⟩
    rcases hbs with ⟨hp₀, hb₀_lt, hb₀_tb, hfalse₀, hbs'⟩
    refine ⟨hp₀, hb₀_lt, hb₀_tb, fun z hz ↦ ?_,
      ih hbs' fun z hz ↦ hprev z (List.mem_cons_of_mem _ hz)⟩
    rcases List.mem_append.mp hz with hz' | hz'
    · exact hfalse₀ z hz'
    · rcases List.mem_singleton.mp hz' with rfl
      exact hprev (p₀, b₀) (List.mem_cons_self ..)

private lemma xorBasisStep_spec {m : ℕ} {bs : List (ℕ × ℕ)} {x : ℕ}
    (hbs : Echelon m bs) (hx : x < 2 ^ m) :
    Echelon m (xorBasisStep m bs x) ∧
      spanOfList m ((xorBasisStep m bs x).map Prod.snd) =
        spanOfList m (bs.map Prod.snd) ⊔ Submodule.span (ZMod 2) {eVecOfMask m x} := by
  obtain ⟨h_lt, h_false, h_mem⟩ := reduceVec_spec hbs hx
  dsimp only [xorBasisStep]
  split_ifs with hx0
  · refine ⟨hbs, (sup_of_le_left (Submodule.span_le.mpr ?_)).symm⟩
    rintro _ rfl
    rw [hx0, eVecOfMask_zero, zero_sub] at h_mem
    exact neg_mem_iff.mp h_mem
  · obtain ⟨hp_lt, hp_tb⟩ := firstBitAux_spec hx0 h_lt
    refine ⟨echelon_append_singleton hbs hp_lt h_lt hp_tb h_false, ?_⟩
    rw [List.map_append, List.map_singleton, spanOfList_append]
    have hsp1 : spanOfList m [reduceVec bs x] =
        Submodule.span (ZMod 2) {eVecOfMask m (reduceVec bs x)} := by
      rw [spanOfList_cons, spanOfList_nil, sup_bot_eq]
    rw [hsp1]
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ rfl
      have hadd : eVecOfMask m (reduceVec bs x) =
          (eVecOfMask m (reduceVec bs x) - eVecOfMask m x) + eVecOfMask m x := by abel
      rw [hadd]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h_mem)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ rfl
      have hadd : eVecOfMask m x =
          eVecOfMask m (reduceVec bs x) - (eVecOfMask m (reduceVec bs x) - eVecOfMask m x) := by
        abel
      rw [hadd]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left h_mem)

private lemma foldl_xorBasisStep_spec {m : ℕ} (xs : List ℕ) (bs : List (ℕ × ℕ))
    (hbs : Echelon m bs) (hxs : ∀ x ∈ xs, x < 2 ^ m) :
    Echelon m (xs.foldl (xorBasisStep m) bs) ∧
      spanOfList m ((xs.foldl (xorBasisStep m) bs).map Prod.snd) =
        spanOfList m (bs.map Prod.snd) ⊔ spanOfList m xs := by
  induction xs generalizing bs with
  | nil =>
    simp [hbs, spanOfList_nil]
  | cons x xs ih =>
    rw [List.foldl_cons, spanOfList_cons]
    have hx : x < 2 ^ m := hxs x (List.mem_cons_self ..)
    obtain ⟨hbs₁, hsp₁⟩ := xorBasisStep_spec hbs hx
    obtain ⟨hbs₂, hsp₂⟩ := ih (xorBasisStep m bs x) hbs₁ fun y hy ↦
      hxs y (List.mem_cons_of_mem _ hy)
    refine ⟨hbs₂, ?_⟩
    rw [hsp₂, hsp₁, sup_assoc]

private lemma linearIndependent_of_echelon {m : ℕ} {bs : List (ℕ × ℕ)} (hbs : Echelon m bs) :
    LinearIndependent (ZMod 2) (fun i : Fin bs.length ↦ eVecOfMask m bs[i.1].2) := by
  induction bs with
  | nil =>
    dsimp only [List.length_nil]
    exact linearIndependent_empty_type
  | cons pb bs ih =>
    rcases pb with ⟨p, b⟩
    rcases hbs with ⟨hp, _, hb_tb, hfalse, hbs'⟩
    have hli := ih hbs'
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    have hsum : g 0 • eVecOfMask m b +
        ∑ i : Fin bs.length, g i.succ • eVecOfMask m bs[i.1].2 = 0 := by
      simpa [Fin.sum_univ_succ] using hg
    have hg0 : g 0 = 0 := by
      have hp_eq := congrFun hsum ⟨p, hp⟩
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Finset.sum_apply, smul_eq_mul,
        eVecOfMask, hb_tb, ↓reduceIte, mul_one] at hp_eq
      have hzero : ∑ i : Fin bs.length,
          g i.succ * (if bs[i.1].2.testBit p = true then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [hfalse bs[i.1] (List.get_mem _ _)]
          simp
      rw [hzero, add_zero] at hp_eq
      exact hp_eq
    have htail : ∀ i : Fin bs.length, g i.succ = 0 := by
      refine hli (fun i ↦ g i.succ) ?_
      simpa [hg0] using hsum
    intro i
    cases i using Fin.cases with
    | zero => exact hg0
    | succ j => exact htail j

private lemma finrank_spanOfList_eq_xorRank {m : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, x < 2 ^ m) :
    Module.finrank (ZMod 2) (spanOfList m xs) = xorRank m xs := by
  obtain ⟨hbs, hsp⟩ := foldl_xorBasisStep_spec xs [] trivial hxs
  rw [List.map_nil, spanOfList_nil, bot_sup_eq] at hsp
  rw [← hsp]
  let res := xs.foldl (xorBasisStep m) []
  have hli := linearIndependent_of_echelon hbs
  have hmap : spanOfList m (res.map Prod.snd) =
      Submodule.span (ZMod 2) (Set.range fun i : Fin res.length ↦ eVecOfMask m res[i.1].2) := by
    rw [spanOfList]
    congr 1
    ext v
    simp only [Set.mem_range, List.getElem_map]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by simpa using i.2⟩, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by simp [i.2]⟩, hi⟩⟩
  rw [hmap, finrank_span_eq_card hli, Fintype.card_fin]
  rfl

theorem rankWeight_elemOfMask_eq_xorRank {f : Polynomial (ZMod 2)} (hf : f.Monic)
    [Fact (Irreducible f)] {m t : ℕ} (hdeg : f.natDegree = m) {ms : Fin t → ℕ}
    (hms : ∀ j, ms j < 2 ^ m) :
    rankWeight (ZMod 2) (fun j ↦ elemOfMask f (ms j)) = xorRank m (List.ofFn ms) := by
  rw [rankWeight_def]
  let e := eVecEquiv hf hdeg
  have hfin := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (Submodule.span (ZMod 2) (Set.range fun j ↦ elemOfMask f (ms j)))).finrank_eq
  rw [Submodule.map_span] at hfin
  have hrange : (e.toLinearMap : AdjoinRoot f → Fin m → ZMod 2) ''
      (Set.range fun j ↦ elemOfMask f (ms j)) =
      Set.range fun i : Fin (List.ofFn ms).length ↦ eVecOfMask m (List.ofFn ms)[i.1] := by
    ext v
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨⟨j.1, by simp [j.2]⟩, ?_⟩
      simp [e, eVecEquiv_elemOfMask hf hdeg (hms j)]
    · rintro ⟨i, rfl⟩
      have hi : i.1 < t := by simpa using i.2
      refine ⟨elemOfMask f (ms ⟨i.1, hi⟩), ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
      simp [e, eVecEquiv_elemOfMask hf hdeg (hms ⟨i.1, hi⟩)]
  rw [hfin, hrange]
  exact finrank_spanOfList_eq_xorRank fun x hx ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact hms j

theorem xorRank_le_of_subset {m : ℕ} {xs ys : List ℕ} (hxs : ∀ x ∈ xs, x < 2 ^ m)
    (hys : ∀ y ∈ ys, y < 2 ^ m) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xorRank m xs ≤ xorRank m ys := by
  rw [← finrank_spanOfList_eq_xorRank hxs, ← finrank_spanOfList_eq_xorRank hys]
  exact Submodule.finrank_mono (spanOfList_mono_of_subset hsub)

end XorEchelonRank

/-! ### 4. Algebra-Equivalence Transport to `GaloisField 2 m` -/

section AlgEquivTransport

private lemma mem_piDirectSum_span_comp_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) {k : ℕ} {ns : Fin k → ℕ}
    (vs : ∀ i : Fin k, Fin (ns i) → E₁) (w : Fin (∑ i, ns i) → E₂) :
    w ∈ piDirectSum (fun i : Fin k ↦ Submodule.span E₂ {e ∘ vs i}) ↔
      (e.symm ∘ w) ∈ piDirectSum (fun i : Fin k ↦ Submodule.span E₁ {vs i}) := by
  simp only [mem_piDirectSum_iff, Submodule.mem_span_singleton, Function.comp_apply]
  constructor
  · intro hw i
    obtain ⟨α, hα⟩ := hw i
    refine ⟨e.symm α, funext fun j ↦ ?_⟩
    have hval := congrArg e.symm (congrFun hα j)
    simpa [Pi.smul_apply, smul_eq_mul, map_mul] using hval
  · intro hw i
    obtain ⟨β, hβ⟩ := hw i
    refine ⟨e β, funext fun j ↦ ?_⟩
    have hval := congrArg e (congrFun hβ j)
    simpa [Pi.smul_apply, smul_eq_mul, map_mul] using hval

private lemma vecMul_map_comp_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (c : Fin n → E₂) :
    (e.symm ∘ c) ᵥ* A.map (algebraMap F E₁) = e.symm ∘ (c ᵥ* A.map (algebraMap F E₂)) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, map_mul,
    AlgEquiv.commutes]

theorem rankWeight_comp_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) {n : ℕ} (v : Fin n → E₁) :
    rankWeight F (e ∘ v) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def]
  have hmap : Submodule.span F (Set.range (e ∘ v)) =
      (Submodule.span F (Set.range v)).map e.toLinearEquiv.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap]
  exact (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
    e.toLinearEquiv.injective _).symm.finrank_eq

theorem isCompletelyDecomposableType_piDirectSum_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁]
    [Field E₂] [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E₁}
    (hC : IsCompletelyDecomposableType F (piDirectSum fun i ↦ Submodule.span E₁ {us i}) ns) :
    IsCompletelyDecomposableType F (piDirectSum fun i ↦ Submodule.span E₂ {e ∘ us i}) ns := by
  rcases hC with ⟨hant, hge, hlt, hn, us', hus', A, hA⟩
  refine ⟨hant, hge, fun i ↦ by simpa only [← e.toLinearEquiv.finrank_eq] using hlt i,
    hn, fun i ↦ e ∘ us' i, fun i ↦ (rankWeight_comp_algEquiv e (us' i)).trans (hus' i), A, ?_⟩
  ext y
  rw [SetLike.ext_iff] at hA
  have hAy := hA (e.symm ∘ y)
  simp only [mem_codeMulMatrix_iff, Submodule.mem_map,
    LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply] at hAy ⊢
  rw [mem_piDirectSum_span_comp_algEquiv e us' y, hAy]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
    refine ⟨(e ∘ c) ∘ (finCongr hn).symm, ⟨e ∘ c, ?_, rfl⟩, ?_⟩
    · rw [mem_piDirectSum_span_comp_algEquiv e us (e ∘ c)]
      simpa [Function.comp_def] using hc
    · have hc_eq : (e.symm ∘ ((e ∘ c) ∘ (finCongr hn).symm)) ᵥ* A.1.map (algebraMap F E₁) =
          e.symm ∘ y := by
        simpa [Function.comp_def] using hy
      rw [vecMul_map_comp_algEquiv e A.1] at hc_eq
      exact funext fun j ↦ e.symm.injective (congrFun hc_eq j)
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨(e.symm ∘ d) ∘ (finCongr hn).symm, ⟨e.symm ∘ d, ?_, rfl⟩, ?_⟩
    · exact (mem_piDirectSum_span_comp_algEquiv e us d).mp hd
    · change e.symm ∘ (d ∘ (finCongr hn).symm) ᵥ* A.1.map (algebraMap F E₁) =
        e.symm ∘ ((d ∘ (finCongr hn).symm) ᵥ* A.1.map (algebraMap F E₂))
      rw [vecMul_map_comp_algEquiv e A.1]

theorem codeWeightCount_piDirectSum_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] (e : E₁ ≃ₐ[F] E₂) {k : ℕ} {ns : Fin k → ℕ}
    (us : ∀ i : Fin k, Fin (ns i) → E₁) (w : ℕ) :
    codeWeightCount F (piDirectSum fun i : Fin k ↦ Submodule.span E₂ {e ∘ us i}) w =
      codeWeightCount F (piDirectSum fun i : Fin k ↦ Submodule.span E₁ {us i}) w := by
  rw [codeWeightCount_def, codeWeightCount_def, weightCount_def, weightCount_def]
  refine (Set.ncard_congr (fun v _ ↦ e ∘ v) ?_ ?_ ?_).symm
  · intro v ⟨hv, hwt⟩
    refine ⟨?_, (rankWeight_comp_algEquiv e _).trans hwt⟩
    change e ∘ v ∈ piDirectSum fun i : Fin k ↦ Submodule.span E₂ {e ∘ us i}
    rw [mem_piDirectSum_span_comp_algEquiv e us]
    simpa [Function.comp_def] using hv
  · intro v₁ v₂ _ _ h
    ext i
    exact e.injective (congrFun h i)
  · intro v ⟨hv, hwt⟩
    refine ⟨e.symm ∘ v, ⟨?_, ?_⟩, funext fun i ↦ by simp⟩
    · change (e.symm ∘ v) ∈ piDirectSum fun i : Fin k ↦ Submodule.span E₁ {us i}
      exact (mem_piDirectSum_span_comp_algEquiv e us v).mp hv
    · have hev : e ∘ (e.symm ∘ v) = v := funext fun i ↦ by simp
      rw [← rankWeight_comp_algEquiv e (e.symm ∘ v), hev]
      exact hwt

theorem galoisField_algEquiv_of_finrank {m : ℕ} (_hm : m ≠ 0) {E₀ : Type*} [Field E₀] [Finite E₀]
    [Algebra (ZMod 2) E₀] (hdim : Module.finrank (ZMod 2) E₀ = m) :
    Nonempty (E₀ ≃ₐ[ZMod 2] GaloisField 2 m) := by
  have hcard : Nat.card E₀ = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hdim]
  exact ⟨GaloisField.algEquivGaloisField 2 m hcard⟩

end AlgEquivTransport

end Papers.arxiv_2406_19026
