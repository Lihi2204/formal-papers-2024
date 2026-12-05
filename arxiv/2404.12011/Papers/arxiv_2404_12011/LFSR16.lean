module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Nobach, "Pseudo-random generators
   using linear feedback shift registers with output extraction", arXiv:2404.12011,
   https://arxiv.org/abs/2404.12011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12011.LFSR

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Primitivity and Full-Period Verification for `sLFSR16` and `eLFSR16` (`arXiv:2404.12011`)

This module proves unconditionally under standard Lean axioms (zero `native_decide`) that the
16-bit Fibonacci LFSR of Fig. 1 (`fig:sLFSR`, taps at flip-flops `11, 13, 14, 16`, characteristic
polynomial `X ^ 16 + X ^ 5 + X ^ 3 + X ^ 2 + 1` over `ZMod 2`) is primitive, giving exact periods
`2 ^ 16 - 1 = 65535` (`sLFSR16`) and `2 ^ 16 = 65536` (`eLFSR16`).

## Main results

* `sLFSR16Taps_isPrimitive`: `IsPrimitiveTaps sLFSR16Taps`.
* `sLFSR16Taps_isMaximal`: `IsMaximalLFSR sLFSR16Taps` (period `65535` on every nonzero state).
* `eLFSR16_full_cycle`: `eLFSR16` visits all `65536` states in one full period.
* `eLFSR16Nand_full_cycle`: even-weight bit-complement conjugacy for the literal-NAND variant on
  `sLFSR16Taps`.
-/

public section

namespace Papers.arxiv_2404_12011

open Cslib

private def polyMask16 : ℕ := 0x1002d

private noncomputable def gf2Poly16 (a : ℕ) : Polynomial (ZMod 2) :=
  ∑ i : Fin 16, if a.testBit i.val then Polynomial.X ^ i.val else 0

private noncomputable def gf2Adjoin16 (a : ℕ) : AdjoinRoot (charPoly sLFSR16Taps) :=
  AdjoinRoot.mk (charPoly sLFSR16Taps) (gf2Poly16 a)

private def mulXMod16 (a : ℕ) : ℕ :=
  let s := a <<< 1
  if s.testBit 16 then s ^^^ polyMask16 else s

private def mulMod16Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if b % 2 = 1 then acc ^^^ a else acc
    mulMod16Aux k (mulXMod16 a) (b / 2) acc'

private def mulMod16 (a b : ℕ) : ℕ :=
  mulMod16Aux 16 a b 0

private theorem charPoly_sLFSR16Taps_eq :
    charPoly sLFSR16Taps =
      Polynomial.X ^ 16 + Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 := by
  rw [charPoly_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, sLFSR16Taps_eq]
  norm_num [boolToZMod2_false, boolToZMod2_true, pow_zero, pow_one]
  ring

private theorem gf2Poly16_xor (a b : ℕ) :
    gf2Poly16 (a ^^^ b) = gf2Poly16 a + gf2Poly16 b := by
  simp only [gf2Poly16, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp [CharTwo.add_self_eq_zero]

private theorem gf2Poly16_zero : gf2Poly16 0 = 0 := by
  simp [gf2Poly16]

private theorem gf2Poly16_one : gf2Poly16 1 = 1 := by
  simp only [gf2Poly16]
  rw [Finset.sum_eq_single (0 : Fin 16)]
  · simp
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    have htb : Nat.testBit 1 i.val = false := by
      cases h : i.val with
      | zero => exact absurd h hi0
      | succ k => simp [Nat.testBit_succ]
    simp [htb]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem gf2Poly16_two : gf2Poly16 2 = Polynomial.X := by
  have htb : ∀ i : Fin 16, Nat.testBit 2 i.val = decide (i.val = 1) := by decide
  simp only [gf2Poly16, htb]
  rw [Finset.sum_eq_single (1 : Fin 16)]
  · simp
  · intro i _ hi
    have hi1 : i.val ≠ 1 := fun h ↦ hi (Fin.ext h)
    simp [hi1]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem testBit_add_pow_two_of_lt {x k n : ℕ} (hk : k < n) :
    (x + 2 ^ n).testBit k = x.testBit k := by
  have hdvd : 2 ^ (k + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 hk
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (x + 2 ^ n) / 2 ^ k = x / 2 ^ k + 2 * q := by
    rw [hq, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]
  rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
    Nat.add_mul_mod_self_left]

private theorem mulXMod16_lt {a : ℕ} (ha : a < 2 ^ 16) : mulXMod16 a < 2 ^ 16 := by
  simp only [mulXMod16, polyMask16, Nat.shiftLeft_eq, pow_one]
  have hs : a * 2 < 2 ^ 17 := by omega
  by_cases h16 : (a * 2).testBit 16 = true
  · rw [ite_eq_left h16]
    have hge : 2 ^ 16 ≤ a * 2 := by
      by_contra hlt
      have htb := Nat.testBit_lt_two_pow (by omega : a * 2 < 2 ^ 16)
      rw [h16] at htb
      exact Bool.noConfusion htb
    have hlo : a * 2 - 2 ^ 16 < 2 ^ 16 := by omega
    have hmask_lo : (0x2d : ℕ) < 2 ^ 16 := by decide
    have hxor_eq : (a * 2) ^^^ (0x1002d : ℕ) = (a * 2 - 2 ^ 16) ^^^ (0x2d : ℕ) := by
      refine Nat.eq_of_testBit_eq fun k ↦ ?_
      rw [Nat.testBit_xor, Nat.testBit_xor]
      by_cases hk : k < 16
      · have h1 : (a * 2).testBit k = (a * 2 - 2 ^ 16).testBit k := by
          have heq : a * 2 = (a * 2 - 2 ^ 16) + 2 ^ 16 := by omega
          conv_lhs => rw [heq]
          exact testBit_add_pow_two_of_lt hk
        have h2 : (0x1002d : ℕ).testBit k = (0x2d : ℕ).testBit k := by
          have heq : (0x1002d : ℕ) = 0x2d + 2 ^ 16 := by decide
          rw [heq, testBit_add_pow_two_of_lt hk]
        rw [h1, h2]
      · have hlo_k : (a * 2 - 2 ^ 16).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by omega)))
        have h2d_k : (0x2d : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hmask_lo (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hlo_k, h2d_k]
        by_cases hk16 : k = 16
        · subst hk16
          rw [h16]
          decide
        · have hk17 : 17 ≤ k := by omega
          have ha_k : (a * 2).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hk17))
          have hm_k : (0x1002d : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow
              (lt_of_lt_of_le (by decide : (0x1002d : ℕ) < 2 ^ 17)
                (Nat.pow_le_pow_right (by omega) hk17))
          rw [ha_k, hm_k]
    rw [hxor_eq]
    exact Nat.xor_lt_two_pow hlo hmask_lo
  · have h16f : (a * 2).testBit 16 = false := Bool.eq_false_iff.mpr h16
    rw [ite_eq_right h16]
    by_contra hge
    have hq : a * 2 / 65536 = 1 := by omega
    have htb : (a * 2).testBit 16 = true := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
    rw [h16f] at htb
    exact Bool.noConfusion htb

private theorem gf2Adjoin16_mulXMod16 {a : ℕ} :
    gf2Adjoin16 (mulXMod16 a) = AdjoinRoot.root (charPoly sLFSR16Taps) * gf2Adjoin16 a := by
  have hx : AdjoinRoot.mk (charPoly sLFSR16Taps) (Polynomial.X ^ 16) =
      AdjoinRoot.mk (charPoly sLFSR16Taps)
        (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
    have h0 : AdjoinRoot.mk (charPoly sLFSR16Taps)
        (Polynomial.X ^ 16 + (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)) = 0 := by
      have heq :
          Polynomial.X ^ 16 + (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) =
            charPoly sLFSR16Taps := by
        rw [charPoly_sLFSR16Taps_eq]; ring
      rw [heq]
      exact AdjoinRoot.mk_self
    have hself : ∀ p : Polynomial (ZMod 2),
        AdjoinRoot.mk (charPoly sLFSR16Taps) p + AdjoinRoot.mk (charPoly sLFSR16Taps) p = 0 := by
      intro p
      rw [← map_add, CharTwo.add_self_eq_zero, map_zero]
    rw [map_add] at h0
    set u := AdjoinRoot.mk (charPoly sLFSR16Taps) (Polynomial.X ^ 16)
    set v := AdjoinRoot.mk (charPoly sLFSR16Taps)
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
    calc
      u = u + (v + v) := by rw [hself, add_zero]
      _ = (u + v) + v := by ring
      _ = v := by rw [h0, zero_add]
  have hshift :
      Polynomial.X * gf2Poly16 a =
        gf2Poly16 (a <<< 1) +
          if (a <<< 1).testBit 16 then Polynomial.X ^ 16 else 0 := by
    simp only [gf2Poly16, Finset.mul_sum]
    have hlhs :
        ∑ i : Fin 16,
            (Polynomial.X : Polynomial (ZMod 2)) *
              (if a.testBit i.val then Polynomial.X ^ i.val else 0) =
          (∑ i : Fin 15,
              if a.testBit i.val then (Polynomial.X : Polynomial (ZMod 2)) ^ (i.val + 1) else 0) +
            (if a.testBit 15 then (Polynomial.X : Polynomial (ZMod 2)) ^ 16 else 0) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases htb : a.testBit i.val <;> simp [htb, pow_succ']
      · cases htb : a.testBit 15 <;> simp [htb, pow_succ']
    have hrhs :
        ∑ i : Fin 16,
            (if (a <<< 1).testBit i.val then (Polynomial.X : Polynomial (ZMod 2)) ^ i.val else 0) =
          ∑ i : Fin 15,
            if a.testBit i.val then (Polynomial.X : Polynomial (ZMod 2)) ^ (i.val + 1) else 0 := by
      rw [Fin.sum_univ_succ]
      have h0 : (a <<< 1).testBit 0 = false := by simp
      simp only [Fin.val_zero, h0, Bool.false_eq_true, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htb : (a <<< 1).testBit (i.val + 1) = a.testBit i.val := by
        simp [Nat.testBit_shiftLeft]
      simp only [Fin.val_succ, htb]
    have h16 : (a <<< 1).testBit 16 = a.testBit 15 := by simp [Nat.testBit_shiftLeft]
    rw [hlhs, hrhs, h16]
  have hmask_tb : ∀ i : Fin 16,
      polyMask16.testBit i.val = decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 5) := by
    decide
  have hmask : gf2Poly16 polyMask16 =
      Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 := by
    simp only [gf2Poly16, hmask_tb, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ]
    norm_num [pow_zero, pow_one]
    ring
  simp only [gf2Adjoin16, mulXMod16]
  have hrm : AdjoinRoot.root (charPoly sLFSR16Taps) *
      AdjoinRoot.mk (charPoly sLFSR16Taps) (gf2Poly16 a) =
      AdjoinRoot.mk (charPoly sLFSR16Taps) (Polynomial.X * gf2Poly16 a) := by
    rw [map_mul, AdjoinRoot.mk_X]
  rw [hrm, hshift]
  by_cases h16 : (a <<< 1).testBit 16 = true
  · rw [ite_eq_left h16, ite_eq_left h16, gf2Poly16_xor, map_add, map_add, hmask, hx]
  · simp [h16]

private theorem gf2Poly16_eq_mod_add_div {b : ℕ} (hb : b < 2 ^ 16) :
    gf2Poly16 b = (if b % 2 = 1 then 1 else 0) + Polynomial.X * gf2Poly16 (b / 2) := by
  have hb15 : (b / 2).testBit 15 = false :=
    Nat.testBit_lt_two_pow (by omega : b / 2 < 2 ^ 15)
  have hrhs :
      Polynomial.X * gf2Poly16 (b / 2) =
        ∑ i : Fin 15, if (b / 2).testBit i.val then Polynomial.X ^ (i.val + 1) else 0 := by
    rw [gf2Poly16, Finset.mul_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, hb15, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases htb : (b / 2).testBit i.val <;> simp [htb, pow_succ']
  rw [hrhs, gf2Poly16, Fin.sum_univ_succ]
  congr 1
  simp [Nat.testBit_zero]

private theorem mulMod16Aux_spec (k a b acc : ℕ) (hk : k ≤ 16) (ha : a < 2 ^ 16) (hb : b < 2 ^ k)
    (hacc : acc < 2 ^ 16) :
    mulMod16Aux k a b acc < 2 ^ 16 ∧
      gf2Adjoin16 (mulMod16Aux k a b acc) =
        gf2Adjoin16 acc + gf2Adjoin16 a * gf2Adjoin16 b := by
  induction k generalizing a b acc with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    refine ⟨hacc, ?_⟩
    simp [mulMod16Aux, gf2Adjoin16, gf2Poly16_zero]
  | succ k ih =>
    simp only [mulMod16Aux]
    have ha' : mulXMod16 a < 2 ^ 16 := mulXMod16_lt ha
    have hb' : b / 2 < 2 ^ k := by rw [pow_succ] at hb; omega
    have hacc' : (if b % 2 = 1 then acc ^^^ a else acc) < 2 ^ 16 := by
      split_ifs
      · exact Nat.xor_lt_two_pow hacc ha
      · exact hacc
    obtain ⟨hlt, hval⟩ := ih (mulXMod16 a) (b / 2) _ (by omega) ha' hb' hacc'
    refine ⟨hlt, ?_⟩
    rw [hval, gf2Adjoin16_mulXMod16]
    have hb16 : b < 2 ^ 16 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hk)
    have hgb : gf2Adjoin16 b =
        (if b % 2 = 1 then 1 else 0) +
          AdjoinRoot.root (charPoly sLFSR16Taps) * gf2Adjoin16 (b / 2) := by
      simp only [gf2Adjoin16]
      rw [gf2Poly16_eq_mod_add_div hb16, map_add, map_mul, AdjoinRoot.mk_X]
      split_ifs <;> simp
    rw [hgb]
    split_ifs with hodd
    · simp only [gf2Adjoin16, gf2Poly16_xor, map_add]
      ring
    · ring

private theorem mulMod16_spec {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    mulMod16 a b < 2 ^ 16 ∧ gf2Adjoin16 (mulMod16 a b) = gf2Adjoin16 a * gf2Adjoin16 b := by
  have h := mulMod16Aux_spec 16 a b 0 le_rfl ha hb (by omega)
  simpa [mulMod16, gf2Adjoin16, gf2Poly16_zero] using h

private theorem gf2Adjoin16_injective_lt {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (heq : gf2Adjoin16 a = gf2Adjoin16 b) : a = b := by
  have hPdeg : (charPoly sLFSR16Taps).natDegree = 16 := charPoly_natDegree sLFSR16Taps
  have hdvd : charPoly sLFSR16Taps ∣ gf2Poly16 a - gf2Poly16 b := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub]
    exact sub_eq_zero.mpr heq
  have hdeg : ∀ m, (gf2Poly16 m).natDegree < 16 := by
    intro m
    have hle : (gf2Poly16 m).natDegree ≤ 15 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [gf2Poly16, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hilt := i.isLt
      split_ifs
      · rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
      · simp
    omega
  have hzero : gf2Poly16 a - gf2Poly16 b = 0 := by
    by_contra hne
    have hle : (charPoly sLFSR16Taps).natDegree ≤ (gf2Poly16 a - gf2Poly16 b).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : (gf2Poly16 a - gf2Poly16 b).natDegree < 16 :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (hdeg a) (hdeg b))
    omega
  have hpeq : gf2Poly16 a = gf2Poly16 b := sub_eq_zero.mp hzero
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 16
  · have hcoeff : ∀ m, (gf2Poly16 m).coeff k = if m.testBit k then 1 else 0 := by
      intro m
      simp only [gf2Poly16, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · split_ifs <;> simp [Polynomial.coeff_X_pow]
      · intro i _ hi
        have hne : k ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
        split_ifs <;> simp [Polynomial.coeff_X_pow, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff k) hpeq
    rw [hcoeff a, hcoeff b] at hc
    cases ha_k : a.testBit k <;> cases hb_k : b.testBit k <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem root_pow_sq_eq {e a c : ℕ} (ha : a < 2 ^ 16)
    (h1 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ e = gf2Adjoin16 a)
    (hm : mulMod16 a a = c) :
    AdjoinRoot.root (charPoly sLFSR16Taps) ^ (2 * e) = gf2Adjoin16 c := by
  rw [two_mul, pow_add, h1, ← (mulMod16_spec ha ha).2, hm]

private theorem root_pow_mul_eq {e₁ e₂ a b c : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (h1 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ e₁ = gf2Adjoin16 a)
    (h2 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ e₂ = gf2Adjoin16 b)
    (hm : mulMod16 a b = c) :
    AdjoinRoot.root (charPoly sLFSR16Taps) ^ (e₁ + e₂) = gf2Adjoin16 c := by
  rw [pow_add, h1, h2, ← (mulMod16_spec ha hb).2, hm]

private theorem prime_dvd_65535_cases {p : ℕ} (hp : p.Prime) (hd : p ∣ 65535) :
    p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 := by
  have hfac : 65535 = 3 * (5 * (17 * 257)) := by norm_num
  rw [hfac] at hd
  rcases hp.dvd_mul.mp hd with h3 | h1
  · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
  · rcases hp.dvd_mul.mp h1 with h5 | h2
    · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
    · rcases hp.dvd_mul.mp h2 with h17 | h257
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h257

/-- Fig. 1's 16-bit Fibonacci LFSR (`sLFSR16`, taps at flip-flops `11, 13, 14, 16`, characteristic
polynomial `X^16 + X^5 + X^3 + X^2 + 1`) is algebraically primitive (`main.tex:169–173`). -/
theorem sLFSR16Taps_isPrimitive : IsPrimitiveTaps sLFSR16Taps := by
  rw [isPrimitiveTaps_iff]
  refine ⟨by decide, ?_⟩
  change orderOf (AdjoinRoot.root (charPoly sLFSR16Taps)) = 65535
  -- Step 1: Compute the 15 repeated squarings `x^(2^k)` (`k = 0..14`) via `mulMod16`.
  have hs0 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 1 = gf2Adjoin16 0x2 := by
    simp [gf2Adjoin16, gf2Poly16_two, AdjoinRoot.mk_X]
  have hs1 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 2 = gf2Adjoin16 0x4 :=
    root_pow_sq_eq (by decide) hs0 rfl
  have hs2 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 4 = gf2Adjoin16 0x10 :=
    root_pow_sq_eq (by decide) hs1 rfl
  have hs3 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 8 = gf2Adjoin16 0x100 :=
    root_pow_sq_eq (by decide) hs2 rfl
  have hs4 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 16 = gf2Adjoin16 0x2d :=
    root_pow_sq_eq (by decide) hs3 rfl
  have hs5 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 32 = gf2Adjoin16 0x451 :=
    root_pow_sq_eq (by decide) hs4 rfl
  have hs6 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 64 = gf2Adjoin16 0x13d1 :=
    root_pow_sq_eq (by decide) hs5 rfl
  have hs7 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 128 = gf2Adjoin16 0x7c98 :=
    root_pow_sq_eq (by decide) hs6 rfl
  have hs8 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 256 = gf2Adjoin16 0x18a :=
    root_pow_sq_eq (by decide) hs7 rfl
  have hs9 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 512 = gf2Adjoin16 0x4069 :=
    root_pow_sq_eq (by decide) hs8 rfl
  have hs10 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 1024 = gf2Adjoin16 0xc41b :=
    root_pow_sq_eq (by decide) hs9 rfl
  have hs11 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 2048 = gf2Adjoin16 0x92d0 :=
    root_pow_sq_eq (by decide) hs10 rfl
  have hs12 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 4096 = gf2Adjoin16 0x3dab :=
    root_pow_sq_eq (by decide) hs11 rfl
  have hs13 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 8192 = gf2Adjoin16 0xd4f8 :=
    root_pow_sq_eq (by decide) hs12 rfl
  have hs14 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 16384 = gf2Adjoin16 0xebd5 :=
    root_pow_sq_eq (by decide) hs13 rfl
  -- Step 2: Assemble `x^255`, `x^3855`, `x^13107`, `x^21845`, and `x^65535`.
  have hp3 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 3 = gf2Adjoin16 0x8 :=
    root_pow_mul_eq (by decide) (by decide) hs0 hs1 rfl
  have hp7 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 7 = gf2Adjoin16 0x80 :=
    root_pow_mul_eq (by decide) (by decide) hp3 hs2 rfl
  have hp15 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 15 = gf2Adjoin16 0x8000 :=
    root_pow_mul_eq (by decide) (by decide) hp7 hs3 rfl
  have hp48 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 48 = gf2Adjoin16 0xbdbd :=
    root_pow_mul_eq (by decide) (by decide) hs4 hs5 rfl
  have hp112 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 112 = gf2Adjoin16 0xfca3 :=
    root_pow_mul_eq (by decide) (by decide) hp48 hs6 rfl
  have hp240 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 240 = gf2Adjoin16 0xc70f :=
    root_pow_mul_eq (by decide) (by decide) hp112 hs7 rfl
  have hp255 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 255 = gf2Adjoin16 0xc5 :=
    root_pow_mul_eq (by decide) (by decide) hp15 hp240 rfl
  have hp768 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 768 = gf2Adjoin16 0xd0a0 :=
    root_pow_mul_eq (by decide) (by decide) hs8 hs9 rfl
  have hp1792 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 1792 = gf2Adjoin16 0x43f8 :=
    root_pow_mul_eq (by decide) (by decide) hp768 hs10 rfl
  have hp3840 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 3840 = gf2Adjoin16 0x7804 :=
    root_pow_mul_eq (by decide) (by decide) hp1792 hs11 rfl
  have hp3855 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 3855 = gf2Adjoin16 0xacb4 :=
    root_pow_mul_eq (by decide) (by decide) hp15 hp3840 rfl
  have hp17 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 17 = gf2Adjoin16 0x5a :=
    root_pow_mul_eq (by decide) (by decide) hs0 hs4 rfl
  have hp273 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 273 = gf2Adjoin16 0x7564 :=
    root_pow_mul_eq (by decide) (by decide) hp17 hs8 rfl
  have hp4369 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 4369 = gf2Adjoin16 0x3c0f :=
    root_pow_mul_eq (by decide) (by decide) hp273 hs12 rfl
  have hp8738 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 8738 = gf2Adjoin16 0x90c5 :=
    root_pow_sq_eq (by decide) hp4369 rfl
  have hp13107 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 13107 = gf2Adjoin16 0x86fa :=
    root_pow_mul_eq (by decide) (by decide) hp4369 hp8738 rfl
  have hp5 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 5 = gf2Adjoin16 0x20 :=
    root_pow_mul_eq (by decide) (by decide) hs0 hs2 rfl
  have hp21 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 21 = gf2Adjoin16 0x5a0 :=
    root_pow_mul_eq (by decide) (by decide) hp5 hs4 rfl
  have hp85 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 85 = gf2Adjoin16 0xef3 :=
    root_pow_mul_eq (by decide) (by decide) hp21 hs6 rfl
  have hp1280 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 1280 = gf2Adjoin16 0xad63 :=
    root_pow_mul_eq (by decide) (by decide) hs8 hs10 rfl
  have hp5376 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 5376 = gf2Adjoin16 0x94ec :=
    root_pow_mul_eq (by decide) (by decide) hp1280 hs12 rfl
  have hp21760 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 21760 = gf2Adjoin16 0x5bcb :=
    root_pow_mul_eq (by decide) (by decide) hp5376 hs14 rfl
  have hp21845 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 21845 = gf2Adjoin16 0xacca :=
    root_pow_mul_eq (by decide) (by decide) hp85 hp21760 rfl
  have hp43690 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 43690 = gf2Adjoin16 0xaccb :=
    root_pow_sq_eq (by decide) hp21845 rfl
  have hp65535 : AdjoinRoot.root (charPoly sLFSR16Taps) ^ 65535 = gf2Adjoin16 1 :=
    root_pow_mul_eq (by decide) (by decide) hp21845 hp43690 rfl
  have h1 : gf2Adjoin16 1 = 1 := by simp [gf2Adjoin16, gf2Poly16_one]
  refine orderOf_eq_of_pow_and_pow_div_prime (hp65535.trans h1) ?_
  intro p hp hd hpow1
  rcases prime_dvd_65535_cases hp hd with rfl | rfl | rfl | rfl
  · exact absurd (gf2Adjoin16_injective_lt (by decide) (by decide)
      (hp21845.symm.trans (hpow1.trans h1.symm))) (by decide)
  · exact absurd (gf2Adjoin16_injective_lt (by decide) (by decide)
      (hp13107.symm.trans (hpow1.trans h1.symm))) (by decide)
  · exact absurd (gf2Adjoin16_injective_lt (by decide) (by decide)
      (hp3855.symm.trans (hpow1.trans h1.symm))) (by decide)
  · exact absurd (gf2Adjoin16_injective_lt (by decide) (by decide)
      (hp255.symm.trans (hpow1.trans h1.symm))) (by decide)

/-- Fig. 1's 16-bit standard Fibonacci LFSR `sLFSR16` is maximal-length with exact period
`2^16 - 1 = 65535` on every nonzero state (`sec:sLFSR`, `main.tex:165–173`). -/
theorem sLFSR16Taps_isMaximal : IsMaximalLFSR sLFSR16Taps :=
  sLFSR16Taps_isPrimitive.isMaximalLFSR

/-- Fig. 3's 16-bit extended Fibonacci LFSR `eLFSR16` visits all `2^16 = 65536` internal states in
one full period (`sec:eLFSR`, `main.tex:323–340`). -/
theorem eLFSR16_full_cycle (s : BitString 16) :
    (eLFSRStep sLFSR16Taps)^[65536] s = s ∧
      Function.Bijective (fun t : Fin 65536 ↦ (eLFSRStep sLFSR16Taps)^[t.val] s) :=
  sLFSR16Taps_isMaximal.eLFSR_full_cycle s

/-- Because `sLFSR16Taps` has Hamming weight `4` (even), the literal-`NAND` variant
`eLFSRNandStep sLFSR16Taps` is bit-complement conjugate to `eLFSRStep sLFSR16Taps` and therefore
also has period `65536`. -/
theorem eLFSR16Nand_full_cycle (s : BitString 16) :
    (eLFSRNandStep sLFSR16Taps)^[65536] s = s ∧
      Function.Bijective (fun t : Fin 65536 ↦ (eLFSRNandStep sLFSR16Taps)^[t.val] s) :=
  sLFSR16Taps_isMaximal.eLFSRNand_full_cycle (by decide) s

end Papers.arxiv_2404_12011
