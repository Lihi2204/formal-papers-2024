module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. R. Mishra, Yogesh Kumar, Susanta
   Samanta, Atul Gaur, "A New Algorithm for Computing Branch Number of Non-Singular Matrices
   over Finite Fields", arXiv:2405.07007, https://arxiv.org/abs/2405.07007, DOI:
   https://doi.org/10.1007/978-3-031-71073-5_9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2405_07007.SpecialMatrices

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples over `𝔽_{2^8}` (Khazad MDS Matrix and Filtering Example)

Formalization of Examples 1 (`branch_no_exm`, `main.tex:387-415`) and 2 (`main.tex:424-459`) of
Mishra–Kumar–Samanta–Gaur (`arXiv:2405.07007`), over the finite field
`𝔽_{2^8} ≅ 𝔽_2[x] / (x^8 + x^4 + x^3 + x^2 + 1)`.

## Main definitions

- `Papers.arxiv_2405_07007.khazadPoly`: `X^8 + X^4 + X^3 + X^2 + 1` over `ZMod 2`.
- `Papers.arxiv_2405_07007.GF256`: computable 256-element finite field provably isomorphic to
  `AdjoinRoot khazadPoly` (`gf256RingEquivAdjoinRoot`), with `Field GF256`, `Fintype GF256`,
  `CharP GF256 2`, and `Fintype.card GF256 = 256`.
- `Papers.arxiv_2405_07007.khazadMatrix`: the `8 × 8` involutory MDS Hadamard matrix from
  Example 1 (`branch_no_exm`, Barreto–Rijmen 2000).
- `Papers.arxiv_2405_07007.ex2Matrix` and `ex2MatrixInv`: the `8 × 8` matrix and its inverse
  from Example 2 (`main.tex:424-459`).

## Main results

- `irreducible_khazadPoly`: irreducibility of `x^8 + x^4 + x^3 + x^2 + 1` over `𝔽_2`.
- `gf256RingEquivAdjoinRoot`: ring isomorphism `GF256 ≃+* AdjoinRoot khazadPoly`.
- `isBlockHadamard_khazadMatrix`, `isInvolutory_khazadMatrix`, `khazad_repFinset_cards`:
  Example 1 Hadamard, involutory, and search-space cardinality properties.
- `ex2Matrix_mul_ex2MatrixInv`, `isUnit_ex2Matrix`, `diffBranchNumber_ex2Matrix`,
  `getBranchNumber_ex2Matrix`: full verification of Example 2 (`\mathcal{B}(M) = 3`, with
  minimum `3` achieved in both `S_1` and `S_2`).
-/

public section

namespace Papers.arxiv_2405_07007

open Matrix Polynomial

section GF256Field

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The primitive defining polynomial `x^8 + x^4 + x^3 + x^2 + 1` of `𝔽_{2^8}` used in Examples 1
and 2 (`main.tex:388, 425`). -/
noncomputable def khazadPoly : (ZMod 2)[X] :=
  X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

private noncomputable def polyOfBits (d m : ℕ) : (ZMod 2)[X] :=
  ∑ k ∈ Finset.range d, if m.testBit k then X ^ k else 0

private lemma polyOfBits_coeff (d m k : ℕ) :
    (polyOfBits d m).coeff k = if k < d ∧ m.testBit k then 1 else 0 := by
  unfold polyOfBits
  rw [← Polynomial.lcoeff_apply, map_sum]
  by_cases hkd : k < d
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.lcoeff_apply]
      by_cases hbit : m.testBit k
      · simp [hkd, hbit]
      · simp [hkd, hbit]
    · intro j _ hjk
      simp only [Polynomial.lcoeff_apply]
      split_ifs
      · simp [Polynomial.coeff_X_pow, hjk.symm]
      · simp
    · intro hkmem
      exact absurd (Finset.mem_range.mpr hkd) hkmem
  · rw [Finset.sum_eq_zero]
    · simp [hkd]
    · intro j hj
      simp only [Polynomial.lcoeff_apply]
      have hjk : j ≠ k := by
        have := Finset.mem_range.mp hj
        omega
      split_ifs
      · simp [Polynomial.coeff_X_pow, hjk.symm]
      · simp

private lemma polyOfBits_zero (d : ℕ) : polyOfBits d 0 = 0 := by
  ext k
  simp [polyOfBits_coeff]

private lemma polyOfBits_one {d : ℕ} (hd : 1 ≤ d) : polyOfBits d 1 = 1 := by
  ext k
  rw [polyOfBits_coeff, Polynomial.coeff_one]
  cases k with
  | zero =>
    have h0 : 0 < d := by omega
    simp [h0]
  | succ k' =>
    have hbit : (1 : ℕ).testBit (k' + 1) = false := by
      have hpow : 1 < 2 ^ (k' + 1) := by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow hpow
    simp [hbit]

private lemma polyOfBits_xor (d a b : ℕ) :
    polyOfBits d (a ^^^ b) = polyOfBits d a + polyOfBits d b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext k
  rw [Polynomial.coeff_add, polyOfBits_coeff, polyOfBits_coeff, polyOfBits_coeff, Nat.testBit_xor]
  by_cases hkd : k < d
  · cases a.testBit k <;> cases b.testBit k <;> simp [hkd, h11]
  · simp [hkd]

private lemma polyOfBits_eq_of_lt {d₁ d₂ m : ℕ} (hd : d₁ ≤ d₂) (hm : m < 2 ^ d₁) :
    polyOfBits d₂ m = polyOfBits d₁ m := by
  ext k
  rw [polyOfBits_coeff, polyOfBits_coeff]
  by_cases hkd : k < d₁
  · have hkd2 : k < d₂ := by omega
    simp [hkd, hkd2]
  · have hbit : m.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hkd, hbit]

private lemma polyOfBits_khazad : polyOfBits 9 0x11d = khazadPoly := by
  ext k
  rw [polyOfBits_coeff]
  unfold khazadPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hk : k < 9
  · interval_cases k <;> decide
  · have h0 : k ≠ 0 := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    have h4 : k ≠ 4 := by omega
    have h8 : k ≠ 8 := by omega
    simp [hk, h0, h2, h3, h4, h8]

private lemma khazadPoly_natDegree : khazadPoly.natDegree = 8 := by
  unfold khazadPoly
  have h1 : (X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree < 8 := by
    compute_degree!
  have h2 : (X ^ 8 : (ZMod 2)[X]).natDegree = 8 := Polynomial.natDegree_X_pow 8
  have hrew : (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) =
      X ^ 8 + (X ^ 4 + X ^ 3 + X ^ 2 + 1) := by ring
  rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h2]

private lemma khazadPoly_monic : khazadPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, khazadPoly_natDegree]
  unfold khazadPoly
  simp [Polynomial.coeff_one]

private lemma polyOfBits_shiftLeft_one (d a : ℕ) :
    polyOfBits (d + 1) (a <<< 1) = X * polyOfBits d a := by
  ext k
  cases k with
  | zero =>
    rw [polyOfBits_coeff, Polynomial.coeff_X_mul_zero]
    simp
  | succ k' =>
    rw [polyOfBits_coeff, Polynomial.coeff_X_mul, polyOfBits_coeff, Nat.testBit_shiftLeft]
    simp only [Nat.succ_lt_succ_iff, Nat.le_add_left, decide_true, Nat.add_sub_cancel,
      Bool.true_and]

private lemma polyOfBits_succ_eq (d b : ℕ) :
    polyOfBits (d + 1) b =
      (if b.testBit 0 then (1 : (ZMod 2)[X]) else 0) + X * polyOfBits d (b >>> 1) := by
  ext k
  rw [polyOfBits_coeff, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, add_zero]
    by_cases h : b.testBit 0
    · simp [h]
    · simp [h]
  | succ k' =>
    rw [Polynomial.coeff_X_mul, polyOfBits_coeff, Nat.testBit_shiftRight, add_comm 1 k']
    by_cases h : b.testBit 0
    · simp [h, Polynomial.coeff_one]
    · simp [h]

private lemma polyOfBits_natDegree_lt (d m : ℕ) (hd : 1 ≤ d) :
    (polyOfBits d m).natDegree < d := by
  by_cases h0 : polyOfBits d m = 0
  · rw [h0, Polynomial.natDegree_zero]
    omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [polyOfBits_coeff]
    have hnot : ¬ k < d := by omega
    simp [hnot]

private lemma polyOfBits_inj {d a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (h : polyOfBits d a = polyOfBits d b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hkd : k < d
  · have hc := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff k) h
    rw [polyOfBits_coeff, polyOfBits_coeff] at hc
    simp only [hkd, true_and] at hc
    cases ha_bit : a.testBit k <;> cases hb_bit : b.testBit k
    · rfl
    · simp [ha_bit, hb_bit] at hc
    · simp [ha_bit, hb_bit] at hc
    · rfl
  · have h1 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : b.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

private lemma exists_polyOfBits_eq (d : ℕ) (f : (ZMod 2)[X])
    (hf : ∀ k, d ≤ k → f.coeff k = 0) :
    ∃ m < 2 ^ d, polyOfBits d m = f := by
  induction d generalizing f with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    ext k
    rw [polyOfBits_zero, Polynomial.coeff_zero, hf k (Nat.zero_le k)]
  | succ d ih =>
    let f' : (ZMod 2)[X] := f.divX
    have hf' : ∀ k, d ≤ k → f'.coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_divX]
      exact hf (k + 1) (by omega)
    obtain ⟨m', hm', heq⟩ := ih f' hf'
    let b0 : ℕ := if f.coeff 0 = 0 then 0 else 1
    let m : ℕ := 2 * m' + b0
    have hm : m < 2 ^ (d + 1) := by
      have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
      rw [pow_succ']
      omega
    refine ⟨m, hm, ?_⟩
    rw [polyOfBits_succ_eq]
    have hshift : m >>> 1 = m' := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hb0 : b0 < 2 := by dsimp [b0]; split_ifs <;> omega
      dsimp [m]
      omega
    have hbit0 : m.testBit 0 = decide (f.coeff 0 ≠ 0) := by
      rw [Nat.testBit_zero]
      dsimp [m, b0]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    rw [hshift, heq, hbit0]
    ext k
    rw [Polynomial.coeff_add]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, add_zero]
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h01 (f.coeff 0) with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ k' =>
      rw [Polynomial.coeff_X_mul]
      by_cases h0 : f.coeff 0 = 0
      · simp [h0, f', Polynomial.coeff_divX]
      · simp [h0, f', Polynomial.coeff_divX, Polynomial.coeff_one]

private lemma testBit_log_two {n : ℕ} (hn : n ≠ 0) : n.testBit (Nat.log 2 n) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hpow : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := pow_succ' 2 _
  have hpos : 0 < 2 ^ Nat.log 2 n := pow_pos (by omega) _
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
    have h1 : 1 ≤ n / 2 ^ Nat.log 2 n := Nat.le_div_iff_mul_le hpos |>.mpr (by omega)
    have h2 : n / 2 ^ Nat.log 2 n < 2 := Nat.div_lt_iff_lt_mul hpos |>.mpr (by omega)
    omega
  simp [hdiv]

private def polyDeg (a : ℕ) : ℕ :=
  Nat.log 2 a

private def polyRemAux : ℕ → ℕ → ℕ → ℕ
  | 0, r, _ => r
  | fuel + 1, r, d =>
      if r = 0 ∨ d = 0 ∨ polyDeg r < polyDeg d then r
      else polyRemAux fuel (r ^^^ (d <<< (polyDeg r - polyDeg d))) d

private def polyRem (r d : ℕ) : ℕ :=
  polyRemAux 10 r d

private lemma polyOfBits_shiftLeft_gen (n s a : ℕ) :
    polyOfBits (n + s) (a <<< s) = X ^ s * polyOfBits n a := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : a <<< (s + 1) = (a <<< s) <<< 1 := Nat.shiftLeft_add a s 1
    rw [← add_assoc, h1, polyOfBits_shiftLeft_one (n + s) (a <<< s), ih, pow_succ']
    ring

private lemma polyRemAux_zero (fuel d : ℕ) : polyRemAux fuel 0 d = 0 := by
  cases fuel <;> simp [polyRemAux]

private lemma polyRemAux_dvd (fuel r d : ℕ) (hr : r < 2 ^ 9) :
    polyOfBits 9 d ∣ polyOfBits 9 r - polyOfBits 9 (polyRemAux fuel r d) := by
  induction fuel generalizing r with
  | zero =>
    simp [polyRemAux]
  | succ fuel ih =>
    unfold polyRemAux
    split_ifs with hstop
    · simp
    · push Not at hstop
      obtain ⟨hr0, hd0, hdeg⟩ := hstop
      set s := polyDeg r - polyDeg d
      have hdlt : d < 2 ^ (polyDeg d + 1) := Nat.lt_pow_succ_log_self (by omega) d
      have hr_deg : polyDeg r ≤ 8 := by
        have hlt : polyDeg r < 9 := (Nat.log_lt_iff_lt_pow (by omega) hr0).mpr hr
        omega
      have hs : polyDeg d + 1 + s ≤ 9 := by omega
      have hsh_lt_small : d <<< s < 2 ^ (polyDeg d + 1 + s) := by
        rw [Nat.shiftLeft_eq, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hdlt (pow_pos (by omega) s)
      have hsh_lt : d <<< s < 2 ^ 9 :=
        lt_of_lt_of_le hsh_lt_small (Nat.pow_le_pow_right (by omega) hs)
      have hxor_lt : r ^^^ (d <<< s) < 2 ^ 9 := Nat.xor_lt_two_pow hr hsh_lt
      have hih := ih (r ^^^ (d <<< s)) hxor_lt
      have hstep : polyOfBits 9 (r ^^^ (d <<< s)) =
          polyOfBits 9 r + X ^ s * polyOfBits 9 d := by
        rw [polyOfBits_xor]
        congr 1
        have h1 := polyOfBits_eq_of_lt hs hsh_lt_small
        rw [h1, polyOfBits_shiftLeft_gen (polyDeg d + 1) s d]
        have h2 := polyOfBits_eq_of_lt (show polyDeg d + 1 ≤ 9 by omega) hdlt
        rw [h2]
      have hdiff : polyOfBits 9 r - polyOfBits 9 (polyRemAux fuel (r ^^^ (d <<< s)) d) =
          (polyOfBits 9 (r ^^^ (d <<< s)) - polyOfBits 9 (polyRemAux fuel (r ^^^ (d <<< s)) d)) -
            X ^ s * polyOfBits 9 d := by
        rw [hstep]
        ring
      rw [hdiff]
      exact dvd_sub hih (dvd_mul_left _ _)

private lemma polyRemAux_lt (fuel r d : ℕ) (hr : r < 2 ^ 9)
    (hd0 : d ≠ 0) (hfuel : polyDeg r < fuel + polyDeg d) :
    polyRemAux fuel r d < 2 ^ polyDeg d := by
  induction fuel generalizing r with
  | zero =>
    unfold polyRemAux
    by_cases hr0 : r = 0
    · rw [hr0]; exact pow_pos (by omega) _
    · have hlt : polyDeg r < polyDeg d := by omega
      have : r < 2 ^ (polyDeg r + 1) := Nat.lt_pow_succ_log_self (by omega) r
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
  | succ fuel ih =>
    unfold polyRemAux
    split_ifs with hstop
    · rcases hstop with rfl | hd0' | hlt
      · exact pow_pos (by omega) _
      · exact absurd hd0' hd0
      · by_cases hr0 : r = 0
        · rw [hr0]; exact pow_pos (by omega) _
        · have : r < 2 ^ (polyDeg r + 1) := Nat.lt_pow_succ_log_self (by omega) r
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    · push Not at hstop
      obtain ⟨hr0, _, hdeg⟩ := hstop
      set s := polyDeg r - polyDeg d
      have hdlt : d < 2 ^ (polyDeg d + 1) := Nat.lt_pow_succ_log_self (by omega) d
      have hr_deg : polyDeg r ≤ 8 := by
        have hlt : polyDeg r < 9 := (Nat.log_lt_iff_lt_pow (by omega) hr0).mpr hr
        omega
      have hs : polyDeg d + 1 + s ≤ 9 := by omega
      have hsh_lt : d <<< s < 2 ^ 9 := by
        have h1 : d <<< s < 2 ^ (polyDeg d + 1 + s) := by
          rw [Nat.shiftLeft_eq, pow_add]
          exact Nat.mul_lt_mul_of_pos_right hdlt (pow_pos (by omega) s)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hs)
      have hxor_lt : r ^^^ (d <<< s) < 2 ^ 9 := Nat.xor_lt_two_pow hr hsh_lt
      have htop_drop : r ^^^ (d <<< s) < 2 ^ polyDeg r := by
        have htop_r : r.testBit (polyDeg r) = true := testBit_log_two hr0
        have htop_d : d.testBit (polyDeg d) = true := testBit_log_two hd0
        have htop_sh : (d <<< s).testBit (polyDeg r) = true := by
          rw [Nat.testBit_shiftLeft]
          have hle : s ≤ polyDeg r := by omega
          have hsub : polyDeg r - s = polyDeg d := by omega
          simp [hle, hsub, htop_d]
        have hall : ∀ k ≥ polyDeg r, (r ^^^ (d <<< s)).testBit k = false := by
          intro k hk
          rw [Nat.testBit_xor]
          by_cases heq : k = polyDeg r
          · subst heq; simp [htop_r, htop_sh]
          · have hr_lt : r < 2 ^ k := by
              have h1 : r < 2 ^ (polyDeg r + 1) := Nat.lt_pow_succ_log_self (by omega) r
              exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
            have hsh_k : d <<< s < 2 ^ k := by
              rw [Nat.shiftLeft_eq]
              have : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
              rw [this]
              exact Nat.mul_lt_mul_of_pos_right
                (lt_of_lt_of_le hdlt (Nat.pow_le_pow_right (by omega) (by omega)))
                (pow_pos (by omega) s)
            simp [Nat.testBit_lt_two_pow hr_lt, Nat.testBit_lt_two_pow hsh_k]
        by_contra hge
        push Not at hge
        have hne0 : r ^^^ (d <<< s) ≠ 0 := by
          have := pow_pos (show 0 < 2 by omega) (polyDeg r)
          omega
        have hlog : polyDeg r ≤ Nat.log 2 (r ^^^ (d <<< s)) :=
          (Nat.le_log_iff_pow_le (by omega) hne0).mpr hge
        have htrue := testBit_log_two hne0
        have hfalse := hall _ hlog
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      by_cases h0 : r ^^^ (d <<< s) = 0
      · rw [h0, polyRemAux_zero]
        exact pow_pos (by omega) _
      · have hdeg_drop : polyDeg (r ^^^ (d <<< s)) < fuel + polyDeg d := by
          have : polyDeg (r ^^^ (d <<< s)) < polyDeg r :=
            (Nat.log_lt_iff_lt_pow (by omega) h0).mpr htop_drop
          omega
        exact ih (r ^^^ (d <<< s)) hxor_lt hdeg_drop

/-- `khazadPoly = x^8 + x^4 + x^3 + x^2 + 1` is irreducible over `𝔽_2` (`ZMod 2`). -/
theorem irreducible_khazadPoly : Irreducible khazadPoly := by
  have hcheck : ∀ a : Fin 30, polyRem 0x11d (a.1 + 2) ≠ 0 := by decide
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [khazadPoly_natDegree] at hdeg
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hfg
      exact khazadPoly_monic.ne_zero hfg
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfg
      exact khazadPoly_monic.ne_zero hfg
    have hdeg_sum : f.natDegree + g.natDegree = 8 := by
      have := congr_arg Polynomial.natDegree hfg
      rw [khazadPoly_natDegree, Polynomial.natDegree_mul hf0 hg0] at this
      exact this.symm
    by_contra hneither
    push Not at hneither
    have hf_pos : 1 ≤ f.natDegree := by
      by_contra h0
      have hdeg0 : f.natDegree = 0 := by omega
      exact hneither.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hf0, hdeg0]; rfl))
    have hg_pos : 1 ≤ g.natDegree := by
      by_contra h0
      have hdeg0 : g.natDegree = 0 := by omega
      exact hneither.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, hdeg0]; rfl))
    have hex : ∃ p : (ZMod 2)[X], 1 ≤ p.natDegree ∧ p.natDegree ≤ 4 ∧ p ∣ khazadPoly := by
      by_cases hle : f.natDegree ≤ 4
      · exact ⟨f, hf_pos, hle, ⟨g, hfg⟩⟩
      · exact ⟨g, hg_pos, by omega, ⟨f, by rw [mul_comm, ← hfg]⟩⟩
    obtain ⟨p, hp1, hp4, hpdvd⟩ := hex
    have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp1; omega
    obtain ⟨a, ha32, hap⟩ := exists_polyOfBits_eq 5 p fun k hk ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      have ha_cases : a = 0 ∨ a = 1 := by omega
      rcases ha_cases with rfl | rfl
      · rw [polyOfBits_zero] at hap; exact hp0 hap.symm
      · rw [polyOfBits_one (by omega)] at hap
        rw [← hap, Polynomial.natDegree_one] at hp1
        omega
    have ha_lt : a < 2 ^ 9 := by omega
    have hap9 : polyOfBits 9 a = p := by
      rw [polyOfBits_eq_of_lt (show 5 ≤ 9 by omega) ha32, hap]
    have hrem_dvd : p ∣ polyOfBits 9 (polyRem 0x11d a) := by
      unfold polyRem
      have h1 := polyRemAux_dvd 10 0x11d a (by norm_num)
      rw [hap9, polyOfBits_khazad] at h1
      have hsub := dvd_sub hpdvd h1
      simpa using hsub
    have hdeg_p : p.natDegree = polyDeg a := by
      have hcoeff_log : p.coeff (polyDeg a) = 1 := by
        rw [← hap9, polyOfBits_coeff]
        have hlt9 : polyDeg a < 9 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr ha_lt
        have hbit : a.testBit (polyDeg a) = true := testBit_log_two (by omega)
        simp [hlt9, hbit]
      have hle : polyDeg a ≤ p.natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_log]; decide)
      have hge : p.natDegree ≤ polyDeg a := by
        by_contra hgt
        push Not at hgt
        have ha_pow : a < 2 ^ p.natDegree := by
          have h1 : a < 2 ^ (polyDeg a + 1) := Nat.lt_pow_succ_log_self (by omega) a
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
        have hbit0 : a.testBit p.natDegree = false := Nat.testBit_lt_two_pow ha_pow
        have h0 : p.coeff p.natDegree = 0 := by
          have hc := congr_arg (fun q : (ZMod 2)[X] ↦ q.coeff p.natDegree) hap9
          rw [← hc, polyOfBits_coeff, hbit0]
          simp
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0 h0
      omega
    have hrem_lt : polyRem 0x11d a < 2 ^ polyDeg a :=
      polyRemAux_lt 10 0x11d a (by norm_num) (by omega) (by
        have hlog : polyDeg 0x11d = 8 := by decide
        rw [hlog]; omega)
    have hrem_deg : (polyOfBits 9 (polyRem 0x11d a)).natDegree < p.natDegree := by
      have hd_pos : 1 ≤ polyDeg a := by omega
      have hle9 : polyDeg a ≤ 9 := by omega
      rw [polyOfBits_eq_of_lt hle9 hrem_lt, hdeg_p]
      exact polyOfBits_natDegree_lt (polyDeg a) (polyRem 0x11d a) hd_pos
    have hrem_poly0 : polyOfBits 9 (polyRem 0x11d a) = 0 := by
      by_contra hne0
      have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hne0
      omega
    have hrem0 : polyRem 0x11d a = 0 := by
      have hlt9 : polyRem 0x11d a < 2 ^ 9 :=
        lt_of_lt_of_le hrem_lt (Nat.pow_le_pow_right (by omega) (by omega))
      exact polyOfBits_inj hlt9 (by norm_num) (by rw [hrem_poly0, polyOfBits_zero])
    exact hcheck ⟨a - 2, by omega⟩ (by simpa [Nat.sub_add_cancel ha_ge2] using hrem0)

local instance instFactIrreducibleKhazad : Fact (Irreducible khazadPoly) :=
  ⟨irreducible_khazadPoly⟩

/-- Computable 256-element finite field `𝔽_{2^8} = 𝔽_2[x] / (x^8 + x^4 + x^3 + x^2 + 1)`. -/
@[ext]
structure GF256 where
  /-- Byte encoding `∑_{i=0}^7 b_i 2^i < 256` of a field element `∑_{i=0}^7 b_i x^i`. -/
  val : Fin 256

/-- Computable `DecidableEq` instance on `GF256`. -/
instance : DecidableEq GF256 := fun a b ↦
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun hab ↦ h (congr_arg GF256.val hab))

/-- Construct a `GF256` element from its byte integer representation modulo `256`. -/
@[expose]
def GF256.ofNat (n : ℕ) : GF256 :=
  ⟨Fin.ofNat 256 n⟩

/-- Doubling (`x * a` mod `x^8 + x^4 + x^3 + x^2 + 1`) on byte values `< 256`. -/
@[expose]
def GF256.xtimeNat (a : ℕ) : ℕ :=
  if 256 ≤ a <<< 1 then (a <<< 1) ^^^ 0x11d else a <<< 1

private lemma xtimeNat_lt {a : ℕ} (ha : a < 256) : GF256.xtimeNat a < 256 := by
  unfold GF256.xtimeNat
  split_ifs with hge
  · have hlt512 : a <<< 1 < 2 ^ 9 := by rw [Nat.shiftLeft_eq]; omega
    have hbit8 : (a <<< 1).testBit 8 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (a <<< 1) / 256 = 1 := by rw [Nat.shiftLeft_eq]; omega
      simp [hdiv]
    have hbit8_p : (0x11d : ℕ).testBit 8 = true := by decide
    have hlt9 : (a <<< 1) ^^^ 0x11d < 2 ^ 9 := Nat.xor_lt_two_pow hlt512 (by norm_num)
    by_contra hge256
    push Not at hge256
    have hbit_xor : ((a <<< 1) ^^^ 0x11d).testBit 8 = false := by
      rw [Nat.testBit_xor, hbit8, hbit8_p]; rfl
    have hbit_true : ((a <<< 1) ^^^ 0x11d).testBit 8 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((a <<< 1) ^^^ 0x11d) / 256 = 1 := by omega
      simp [hdiv]
    rw [hbit_true] at hbit_xor
    exact Bool.noConfusion hbit_xor
  · omega

/-- Bit-by-bit shift-and-XOR multiplication helper in `GF256`. -/
@[expose]
def GF256.mulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
      if b.testBit 0 then GF256.mulAux k (GF256.xtimeNat a) (b >>> 1) ^^^ a
      else GF256.mulAux k (GF256.xtimeNat a) (b >>> 1)

/-- Base case of `GF256.mulAux`. -/
theorem GF256.mulAux_zero (a b : ℕ) : GF256.mulAux 0 a b = 0 := by
  rfl

/-- Recursive step of `GF256.mulAux`. -/
theorem GF256.mulAux_succ (k a b : ℕ) :
    GF256.mulAux (k + 1) a b =
      if b.testBit 0 then GF256.mulAux k (GF256.xtimeNat a) (b >>> 1) ^^^ a
      else GF256.mulAux k (GF256.xtimeNat a) (b >>> 1) := by
  rfl

/-- `GF256.mulAux` preserves byte bounds `< 256`. -/
theorem GF256.mulAux_lt (k a b : ℕ) (ha : a < 256) : GF256.mulAux k a b < 256 := by
  induction k generalizing a b with
  | zero => simp [GF256.mulAux]
  | succ k ih =>
    unfold GF256.mulAux
    have hrest := ih (GF256.xtimeNat a) (b >>> 1) (xtimeNat_lt ha)
    split_ifs
    · exact Nat.xor_lt_two_pow (n := 8) hrest ha
    · exact hrest

/-- Bitwise XOR addition in `GF256`. -/
@[expose]
def GF256.add (x y : GF256) : GF256 :=
  ⟨⟨x.val.1 ^^^ y.val.1, Nat.xor_lt_two_pow (n := 8) x.val.2 y.val.2⟩⟩

/-- Field multiplication in `GF256` modulo `x^8 + x^4 + x^3 + x^2 + 1`. -/
@[expose]
def GF256.mul (x y : GF256) : GF256 :=
  ⟨⟨GF256.mulAux 8 x.val.1 y.val.1, GF256.mulAux_lt 8 x.val.1 y.val.1 x.val.2⟩⟩

/-- Multiplicative inverse in `GF256` via `x ↦ x^254` (sending `0 ↦ 0`). -/
@[expose]
def GF256.inv (x : GF256) : GF256 :=
  let x2 := GF256.mul x x
  let x4 := GF256.mul x2 x2
  let x8 := GF256.mul x4 x4
  let x16 := GF256.mul x8 x8
  let x32 := GF256.mul x16 x16
  let x64 := GF256.mul x32 x32
  let x128 := GF256.mul x64 x64
  GF256.mul x2
    (GF256.mul x4 (GF256.mul x8 (GF256.mul x16 (GF256.mul x32 (GF256.mul x64 x128)))))

private noncomputable def gf256ToAdjoin (x : GF256) : AdjoinRoot khazadPoly :=
  AdjoinRoot.mk khazadPoly (polyOfBits 8 x.val.1)

private lemma gf256ToAdjoin_xtime {a : ℕ} (ha : a < 256) :
    AdjoinRoot.mk khazadPoly (polyOfBits 8 (GF256.xtimeNat a)) =
      AdjoinRoot.root khazadPoly * AdjoinRoot.mk khazadPoly (polyOfBits 8 a) := by
  unfold GF256.xtimeNat
  split_ifs with hge
  · have hlt256 : (a <<< 1) ^^^ 0x11d < 2 ^ 8 := by
      have := xtimeNat_lt ha
      unfold GF256.xtimeNat at this
      simpa [hge] using this
    rw [← polyOfBits_eq_of_lt (show 8 ≤ 9 by omega) hlt256,
      polyOfBits_xor, polyOfBits_khazad, polyOfBits_shiftLeft_one 8 a,
      map_add, AdjoinRoot.mk_self, add_zero, map_mul, AdjoinRoot.mk_X]
  · have hlt256 : a <<< 1 < 2 ^ 8 := by omega
    rw [← polyOfBits_eq_of_lt (show 8 ≤ 9 by omega) hlt256,
      polyOfBits_shiftLeft_one 8 a, map_mul, AdjoinRoot.mk_X]

private lemma gf256ToAdjoin_mulAux (k a b : ℕ) (ha : a < 256) :
    AdjoinRoot.mk khazadPoly (polyOfBits 8 (GF256.mulAux k a b)) =
      AdjoinRoot.mk khazadPoly (polyOfBits 8 a) *
        AdjoinRoot.mk khazadPoly (polyOfBits k b) := by
  induction k generalizing a b with
  | zero =>
    have h0 : polyOfBits 0 b = 0 := by unfold polyOfBits; simp
    rw [GF256.mulAux, polyOfBits_zero, h0, map_zero, mul_zero]
  | succ k ih =>
    unfold GF256.mulAux
    rw [polyOfBits_succ_eq k b]
    have hih := ih (GF256.xtimeNat a) (b >>> 1) (xtimeNat_lt ha)
    rw [gf256ToAdjoin_xtime ha] at hih
    split_ifs with hb
    · rw [polyOfBits_xor, map_add, hih]
      simp only [map_add, map_one, map_mul, AdjoinRoot.mk_X]
      ring
    · rw [hih]
      simp only [zero_add, map_mul, AdjoinRoot.mk_X]
      ring

private lemma gf256ToAdjoin_zero : gf256ToAdjoin (GF256.ofNat 0) = 0 := by
  unfold gf256ToAdjoin GF256.ofNat
  simp [polyOfBits_zero]

private lemma gf256ToAdjoin_one : gf256ToAdjoin (GF256.ofNat 1) = 1 := by
  unfold gf256ToAdjoin GF256.ofNat
  simp [polyOfBits_one]

private lemma gf256ToAdjoin_add (x y : GF256) :
    gf256ToAdjoin (GF256.add x y) = gf256ToAdjoin x + gf256ToAdjoin y := by
  unfold gf256ToAdjoin GF256.add
  simp [polyOfBits_xor]

private lemma gf256ToAdjoin_mul (x y : GF256) :
    gf256ToAdjoin (GF256.mul x y) = gf256ToAdjoin x * gf256ToAdjoin y := by
  unfold gf256ToAdjoin GF256.mul
  exact gf256ToAdjoin_mulAux 8 x.val.1 y.val.1 x.val.2

private lemma gf256ToAdjoin_bijective : Function.Bijective gf256ToAdjoin := by
  constructor
  · intro x y h
    rw [gf256ToAdjoin, gf256ToAdjoin, AdjoinRoot.mk_eq_mk] at h
    have hsub_deg : (polyOfBits 8 x.val.1 - polyOfBits 8 y.val.1).natDegree < 8 := by
      have h1 := polyOfBits_natDegree_lt 8 x.val.1 (by omega)
      have h2 := polyOfBits_natDegree_lt 8 y.val.1 (by omega)
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
    have hsub0 : polyOfBits 8 x.val.1 - polyOfBits 8 y.val.1 = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd h hne
      rw [khazadPoly_natDegree] at hle
      omega
    have heq := sub_eq_zero.mp hsub0
    exact GF256.ext (Fin.ext (polyOfBits_inj x.val.2 y.val.2 heq))
  · intro z
    let r := AdjoinRoot.modByMonicHom khazadPoly_monic z
    have hr_deg : ∀ k, 8 ≤ k → r.coeff k = 0 := by
      intro k hk
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
      change (AdjoinRoot.modByMonicHom khazadPoly_monic (AdjoinRoot.mk khazadPoly f)).coeff k = 0
      rw [AdjoinRoot.modByMonicHom_mk]
      by_cases h0 : f %ₘ khazadPoly = 0
      · simp [h0]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hlt := Polynomial.degree_modByMonic_lt f khazadPoly_monic
        rw [Polynomial.degree_eq_natDegree h0,
          Polynomial.degree_eq_natDegree khazadPoly_monic.ne_zero, khazadPoly_natDegree] at hlt
        have hnat : (f %ₘ khazadPoly).natDegree < 8 := WithBot.coe_lt_coe.mp hlt
        omega
    obtain ⟨m, hm, hmp⟩ := exists_polyOfBits_eq 8 r hr_deg
    refine ⟨⟨⟨m, hm⟩⟩, ?_⟩
    unfold gf256ToAdjoin
    rw [hmp]
    exact AdjoinRoot.mk_leftInverse khazadPoly_monic z

/-- `Fintype` instance on `GF256` with cardinality `256`. -/
instance : Fintype GF256 :=
  Fintype.ofEquiv (Fin 256) ⟨GF256.mk, GF256.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `GF256` has exactly `256 = 2^8` elements. -/
theorem card_gf256 : Fintype.card GF256 = 256 := by
  rw [Fintype.card_of_bijective (f := GF256.val) ⟨fun _ _ h ↦ GF256.ext h, fun i ↦ ⟨⟨i⟩, rfl⟩⟩]
  simp

private lemma gf256ToAdjoin_inv (x : GF256) :
    gf256ToAdjoin (GF256.inv x) = (gf256ToAdjoin x)⁻¹ := by
  have hpow : ∀ y : GF256, gf256ToAdjoin (GF256.inv y) = (gf256ToAdjoin y) ^ 254 := by
    intro y
    unfold GF256.inv
    simp only [gf256ToAdjoin_mul]
    ring
  rw [hpow]
  by_cases hx : x = GF256.ofNat 0
  · subst hx
    rw [gf256ToAdjoin_zero, zero_pow (by omega), _root_.inv_zero]
  · have hz0 : gf256ToAdjoin x ≠ 0 := by
      intro h0
      apply hx
      exact gf256ToAdjoin_bijective.1 (h0.trans gf256ToAdjoin_zero.symm)
    let _ : Fintype (AdjoinRoot khazadPoly) :=
      Fintype.ofBijective gf256ToAdjoin gf256ToAdjoin_bijective
    have hfermat : (gf256ToAdjoin x) ^ 255 = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one (gf256ToAdjoin x) hz0
      have hc : Fintype.card (AdjoinRoot khazadPoly) = 256 := by
        rw [← Fintype.card_of_bijective gf256ToAdjoin_bijective, card_gf256]
      simpa [hc] using h
    have hmul : gf256ToAdjoin x * (gf256ToAdjoin x) ^ 254 = 1 := by
      calc gf256ToAdjoin x * (gf256ToAdjoin x) ^ 254
          = (gf256ToAdjoin x) ^ 255 := by ring
        _ = 1 := hfermat
    exact eq_inv_of_mul_eq_one_right hmul

/-- Computable `CommRing` instance on `GF256`, pulled back from `AdjoinRoot khazadPoly`. -/
instance : CommRing GF256 where
  zero := GF256.ofNat 0
  one := GF256.ofNat 1
  add := GF256.add
  mul := GF256.mul
  neg := id
  sub := GF256.add
  nsmul n x := if n % 2 = 0 then GF256.ofNat 0 else x
  zsmul n x := if n % 2 = 0 then GF256.ofNat 0 else x
  nsmul_zero x := by
    change (if 0 % 2 = 0 then GF256.ofNat 0 else x) = GF256.ofNat 0
    simp
  nsmul_succ n x := by
    change (if (n + 1) % 2 = 0 then GF256.ofNat 0 else x) =
      GF256.add (if n % 2 = 0 then GF256.ofNat 0 else x) x
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ↓reduceIte]
      apply gf256ToAdjoin_bijective.1
      simp [gf256ToAdjoin_add, gf256ToAdjoin_zero]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte]
      apply GF256.ext
      ext
      change 0 = x.val.1 ^^^ x.val.1
      simp
  zsmul_zero' x := by
    change (if (0 : ℤ) % 2 = 0 then GF256.ofNat 0 else x) = GF256.ofNat 0
    simp
  zsmul_succ' n x := by
    change (if ((n + 1 : ℕ) : ℤ) % 2 = 0 then GF256.ofNat 0 else x) =
      GF256.add (if (n : ℤ) % 2 = 0 then GF256.ofNat 0 else x) x
    by_cases h : (n : ℤ) % 2 = 0
    · have h1 : ((n + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
      simp only [h, h1, ↓reduceIte]
      apply gf256ToAdjoin_bijective.1
      simp [gf256ToAdjoin_add, gf256ToAdjoin_zero]
    · have h1 : ((n + 1 : ℕ) : ℤ) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte]
      apply GF256.ext
      ext
      change 0 = x.val.1 ^^^ x.val.1
      simp
  zsmul_neg' n x := by
    change (if Int.negSucc n % 2 = 0 then GF256.ofNat 0 else x) =
      id (if ((n + 1 : ℕ) : ℤ) % 2 = 0 then GF256.ofNat 0 else x)
    have hmod : Int.negSucc n % 2 = 0 ↔ ((n + 1 : ℕ) : ℤ) % 2 = 0 := by omega
    by_cases h : ((n + 1 : ℕ) : ℤ) % 2 = 0
    · have h' : Int.negSucc n % 2 = 0 := hmod.mpr h
      simp only [h, h', ↓reduceIte, id_eq]
    · have h' : Int.negSucc n % 2 ≠ 0 := mt hmod.mp h
      simp only [h, h', ↓reduceIte, id_eq]
  add_assoc a b c := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.add (GF256.add a b) c) =
      gf256ToAdjoin (GF256.add a (GF256.add b c))
    simp only [gf256ToAdjoin_add]
    ring
  zero_add a := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.add (GF256.ofNat 0) a) = gf256ToAdjoin a
    simp [gf256ToAdjoin_add, gf256ToAdjoin_zero]
  add_zero a := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.add a (GF256.ofNat 0)) = gf256ToAdjoin a
    simp [gf256ToAdjoin_add, gf256ToAdjoin_zero]
  add_comm a b := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.add a b) = gf256ToAdjoin (GF256.add b a)
    simp only [gf256ToAdjoin_add]
    ring
  neg_add_cancel a := by
    apply GF256.ext
    ext
    change a.val.1 ^^^ a.val.1 = 0
    simp
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul (GF256.mul a b) c) =
      gf256ToAdjoin (GF256.mul a (GF256.mul b c))
    simp only [gf256ToAdjoin_mul]
    ring
  one_mul a := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul (GF256.ofNat 1) a) = gf256ToAdjoin a
    simp [gf256ToAdjoin_mul, gf256ToAdjoin_one]
  mul_one a := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul a (GF256.ofNat 1)) = gf256ToAdjoin a
    simp [gf256ToAdjoin_mul, gf256ToAdjoin_one]
  left_distrib a b c := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul a (GF256.add b c)) =
      gf256ToAdjoin (GF256.add (GF256.mul a b) (GF256.mul a c))
    simp only [gf256ToAdjoin_mul, gf256ToAdjoin_add]
    ring
  right_distrib a b c := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul (GF256.add a b) c) =
      gf256ToAdjoin (GF256.add (GF256.mul a c) (GF256.mul b c))
    simp only [gf256ToAdjoin_mul, gf256ToAdjoin_add]
    ring
  zero_mul a := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul (GF256.ofNat 0) a) = gf256ToAdjoin (GF256.ofNat 0)
    simp [gf256ToAdjoin_mul, gf256ToAdjoin_zero]
  mul_zero a := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul a (GF256.ofNat 0)) = gf256ToAdjoin (GF256.ofNat 0)
    simp [gf256ToAdjoin_mul, gf256ToAdjoin_zero]
  mul_comm a b := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.mul a b) = gf256ToAdjoin (GF256.mul b a)
    simp only [gf256ToAdjoin_mul]
    ring

/-- Computable `Field` instance on `GF256`. -/
instance : Field GF256 where
  inv := GF256.inv
  exists_pair_ne := ⟨GF256.ofNat 0, GF256.ofNat 1, by decide⟩
  mul_inv_cancel a ha := by
    apply gf256ToAdjoin_bijective.1
    have ha' : gf256ToAdjoin a ≠ 0 := by
      intro h0
      apply ha
      exact gf256ToAdjoin_bijective.1 (h0.trans gf256ToAdjoin_zero.symm)
    change gf256ToAdjoin (GF256.mul a (GF256.inv a)) = gf256ToAdjoin (GF256.ofNat 1)
    rw [gf256ToAdjoin_mul, gf256ToAdjoin_inv, gf256ToAdjoin_one, mul_inv_cancel₀ ha']
  inv_zero := by
    apply gf256ToAdjoin_bijective.1
    change gf256ToAdjoin (GF256.inv (GF256.ofNat 0)) = gf256ToAdjoin (GF256.ofNat 0)
    rw [gf256ToAdjoin_inv, gf256ToAdjoin_zero, _root_.inv_zero]
  nnqsmul := _
  qsmul := _

/-- `GF256` has characteristic `2`. -/
instance : CharP GF256 2 := by
  refine ⟨fun n ↦ ?_⟩
  have h2 : (2 : GF256) = 0 := by decide
  constructor
  · intro hn
    by_contra hodd
    have hdiv : n = 2 * (n / 2) + 1 := by omega
    have h1 : (n : GF256) = 1 := by
      conv_lhs => rw [hdiv]
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [h1] at hn
    exact one_ne_zero hn
  · rintro ⟨k, rfl⟩
    push_cast
    rw [h2, zero_mul]

/-- Explicit ring isomorphism `GF256 ≃+* AdjoinRoot (X^8 + X^4 + X^3 + X^2 + 1)`, certifying that
`GF256` is the exact finite field `𝔽_{2^8}` specified in Examples 1 and 2. -/
noncomputable def gf256RingEquivAdjoinRoot : GF256 ≃+* AdjoinRoot khazadPoly :=
  RingEquiv.ofBijective
    ({ toFun := gf256ToAdjoin
       map_one' := gf256ToAdjoin_one
       map_mul' := gf256ToAdjoin_mul
       map_zero' := gf256ToAdjoin_zero
       map_add' := gf256ToAdjoin_add } : GF256 →+* AdjoinRoot khazadPoly)
    gf256ToAdjoin_bijective

end GF256Field

section ExampleOneKhazad

/-- First row `[01_x, 03_x, 04_x, 05_x, 06_x, 08_x, 0B_x, 07_x]` of the Khazad `8 × 8` involutory
MDS Hadamard matrix (`branch_no_exm`, `main.tex:391-400`). -/
@[expose]
def khazadRow (j : Fin 8) : GF256 :=
  match j with
  | 0 => GF256.ofNat 0x01
  | 1 => GF256.ofNat 0x03
  | 2 => GF256.ofNat 0x04
  | 3 => GF256.ofNat 0x05
  | 4 => GF256.ofNat 0x06
  | 5 => GF256.ofNat 0x08
  | 6 => GF256.ofNat 0x0B
  | 7 => GF256.ofNat 0x07

/-- The `8 × 8` Khazad involutory MDS Hadamard matrix over `GF256` from Example 1
(`branch_no_exm`, `main.tex:391-400`). -/
@[expose]
def khazadMatrix : Matrix (Fin 8) (Fin 8) GF256 :=
  Matrix.of fun i j ↦ khazadRow ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow (n := 3) i.2 j.2⟩

/-- Entrywise formula for `khazadMatrix`. -/
theorem khazadMatrix_apply (i j : Fin 8) :
    khazadMatrix i j = khazadRow ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow (n := 3) i.2 j.2⟩ := by
  rfl

/-- `khazadMatrix` is a `2^3 × 2^3` recursive block Hadamard matrix (`IsBlockHadamard`). -/
theorem isBlockHadamard_khazadMatrix :
    IsBlockHadamard (m := 3) (khazadMatrix : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) GF256) := by
  let a00 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x01
  let a01 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x03
  let a02 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x04
  let a03 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x05
  let a04 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x06
  let a05 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x08
  let a06 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x0B
  let a07 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) GF256 := Matrix.of fun _ _ ↦ GF256.ofNat 0x07
  let b0 := blockHadamardStep a00 a01
  let b1 := blockHadamardStep a02 a03
  let b2 := blockHadamardStep a04 a05
  let b3 := blockHadamardStep a06 a07
  let c0 := blockHadamardStep b0 b1
  let c1 := blockHadamardStep b2 b3
  have heq : (khazadMatrix : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) GF256) =
      blockHadamardStep c0 c1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c0, c1, b0, b1, b2, b3, a00, a01, a02, a03, a04, a05, a06, a07,
        blockHadamardStep_apply, khazadMatrix, khazadRow]
  rw [heq]
  exact .step (.step (.step (.base _) (.base _)) (.step (.base _) (.base _)))
    (.step (.step (.base _) (.base _)) (.step (.base _) (.base _)))

/-- The first-row sum of `khazadMatrix` in `GF256` equals `1`. -/
theorem firstRowSum_khazadMatrix :
    firstRowSum (m := 3) (khazadMatrix : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) GF256) = 1 := by
  rw [firstRowSum_eq]
  decide

/-- `khazadMatrix` is involutory (`M^2 = I`), hence invertible with `M⁻¹ = M` (`main.tex:403`). -/
theorem isInvolutory_khazadMatrix : IsInvolutory khazadMatrix :=
  isBlockHadamard_khazadMatrix.isInvolutory_of_firstRowSum_eq_one firstRowSum_khazadMatrix

/-- `khazadMatrix` is invertible over `GF256`. -/
theorem isUnit_khazadMatrix : IsUnit khazadMatrix :=
  isInvolutory_khazadMatrix.isUnit

/-- `khazadMatrix⁻¹ = khazadMatrix` (`main.tex:403`). -/
theorem khazadMatrix_inv_eq_self : khazadMatrix⁻¹ = khazadMatrix :=
  isInvolutory_khazadMatrix.inv_eq

/-- Exact representative-set cardinalities `|S_1|, |S_2|, |S_3|, |S_4|` for `n = 8, q = 2^8`
stated in Example 1 (`main.tex:405`). -/
theorem khazad_repFinset_cards :
    (repFinset 8 GF256 1).card = 8 ∧
    (repFinset 8 GF256 2).card = 28 * (2 ^ 8 - 1) ∧
    (repFinset 8 GF256 3).card = 56 * (2 ^ 8 - 1) ^ 2 ∧
    (repFinset 8 GF256 4).card = 70 * (2 ^ 8 - 1) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [card_repFinset (by omega), card_gf256] <;>
    decide

end ExampleOneKhazad

section ExampleTwo

/-- Entry lookup for the `8 × 8` matrix in Example 2 (`main.tex:428-437`). -/
@[expose]
def ex2Entry (i j : Fin 8) : GF256 :=
  match i, j with
  | 0, 0 => GF256.ofNat 0x01 | 0, 1 => GF256.ofNat 0x02 | 0, 2 => GF256.ofNat 0x03
  | 0, 3 => GF256.ofNat 0x04 | 0, 4 => GF256.ofNat 0x01 | 0, 5 => GF256.ofNat 0x02
  | 0, 6 => GF256.ofNat 0x03 | 0, 7 => GF256.ofNat 0x07
  | 1, 0 => GF256.ofNat 0x02 | 1, 1 => GF256.ofNat 0x01 | 1, 2 => GF256.ofNat 0x04
  | 1, 3 => GF256.ofNat 0x03 | 1, 4 => GF256.ofNat 0x02 | 1, 5 => GF256.ofNat 0x01
  | 1, 6 => GF256.ofNat 0x07 | 1, 7 => GF256.ofNat 0x03
  | 2, 0 => GF256.ofNat 0x03 | 2, 1 => GF256.ofNat 0x04 | 2, 2 => GF256.ofNat 0x01
  | 2, 3 => GF256.ofNat 0x02 | 2, 4 => GF256.ofNat 0x03 | 2, 5 => GF256.ofNat 0x07
  | 2, 6 => GF256.ofNat 0x01 | 2, 7 => GF256.ofNat 0x02
  | 3, 0 => GF256.ofNat 0x04 | 3, 1 => GF256.ofNat 0x03 | 3, 2 => GF256.ofNat 0x02
  | 3, 3 => GF256.ofNat 0x01 | 3, 4 => GF256.ofNat 0x07 | 3, 5 => GF256.ofNat 0x03
  | 3, 6 => GF256.ofNat 0x02 | 3, 7 => GF256.ofNat 0x01
  | 4, 0 => GF256.ofNat 0x01 | 4, 1 => GF256.ofNat 0x02 | 4, 2 => GF256.ofNat 0x03
  | 4, 3 => GF256.ofNat 0x07 | 4, 4 => GF256.ofNat 0x01 | 4, 5 => GF256.ofNat 0x02
  | 4, 6 => GF256.ofNat 0x03 | 4, 7 => GF256.ofNat 0x04
  | 5, 0 => GF256.ofNat 0x02 | 5, 1 => GF256.ofNat 0x01 | 5, 2 => GF256.ofNat 0x07
  | 5, 3 => GF256.ofNat 0x03 | 5, 4 => GF256.ofNat 0x02 | 5, 5 => GF256.ofNat 0x01
  | 5, 6 => GF256.ofNat 0x04 | 5, 7 => GF256.ofNat 0x03
  | 6, 0 => GF256.ofNat 0x03 | 6, 1 => GF256.ofNat 0x07 | 6, 2 => GF256.ofNat 0x01
  | 6, 3 => GF256.ofNat 0x02 | 6, 4 => GF256.ofNat 0x03 | 6, 5 => GF256.ofNat 0x04
  | 6, 6 => GF256.ofNat 0x01 | 6, 7 => GF256.ofNat 0x02
  | 7, 0 => GF256.ofNat 0x07 | 7, 1 => GF256.ofNat 0x03 | 7, 2 => GF256.ofNat 0x02
  | 7, 3 => GF256.ofNat 0x01 | 7, 4 => GF256.ofNat 0x07 | 7, 5 => GF256.ofNat 0x03
  | 7, 6 => GF256.ofNat 0x02 | 7, 7 => GF256.ofNat 0x01

/-- Entry lookup for the inverse matrix `M⁻¹` in Example 2 (`main.tex:444-453`). -/
@[expose]
def ex2InvEntry (i j : Fin 8) : GF256 :=
  match i, j with
  | 0, 0 => GF256.ofNat 0x00 | 0, 1 => GF256.ofNat 0x00 | 0, 2 => GF256.ofNat 0x00
  | 0, 3 => GF256.ofNat 0xf4 | 0, 4 => GF256.ofNat 0x00 | 0, 5 => GF256.ofNat 0x00
  | 0, 6 => GF256.ofNat 0x00 | 0, 7 => GF256.ofNat 0xf4
  | 1, 0 => GF256.ofNat 0xce | 1, 1 => GF256.ofNat 0x80 | 1, 2 => GF256.ofNat 0x1c
  | 1, 3 => GF256.ofNat 0x00 | 1, 4 => GF256.ofNat 0xce | 1, 5 => GF256.ofNat 0x80
  | 1, 6 => GF256.ofNat 0xe8 | 1, 7 => GF256.ofNat 0xba
  | 2, 0 => GF256.ofNat 0xe9 | 2, 1 => GF256.ofNat 0x9c | 2, 2 => GF256.ofNat 0x80
  | 2, 3 => GF256.ofNat 0x00 | 2, 4 => GF256.ofNat 0xe9 | 2, 5 => GF256.ofNat 0x68
  | 2, 6 => GF256.ofNat 0x80 | 2, 7 => GF256.ofNat 0x27
  | 3, 0 => GF256.ofNat 0x26 | 3, 1 => GF256.ofNat 0xe9 | 3, 2 => GF256.ofNat 0xce
  | 3, 3 => GF256.ofNat 0x00 | 3, 4 => GF256.ofNat 0xd2 | 3, 5 => GF256.ofNat 0xe9
  | 3, 6 => GF256.ofNat 0xce | 3, 7 => GF256.ofNat 0x9d
  | 4, 0 => GF256.ofNat 0x9d | 4, 1 => GF256.ofNat 0x27 | 4, 2 => GF256.ofNat 0xba
  | 4, 3 => GF256.ofNat 0xf4 | 4, 4 => GF256.ofNat 0x9d | 4, 5 => GF256.ofNat 0x27
  | 4, 6 => GF256.ofNat 0xba | 4, 7 => GF256.ofNat 0x4e
  | 5, 0 => GF256.ofNat 0xce | 5, 1 => GF256.ofNat 0x80 | 5, 2 => GF256.ofNat 0xe8
  | 5, 3 => GF256.ofNat 0x00 | 5, 4 => GF256.ofNat 0xce | 5, 5 => GF256.ofNat 0x80
  | 5, 6 => GF256.ofNat 0x1c | 5, 7 => GF256.ofNat 0xba
  | 6, 0 => GF256.ofNat 0xe9 | 6, 1 => GF256.ofNat 0x68 | 6, 2 => GF256.ofNat 0x80
  | 6, 3 => GF256.ofNat 0x00 | 6, 4 => GF256.ofNat 0xe9 | 6, 5 => GF256.ofNat 0x9c
  | 6, 6 => GF256.ofNat 0x80 | 6, 7 => GF256.ofNat 0x27
  | 7, 0 => GF256.ofNat 0xd2 | 7, 1 => GF256.ofNat 0xe9 | 7, 2 => GF256.ofNat 0xce
  | 7, 3 => GF256.ofNat 0x00 | 7, 4 => GF256.ofNat 0x26 | 7, 5 => GF256.ofNat 0xe9
  | 7, 6 => GF256.ofNat 0xce | 7, 7 => GF256.ofNat 0x9d

/-- The `8 × 8` matrix over `GF256` from Example 2 (`main.tex:428-437`). -/
@[expose]
def ex2Matrix : Matrix (Fin 8) (Fin 8) GF256 :=
  Matrix.of ex2Entry

/-- The inverse matrix `M⁻¹` over `GF256` from Example 2 (`main.tex:444-453`). -/
@[expose]
def ex2MatrixInv : Matrix (Fin 8) (Fin 8) GF256 :=
  Matrix.of ex2InvEntry

/-- Exact matrix inverse verification `ex2Matrix * ex2MatrixInv = 1` (`main.tex:442-454`). -/
theorem ex2Matrix_mul_ex2MatrixInv : ex2Matrix * ex2MatrixInv = 1 := by
  decide

/-- `ex2Matrix` is invertible over `GF256`. -/
theorem isUnit_ex2Matrix : IsUnit ex2Matrix :=
  (Matrix.isUnit_iff_isUnit_det ex2Matrix).mpr
    (Matrix.isUnit_det_of_right_inverse ex2Matrix_mul_ex2MatrixInv)

/-- `ex2Matrix⁻¹ = ex2MatrixInv`. -/
theorem ex2Matrix_inv_eq : ex2Matrix⁻¹ = ex2MatrixInv := by
  have hdet : IsUnit ex2Matrix.det := (Matrix.isUnit_iff_isUnit_det ex2Matrix).mp isUnit_ex2Matrix
  exact Matrix.right_inv_eq_right_inv (Matrix.mul_nonsing_inv ex2Matrix hdet)
    ex2Matrix_mul_ex2MatrixInv

/-- Example 2 (`main.tex:456`): the minimum of `min (h(M, x)) (h(M⁻¹, x))` over `S_1` equals `3`,
witnessed by `e_3 ∈ S_1` (for which `w_h(M⁻¹ e_3) = 2`). -/
theorem ex2_min_S1 :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 1,
      min (weightSum ex2Matrix x) (weightSum ex2Matrix⁻¹ x) = d } = 3 := by
  rw [ex2Matrix_inv_eq]
  let e3 : Fin 8 → GF256 := Pi.single (3 : Fin 8) 1
  have he3 : e3 ∈ repSet 8 GF256 1 := by
    rw [mem_repSet_iff]
    refine ⟨by decide, 3, by decide, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [e3]
  have hwe3 : min (weightSum ex2Matrix e3) (weightSum ex2MatrixInv e3) = 3 := by
    rw [weightSum_eq, weightSum_eq]
    decide
  apply le_antisymm
  · exact Nat.sInf_le ⟨e3, he3, hwe3⟩
  · apply le_csInf
    · exact ⟨3, e3, he3, hwe3⟩
    rintro d ⟨x, hx, rfl⟩
    rw [mem_repSet_iff] at hx
    obtain ⟨hx1, i, hxi, _⟩ := hx
    have hxe : x = Pi.single i (1 : GF256) := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [hxi]
      · have hne0 : x j = 0 := by
          by_contra hxj
          have hcard : 2 ≤ hammingNorm x := by
            have hsub : ({i, j} : Finset (Fin 8)) ⊆ Finset.univ.filter (fun k ↦ x k ≠ 0) := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases hk with rfl | rfl
              · rw [hxi]; exact one_ne_zero
              · exact hxj
            have h2 : ({i, j} : Finset (Fin 8)).card = 2 := Finset.card_pair (Ne.symm hij)
            have hle := Finset.card_le_card hsub
            change 2 ≤ (Finset.univ.filter (fun k ↦ x k ≠ 0)).card
            omega
          omega
        simp [hij, hne0]
    rw [hxe, weightSum_eq, weightSum_eq]
    have hcol : ∀ k : Fin 8,
        3 ≤ min (hammingNorm (Pi.single k (1 : GF256) : Fin 8 → GF256) +
            hammingNorm (ex2Matrix *ᵥ Pi.single k 1))
          (hammingNorm (Pi.single k (1 : GF256) : Fin 8 → GF256) +
            hammingNorm (ex2MatrixInv *ᵥ Pi.single k 1)) := by
      decide
    exact hcol i

/-- Example 2 (`main.tex:458`): the minimum of `min (h(M, x)) (h(M⁻¹, x))` over `S_2` equals `3`,
witnessed by `e_0 + e_4 ∈ S_2` (for which `M (e_0 + e_4)` has weight `1`). -/
theorem ex2_min_S2 :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 2,
      min (weightSum ex2Matrix x) (weightSum ex2Matrix⁻¹ x) = d } = 3 := by
  let z0 : Fin 8 → GF256 := fun i ↦ if i = 0 ∨ i = 4 then 1 else 0
  have hz0 : z0 ∈ repSet 8 GF256 2 := by
    rw [mem_repSet_iff]
    refine ⟨by decide, 0, by decide, ?_⟩
    intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  have hwz0 : min (weightSum ex2Matrix z0) (weightSum ex2Matrix⁻¹ z0) = 3 := by
    rw [ex2Matrix_inv_eq, weightSum_eq, weightSum_eq]
    decide
  apply le_antisymm
  · exact Nat.sInf_le ⟨z0, hz0, hwz0⟩
  · apply le_csInf
    · exact ⟨3, z0, hz0, hwz0⟩
    rintro d ⟨x, hx, rfl⟩
    exact filtering_step_sound isUnit_ex2Matrix (by omega) (by omega) hx

/-- Example 2 (`main.tex:458`): the differential branch number of `ex2Matrix` is `3`. -/
theorem diffBranchNumber_ex2Matrix : diffBranchNumber ex2Matrix = 3 := by
  apply le_antisymm
  · let z0 : Fin 8 → GF256 := fun i ↦ if i = 0 ∨ i = 4 then 1 else 0
    have hz0 : z0 ≠ 0 := by decide
    have hw : weightSum ex2Matrix z0 = 3 := by
      rw [weightSum_eq]
      decide
    exact (diffBranchNumber_le hz0).trans hw.le
  · rw [diffBranchNumber_eq_sInf_repSet (by omega) isUnit_ex2Matrix]
    apply le_csInf
    · let e0 : Fin 8 → GF256 := Pi.single (0 : Fin 8) 1
      have he0 : e0 ∈ repSet 8 GF256 1 := by
        rw [mem_repSet_iff]
        exact ⟨by decide, 0, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      exact ⟨min (weightSum ex2Matrix e0) (weightSum ex2Matrix⁻¹ e0), 1, le_rfl, by omega,
        e0, he0, rfl⟩
    · rintro d ⟨k, hk1, _, x, hx, rfl⟩
      by_cases hk2 : 2 ≤ k
      · exact filtering_step_sound isUnit_ex2Matrix hk1 hk2 hx
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        have hmem : min (weightSum ex2Matrix x) (weightSum ex2Matrix⁻¹ x) ∈
            { d : ℕ | ∃ y ∈ repSet 8 GF256 1,
              min (weightSum ex2Matrix y) (weightSum ex2Matrix⁻¹ y) = d } :=
          ⟨x, hx, rfl⟩
        have hle := Nat.sInf_le hmem
        rw [ex2_min_S1] at hle
        exact hle

/-- Example 2: Algorithm 1 (`getBranchNumber`) returns `3` on `ex2Matrix`. -/
theorem getBranchNumber_ex2Matrix : getBranchNumber ex2Matrix = 3 := by
  rw [getBranchNumber_eq_diffBranchNumber (by omega) isUnit_ex2Matrix, diffBranchNumber_ex2Matrix]

end ExampleTwo

section NonInvolutoryHadamardWitness

/-- A concrete non-involutory, non-singular `2 × 2` characteristic-2 block Hadamard matrix
`[[01_x, 02_x], [02_x, 01_x]]` over `GF256`, witnessing Subsection 4.1 (`IsBlockHadamard` with
`firstRowSum = 03_x ≠ 1` and `M^2 = 05_x • I ≠ I`). -/
@[expose]
def hadamardNonInvolWitness : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) GF256 :=
  blockHadamardStep
    (Matrix.of fun _ _ : Fin (2 ^ 0) ↦ GF256.ofNat 0x01)
    (Matrix.of fun _ _ : Fin (2 ^ 0) ↦ GF256.ofNat 0x02)

/-- `hadamardNonInvolWitness` is a `2 × 2` block Hadamard matrix. -/
theorem isBlockHadamard_hadamardNonInvolWitness : IsBlockHadamard hadamardNonInvolWitness :=
  IsBlockHadamard.step (IsBlockHadamard.base _) (IsBlockHadamard.base _)

/-- The first-row sum of `hadamardNonInvolWitness` is `03_x ≠ 1`. -/
theorem firstRowSum_hadamardNonInvolWitness :
    firstRowSum hadamardNonInvolWitness = GF256.ofNat 0x03 := by
  rw [firstRowSum_eq]
  change ∑ j : Fin 2, hadamardNonInvolWitness ⟨0, by omega⟩ j = GF256.ofNat 0x03
  rw [Fin.sum_univ_two]
  have h0 : hadamardNonInvolWitness ⟨0, by omega⟩ (0 : Fin 2) = GF256.ofNat 0x01 := by
    unfold hadamardNonInvolWitness
    rw [blockHadamardStep_apply]
    simp
  have h1 : hadamardNonInvolWitness ⟨0, by omega⟩ (1 : Fin 2) = GF256.ofNat 0x02 := by
    unfold hadamardNonInvolWitness
    rw [blockHadamardStep_apply]
    simp
  rw [h0, h1]
  decide

/-- `hadamardNonInvolWitness` is non-singular (`M^2 = 05_x • I`). -/
theorem isUnit_hadamardNonInvolWitness : IsUnit hadamardNonInvolWitness := by
  have hsq := isBlockHadamard_hadamardNonInvolWitness.mul_self_eq_rowSum_sq_smul_one
  rw [firstRowSum_hadamardNonInvolWitness] at hsq
  have hne : (GF256.ofNat 0x03 : GF256) ^ 2 ≠ 0 := by decide
  have hrinv :
      hadamardNonInvolWitness * (((GF256.ofNat 0x03 : GF256) ^ 2)⁻¹ • hadamardNonInvolWitness) =
        1 := by
    rw [Matrix.mul_smul, hsq, smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hrinv)

/-- `hadamardNonInvolWitness` is genuinely non-involutory (`M * M ≠ 1`). -/
theorem not_isInvolutory_hadamardNonInvolWitness : ¬ IsInvolutory hadamardNonInvolWitness := by
  intro hinv
  have hsq := isBlockHadamard_hadamardNonInvolWitness.mul_self_eq_rowSum_sq_smul_one
  rw [hinv.mul_self, firstRowSum_hadamardNonInvolWitness] at hsq
  have h00 := congr_fun (congr_fun hsq 0) 0
  have hne : (1 : GF256) ≠ (GF256.ofNat 0x03 : GF256) ^ 2 := by decide
  exact hne (by simpa using h00)

/-- The single-multiplication Algorithm 1 variant agrees with `diffBranchNumber` on
`hadamardNonInvolWitness`. -/
theorem getBranchNumberSpecial_hadamardNonInvolWitness :
    getBranchNumberSpecial hadamardNonInvolWitness =
      diffBranchNumber hadamardNonInvolWitness :=
  getBranchNumberSpecial_eq_diffBranchNumber_of_isBlockHadamard
    isBlockHadamard_hadamardNonInvolWitness isUnit_hadamardNonInvolWitness

end NonInvolutoryHadamardWitness

end Papers.arxiv_2405_07007
