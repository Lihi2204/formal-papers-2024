module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Sykot, Md Shawmoon Azad, Wahida
   Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy, "Multi-Layered
   Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance
   Steganographic Security", arXiv:2408.06964, https://arxiv.org/abs/2408.06964, DOI:
   https://doi.org/10.1016/j.aej.2025.02.056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The AES Finite Field `GF(2^8)`

Constructs the canonical Rijndael/AES finite field `GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)`
used by the `SubBytes` and `MixColumns` transformations of Sykot et al. (`arXiv:2408.06964`,
`main.tex` Section 7.5, lines 708–771) on top of Mathlib's `AdjoinRoot` and `GaloisField`.

## Main definitions

* `Papers.arxiv_2408_06964.aesModPoly`: the Rijndael polynomial `x^8 + x^4 + x^3 + x + 1` over
  `ZMod 2`.
* `Papers.arxiv_2408_06964.AesGF256`: the AES finite field `GF(2^8)`, equipped with `Field`,
  `Algebra (ZMod 2)`, `CharP _ 2`, and `Fintype` instances.
* `Papers.arxiv_2408_06964.byteXor`: bitwise XOR on `Cslib.Crypto.Byte`.
* `Papers.arxiv_2408_06964.byteEquivGF256`: canonical bijection `Cslib.Crypto.Byte ≃ AesGF256`.

## Main results

* `Papers.arxiv_2408_06964.aesModPoly_irreducible`: irreducibility of `x^8 + x^4 + x^3 + x + 1`
  over `ZMod 2`.
* `Papers.arxiv_2408_06964.card_aesGF256`: `Fintype.card AesGF256 = 256`.
* `Papers.arxiv_2408_06964.aesGF256AlgEquivGaloisField`: `AesGF256 ≃ₐ[ZMod 2] GaloisField 2 8`.
* `Papers.arxiv_2408_06964.byteEquivGF256_xor`: `byteEquivGF256 (byteXor a b) =
  byteEquivGF256 a + byteEquivGF256 b`.
-/

public section

namespace Papers.arxiv_2408_06964

open Cslib.Crypto Polynomial

/-! ### Irreducibility of the AES modulus polynomial `x^8 + x^4 + x^3 + x + 1` over `GF(2)` -/

/-- The AES / Rijndael irreducible modulus polynomial `x^8 + x^4 + x^3 + x + 1` over `ZMod 2`
(FIPS 197; `main.tex:710, 743`). -/
noncomputable def aesModPoly : Polynomial (ZMod 2) :=
  X ^ 8 + X ^ 4 + X ^ 3 + X + 1

private theorem aesModPoly_coeff (n : ℕ) :
    aesModPoly.coeff n =
      if n = 8 ∨ n = 4 ∨ n = 3 ∨ n = 1 ∨ n = 0 then (1 : ZMod 2) else 0 := by
  simp only [aesModPoly, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases h8 : n = 8 <;> by_cases h4 : n = 4 <;> by_cases h3 : n = 3 <;>
    by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;>
    simp_all [eq_comm]

/-- `aesModPoly` has degree `8`. -/
theorem aesModPoly_natDegree : aesModPoly.natDegree = 8 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [aesModPoly_coeff]
    have : ¬(n = 8 ∨ n = 4 ∨ n = 3 ∨ n = 1 ∨ n = 0) := by omega
    simp [this]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [aesModPoly_coeff]
    decide

/-- `aesModPoly` is monic. -/
theorem aesModPoly_monic : aesModPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, aesModPoly_natDegree, aesModPoly_coeff]
  simp

private theorem aesModPoly_eval_zero : aesModPoly.eval 0 = 1 := by
  simp [aesModPoly]

private theorem aesModPoly_eval_one : aesModPoly.eval 1 = 1 := by
  simp only [aesModPoly, eval_add, eval_pow, eval_X, eval_one]
  decide

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (zmod2_cases a).resolve_left h

private theorem poly_zmod2_monic_of_ne_zero {p : Polynomial (ZMod 2)} (hp : p ≠ 0) : p.Monic :=
  zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)

private theorem poly_zmod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 :=
  CharTwo.two_eq_zero

private theorem poly_zmod2_three_eq_one : (3 : Polynomial (ZMod 2)) = 1 := by
  have : (3 : Polynomial (ZMod 2)) = 2 + 1 := by norm_num
  rw [this, poly_zmod2_two_eq_zero, zero_add]

private theorem not_dvd_aesModPoly_of_div {r q rem : Polynomial (ZMod 2)}
    (hdiv : aesModPoly = r * q + rem) (hrem : rem ≠ 0) (hdeg : rem.natDegree < r.natDegree) :
    ¬ r ∣ aesModPoly := by
  intro hdvd
  rcases hdvd with ⟨k, hk⟩
  have hrrem : r ∣ rem := by
    refine ⟨k - q, ?_⟩
    have hsub : rem = aesModPoly - r * q := eq_sub_of_add_eq' hdiv.symm
    rw [hsub, hk, mul_sub]
  have hle : r.natDegree ≤ rem.natDegree := Polynomial.natDegree_le_of_dvd hrrem hrem
  omega

private theorem coeff_finset_sum_poly {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private theorem poly_eq_sum_coeffs {r : Polynomial (ZMod 2)} {d : ℕ} (hd : r.natDegree = d)
    (hm : r.Monic) :
    r = X ^ d + ∑ i : Fin d, C (r.coeff i.val) * X ^ i.val := by
  ext n
  rw [coeff_add, coeff_X_pow, coeff_finset_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hlt : n < d
  · have hne : n ≠ d := hlt.ne
    simp only [hne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single ⟨n, hlt⟩]
    · simp
    · intro i _ hi
      have : n ≠ i.val := fun heq => hi (Fin.ext heq.symm)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hsum0 : ∑ i : Fin d, (if n = i.val then r.coeff i.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : n ≠ i.val := by omega
      simp [this]
    rw [hsum0, add_zero]
    by_cases heq : n = d
    · subst heq
      simpa only [↓reduceIte, ← hd] using hm.coeff_natDegree
    · simp only [heq, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem natDegree_of_monic_poly {p : Polynomial (ZMod 2)} {d : ℕ}
    (h1 : p.coeff d = 1) (h2 : ∀ n, d < n → p.coeff n = 0) :
    p.natDegree = d := by
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h2
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [h1]; decide)

private theorem natDegree_X_add_one : (X + 1 : Polynomial (ZMod 2)).natDegree = 1 :=
  natDegree_of_monic_poly (by rw [coeff_add, coeff_X, coeff_one]; decide)
    (fun n hn => by
      have h1 : (1 : ℕ) ≠ n := by omega
      have h0 : n ≠ 0 := by omega
      simp [coeff_X, coeff_one, h1, h0])

private theorem natDegree_X3_add_X2 : (X ^ 3 + X ^ 2 : Polynomial (ZMod 2)).natDegree = 3 :=
  natDegree_of_monic_poly (by rw [coeff_add, coeff_X_pow, coeff_X_pow]; decide)
    (fun n hn => by
      have h3 : n ≠ 3 := by omega
      have h2 : n ≠ 2 := by omega
      simp [coeff_X_pow, h3, h2])

private theorem natDegree_X3_add_X : (X ^ 3 + X : Polynomial (ZMod 2)).natDegree = 3 :=
  natDegree_of_monic_poly (by rw [coeff_add, coeff_X_pow, coeff_X]; decide)
    (fun n hn => by
      have h3 : n ≠ 3 := by omega
      have h1 : (1 : ℕ) ≠ n := by omega
      simp [coeff_X_pow, coeff_X, h3, h1])

private theorem natDegree_X3_add_X2_add_one :
    (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 :=
  natDegree_of_monic_poly
    (by rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one]; decide)
    (fun n hn => by
      have h3 : n ≠ 3 := by omega
      have h2 : n ≠ 2 := by omega
      have h0 : n ≠ 0 := by omega
      simp [coeff_X_pow, coeff_one, h3, h2, h0])

private theorem not_dvd_low_degree (r : Polynomial (ZMod 2)) (hr0 : r ≠ 0)
    (hdeg1 : 1 ≤ r.natDegree) (hdeg4 : r.natDegree ≤ 4) : ¬ r ∣ aesModPoly := by
  intro hdvd
  have hm : r.Monic := poly_zmod2_monic_of_ne_zero hr0
  have hev0 : r.eval 0 ≠ 0 := by
    intro h0
    rcases hdvd with ⟨k, hk⟩
    have := congr_arg (Polynomial.eval 0) hk
    rw [aesModPoly_eval_zero, eval_mul, h0, zero_mul] at this
    exact one_ne_zero this
  have hev1 : r.eval 1 ≠ 0 := by
    intro h1
    rcases hdvd with ⟨k, hk⟩
    have := congr_arg (Polynomial.eval 1) hk
    rw [aesModPoly_eval_one, eval_mul, h1, zero_mul] at this
    exact one_ne_zero this
  have hc0 : r.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact zmod2_eq_one_of_ne_zero hev0
  have h2p := poly_zmod2_two_eq_zero
  have h3p := poly_zmod2_three_eq_one
  have hd_cases : r.natDegree = 1 ∨ r.natDegree = 2 ∨ r.natDegree = 3 ∨ r.natDegree = 4 := by
    omega
  rcases hd_cases with hd | hd | hd | hd
  · have hr : r = X + 1 := by
      have h := poly_eq_sum_coeffs hd hm
      simpa [hc0] using h
    rw [hr] at hev1
    simp only [eval_add, eval_X, eval_one] at hev1
    exact hev1 (by decide)
  · have hr := poly_eq_sum_coeffs hd hm
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hc0, map_one, pow_zero, mul_one,
      pow_one] at hr
    rcases zmod2_cases (r.coeff 1) with hc1 | hc1
    · rw [hc1, map_zero, zero_mul, add_zero] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
    · rw [hc1, map_one, one_mul] at hr
      have hdiv : aesModPoly = (X ^ 2 + (1 + X)) * (X ^ 6 + X ^ 5 + X ^ 3) + (X + 1) := by
        rw [aesModPoly]; ring_nf; simp [h2p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0; have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) h0; simp at this
      · rw [natDegree_X_add_one, ← hr, hd]; decide
  · have hr := poly_eq_sum_coeffs hd hm
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hc0, map_one, pow_zero,
      mul_one, pow_one] at hr
    rcases zmod2_cases (r.coeff 1) with hc1 | hc1 <;>
      rcases zmod2_cases (r.coeff 2) with hc2 | hc2
    · rw [hc1, hc2, map_zero, zero_mul, add_zero, zero_mul, add_zero] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
    · rw [hc1, hc2, map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      have hdiv : aesModPoly = (X ^ 3 + (1 + X ^ 2)) * (X ^ 5 + X ^ 4 + X ^ 3) + (X + 1) := by
        rw [aesModPoly]; ring_nf; simp [h2p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0; have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) h0; simp at this
      · rw [natDegree_X_add_one, ← hr, hd]; decide
    · rw [hc1, hc2, map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      have hdiv : aesModPoly =
          (X ^ 3 + (1 + X)) * (X ^ 5 + X ^ 3 + X ^ 2 + 1) + X ^ 2 := by
        rw [aesModPoly]; ring_nf; simp [h2p, h3p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0; have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 2) h0; simp at this
      · rw [Polynomial.natDegree_X_pow 2, ← hr, hd]; decide
    · rw [hc1, hc2, map_one, one_mul, one_mul] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
  · have hr := poly_eq_sum_coeffs hd hm
    have h4sum : ∑ i : Fin 4, C (r.coeff i.val) * X ^ i.val =
        1 + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 + C (r.coeff 3) * X ^ 3 := by
      rw [Fin.sum_univ_four]
      simp [hc0]
    rw [h4sum] at hr
    rcases zmod2_cases (r.coeff 1) with hc1 | hc1 <;>
      rcases zmod2_cases (r.coeff 2) with hc2 | hc2 <;>
      rcases zmod2_cases (r.coeff 3) with hc3 | hc3
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      have hdiv : aesModPoly =
          (X ^ 4 + (1 + X ^ 3)) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) + (X ^ 3 + X ^ 2) := by
        rw [aesModPoly]; ring_nf; simp [h2p, h3p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0; have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 3) h0; simp at this
      · rw [natDegree_X3_add_X2, ← hr, hd]; decide
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      have hdiv : aesModPoly =
          (X ^ 4 + (1 + X ^ 2)) * (X ^ 4 + X ^ 2 + 1) + (X ^ 3 + X) := by
        rw [aesModPoly]; ring_nf; simp [h2p, h3p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0
        have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 3) h0
        simp [coeff_X] at this
      · rw [natDegree_X3_add_X, ← hr, hd]; decide
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      have hdiv : aesModPoly =
          (X ^ 4 + (1 + X)) * (X ^ 4 + X) + (X ^ 3 + X ^ 2 + 1) := by
        rw [aesModPoly]; ring_nf; simp [h2p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0
        have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 3) h0
        simp [coeff_one] at this
      · rw [natDegree_X3_add_X2_add_one, ← hr, hd]; decide
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
    · rw [hc1, hc2, hc3] at hr
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hr
      rw [hr] at hev1
      simp only [eval_add, eval_pow, eval_X, eval_one] at hev1
      exact hev1 (by decide)
    · rw [hc1, hc2, hc3] at hr
      simp only [map_one, one_mul] at hr
      have hdiv : aesModPoly =
          (X ^ 4 + (1 + X + X ^ 2 + X ^ 3)) * (X ^ 4 + X ^ 3 + 1) + (X ^ 3 + X ^ 2) := by
        rw [aesModPoly]; ring_nf; simp [h2p, h3p]
      refine not_dvd_aesModPoly_of_div hdiv ?_ ?_ (hr ▸ hdvd)
      · intro h0; have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 3) h0; simp at this
      · rw [natDegree_X3_add_X2, ← hr, hd]; decide

/-- The Rijndael polynomial `x^8 + x^4 + x^3 + x + 1` is irreducible over `GF(2)`. -/
theorem aesModPoly_irreducible : Irreducible aesModPoly := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [aesModPoly_natDegree] at hdeg
    exact absurd hdeg (by decide)
  · intro p q hpq
    by_contra hnu
    push Not at hnu
    obtain ⟨hnp, hnq⟩ := hnu
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpq
      exact aesModPoly_monic.ne_zero hpq
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpq
      exact aesModPoly_monic.ne_zero hpq
    have hdp : 1 ≤ p.natDegree := by
      by_contra h0
      have h0' : p.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hc0 : p.coeff 0 ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hC
        exact hp0 hC
      have hc1 : p.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc0
      rw [hc1, map_one] at hC
      exact hnp (hC ▸ isUnit_one)
    have hdq : 1 ≤ q.natDegree := by
      by_contra h0
      have h0' : q.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hc0 : q.coeff 0 ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hC
        exact hq0 hC
      have hc1 : q.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hc0
      rw [hc1, map_one] at hC
      exact hnq (hC ▸ isUnit_one)
    have hsum : p.natDegree + q.natDegree = 8 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, aesModPoly_natDegree]
    by_cases hle : p.natDegree ≤ 4
    · exact not_dvd_low_degree p hp0 hdp hle ⟨q, hpq⟩
    · have hle' : q.natDegree ≤ 4 := by omega
      exact not_dvd_low_degree q hq0 hdq hle' ⟨p, by rw [hpq, mul_comm]⟩

/-! ### The AES finite field `AesGF256` -/

/-- The AES finite field `GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)` (`main.tex:710, 743`). -/
@[ext]
structure AesGF256 where
  /-- Underlying quotient element in `AdjoinRoot aesModPoly`. -/
  toAdjoin : AdjoinRoot aesModPoly

/-- Underlying bijection `AesGF256 ≃ AdjoinRoot aesModPoly`. -/
def AesGF256.equivAdjoin : AesGF256 ≃ AdjoinRoot aesModPoly where
  toFun := AesGF256.toAdjoin
  invFun := AesGF256.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFieldAesGF256 : Field AesGF256 := by
  let _ : Field (AdjoinRoot aesModPoly) :=
    (AdjoinRoot.isField_iff_irreducible.mpr aesModPoly_irreducible).toField
  exact AesGF256.equivAdjoin.field

/-- Ring isomorphism between `AesGF256` and `AdjoinRoot aesModPoly`. -/
noncomputable def AesGF256.ringEquivAdjoin : AesGF256 ≃+* AdjoinRoot aesModPoly where
  toEquiv := AesGF256.equivAdjoin
  map_mul' _ _ := by rfl
  map_add' _ _ := by rfl

@[simp] theorem AesGF256.ringEquivAdjoin_mk (x : AdjoinRoot aesModPoly) :
    AesGF256.ringEquivAdjoin ⟨x⟩ = x := by
  rfl

noncomputable instance instAlgebraZMod2AesGF256 : Algebra (ZMod 2) AesGF256 where
  smul c x := ⟨c • x.toAdjoin⟩
  algebraMap :=
    { toFun := fun c => ⟨AdjoinRoot.of aesModPoly c⟩
      map_one' := by
        apply AesGF256.ringEquivAdjoin.injective
        rw [AesGF256.ringEquivAdjoin_mk, map_one, map_one]
      map_mul' := fun a b => by
        apply AesGF256.ringEquivAdjoin.injective
        rw [map_mul AesGF256.ringEquivAdjoin, AesGF256.ringEquivAdjoin_mk,
          AesGF256.ringEquivAdjoin_mk, AesGF256.ringEquivAdjoin_mk, map_mul]
      map_zero' := by
        apply AesGF256.ringEquivAdjoin.injective
        rw [AesGF256.ringEquivAdjoin_mk, map_zero, map_zero]
      map_add' := fun a b => by
        apply AesGF256.ringEquivAdjoin.injective
        rw [map_add AesGF256.ringEquivAdjoin, AesGF256.ringEquivAdjoin_mk,
          AesGF256.ringEquivAdjoin_mk, AesGF256.ringEquivAdjoin_mk, map_add] }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    apply AesGF256.ringEquivAdjoin.injective
    rw [map_mul AesGF256.ringEquivAdjoin]
    change c • x.toAdjoin = AdjoinRoot.of aesModPoly c * x.toAdjoin
    rw [Algebra.smul_def]
    rfl

instance instCharPAesGF256 : CharP AesGF256 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : AesGF256) = algebraMap (ZMod 2) AesGF256 (n : ZMod 2) := by
    simp only [map_natCast]
  rw [hcast, ← map_zero (algebraMap (ZMod 2) AesGF256),
    (RingHom.injective (algebraMap (ZMod 2) AesGF256)).eq_iff]
  exact CharP.cast_eq_zero_iff (ZMod 2) 2 n

/-- The distinguished generator `α = x mod (x^8 + x^4 + x^3 + x + 1)` of `AesGF256`. -/
noncomputable def AesGF256.alpha : AesGF256 :=
  ⟨AdjoinRoot.root aesModPoly⟩

/-- `α` satisfies the AES defining equation `α^8 + α^4 + α^3 + α + 1 = 0`. -/
theorem AesGF256.alpha_poly_eq_zero :
    alpha ^ 8 + alpha ^ 4 + alpha ^ 3 + alpha + 1 = 0 := by
  apply AesGF256.ringEquivAdjoin.injective
  simp only [map_add, map_pow, map_one, map_zero, AesGF256.alpha, AesGF256.ringEquivAdjoin_mk]
  have h := AdjoinRoot.eval₂_root aesModPoly
  rw [aesModPoly, eval₂_add, eval₂_add, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X_pow,
    eval₂_X_pow, eval₂_X, eval₂_one] at h
  exact h

/-- `α^8 = α^4 + α^3 + α + 1` in `AesGF256`. -/
theorem AesGF256.alpha_pow_eight :
    alpha ^ 8 = alpha ^ 4 + alpha ^ 3 + alpha + 1 := by
  have h := AesGF256.alpha_poly_eq_zero
  have h2 := CharTwo.add_self_eq_zero (alpha ^ 4 + alpha ^ 3 + alpha + 1)
  calc
    alpha ^ 8 = (alpha ^ 8 + alpha ^ 4 + alpha ^ 3 + alpha + 1) +
        (alpha ^ 4 + alpha ^ 3 + alpha + 1) := by
        have : alpha ^ 8 + alpha ^ 4 + alpha ^ 3 + alpha + 1 +
            (alpha ^ 4 + alpha ^ 3 + alpha + 1) =
            alpha ^ 8 + ((alpha ^ 4 + alpha ^ 3 + alpha + 1) +
              (alpha ^ 4 + alpha ^ 3 + alpha + 1)) := by ring
        rw [this, h2, add_zero]
    _ = alpha ^ 4 + alpha ^ 3 + alpha + 1 := by rw [h, zero_add]

/-! ### Bit-level representation, byte XOR, and canonical bijection `Byte ≃ AesGF256` -/

/-- Extract the `i`-th bit (`0 ≤ i < 8`) of a byte as an element of `ZMod 2`. -/
@[expose] def byteBit (b : Byte) (i : Fin 8) : ZMod 2 :=
  ((b.val / 2 ^ i.val) % 2 : ℕ)

/-- Reconstruct a byte from its 8 bits in `ZMod 2`. -/
def byteOfBits (bits : Fin 8 → ZMod 2) : Byte :=
  ⟨∑ i : Fin 8, (bits i).val * 2 ^ i.val, by
    have hle : ∑ i : Fin 8, (bits i).val * 2 ^ i.val ≤ ∑ i : Fin 8, 1 * 2 ^ i.val := by
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
      have hi := (bits i).val_lt
      omega
    have hsum : ∑ i : Fin 8, 1 * 2 ^ i.val = 255 := by decide
    omega⟩

/-- Bitwise XOR on `Cslib.Crypto.Byte`. -/
def byteXor (a b : Byte) : Byte :=
  byteOfBits fun i => byteBit a i + byteBit b i

private theorem nat_div_pow_two_mod_two_sum (n : ℕ) (hn : n < 256) :
    ∑ i : Fin 8, ((n / 2 ^ i.val) % 2) * 2 ^ i.val = n := by
  have h8 : ∀ k (m : ℕ), m < 2 ^ k →
      ∑ i : Fin k, ((m / 2 ^ i.val) % 2) * 2 ^ i.val = m := by
    intro k
    induction k with
    | zero => intro m hm; simp at hm; simp [hm]
    | succ k ih =>
      intro m hm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
      have hshift : ∀ i : Fin k,
          ((m / 2 ^ (i.val + 1)) % 2) * 2 ^ (i.val + 1) =
          (((m / 2) / 2 ^ i.val) % 2) * 2 ^ i.val * 2 := by
        intro i
        rw [pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ i.val), ← Nat.mul_assoc]
      simp_rw [hshift, ← Finset.sum_mul]
      rw [ih (m / 2) (by rw [pow_succ'] at hm; omega)]
      omega
  exact h8 8 n hn

private theorem nat_sum_bits_div_pow_two_mod_two (f : Fin 8 → ℕ) (hf : ∀ i, f i < 2) (j : Fin 8) :
    ((∑ i : Fin 8, f i * 2 ^ i.val) / 2 ^ j.val) % 2 = f j := by
  have hgen : ∀ (k : ℕ) (g : Fin k → ℕ), (∀ i, g i < 2) → ∀ j : Fin k,
      ((∑ i : Fin k, g i * 2 ^ i.val) / 2 ^ j.val) % 2 = g j := by
    intro k
    induction k with
    | zero => intro _ _ j; exact Fin.elim0 j
    | succ k ih =>
      intro g hg j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have hfactor : ∑ i : Fin k, g i.succ * 2 ^ (i.val + 1) =
          2 * ∑ i : Fin k, g i.succ * 2 ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']; ring
      rw [hfactor]
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
        have h0 := hg 0
        omega
      · intro j'
        simp only [Fin.val_succ]
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv2 : (g 0 + 2 * ∑ i : Fin k, g i.succ * 2 ^ i.val) / 2 =
            ∑ i : Fin k, g i.succ * 2 ^ i.val := by
          have h0 := hg 0
          omega
        rw [hdiv2]
        exact ih (fun i => g i.succ) (fun i => hg i.succ) j'
  exact hgen 8 f hf j

@[simp] theorem byteOfBits_byteBit (b : Byte) : byteOfBits (byteBit b) = b := by
  ext
  simp only [byteOfBits, byteBit]
  have hv : ∀ i : Fin 8,
      (((b.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2).val = (b.val / 2 ^ i.val) % 2 := by
    intro i
    rw [ZMod.val_natCast]
    omega
  simp_rw [hv]
  exact nat_div_pow_two_mod_two_sum b.val b.isLt

@[simp] theorem byteBit_byteOfBits (bits : Fin 8 → ZMod 2) (i : Fin 8) :
    byteBit (byteOfBits bits) i = bits i := by
  simp only [byteBit, byteOfBits]
  rw [nat_sum_bits_div_pow_two_mod_two (fun j => (bits j).val) (fun j => (bits j).val_lt) i]
  exact ZMod.natCast_zmod_val (bits i)

@[simp] theorem byteBit_byteXor (a b : Byte) (i : Fin 8) :
    byteBit (byteXor a b) i = byteBit a i + byteBit b i :=
  byteBit_byteOfBits _ i

theorem byteXor_comm (a b : Byte) : byteXor a b = byteXor b a := by
  simp only [byteXor, add_comm]

theorem byteXor_assoc (a b c : Byte) : byteXor (byteXor a b) c = byteXor a (byteXor b c) := by
  simp only [byteXor, byteBit_byteOfBits, add_assoc]

@[simp] theorem byteXor_self (a : Byte) : byteXor a a = 0 := by
  have h0 : byteOfBits (fun _ => 0) = (0 : Byte) := by ext; simp [byteOfBits]
  rw [← h0]
  simp only [byteXor]
  congr 1
  ext i
  exact CharTwo.add_self_eq_zero (byteBit a i)

@[simp] theorem byteBit_zero (i : Fin 8) : byteBit 0 i = 0 := by
  simp [byteBit]

@[simp] theorem byteXor_zero (a : Byte) : byteXor a 0 = a := by
  simp [byteXor, byteBit_zero]

@[simp] theorem zero_byteXor (a : Byte) : byteXor 0 a = a := by
  rw [byteXor_comm, byteXor_zero]

@[simp] theorem byteXor_cancel_right (a b : Byte) : byteXor (byteXor a b) b = a := by
  rw [byteXor_assoc, byteXor_self, byteXor_zero]

/-- Degree-`< 8` polynomial over `ZMod 2` representing a byte `b`. -/
noncomputable def bytePoly (b : Byte) : Polynomial (ZMod 2) :=
  ∑ i : Fin 8, C (byteBit b i) * X ^ i.val

private theorem bytePoly_coeff (b : Byte) (n : ℕ) :
    (bytePoly b).coeff n = if h : n < 8 then byteBit b ⟨n, h⟩ else 0 := by
  rw [bytePoly, coeff_finset_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi; have : n ≠ i.val := fun heq => hi (Fin.ext heq.symm); simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : n ≠ i.val := by omega
    simp [this]

private theorem bytePoly_natDegree_lt (b : Byte) : (bytePoly b).natDegree < 8 := by
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_).trans_lt (by decide : 7 < 8)
  rw [bytePoly_coeff]
  have : ¬ n < 8 := by omega
  simp [this]

/-- Map a byte `b` to its element in `AesGF256`. -/
noncomputable def byteToGF256 (b : Byte) : AesGF256 :=
  ⟨AdjoinRoot.mk aesModPoly (bytePoly b)⟩

theorem byteToGF256_bijective : Function.Bijective byteToGF256 := by
  constructor
  · intro a b hab
    have hmk : AdjoinRoot.mk aesModPoly (bytePoly a) = AdjoinRoot.mk aesModPoly (bytePoly b) :=
      congr_arg AesGF256.toAdjoin hab
    have hdvd : aesModPoly ∣ bytePoly a - bytePoly b := by
      have h0 : AdjoinRoot.mk aesModPoly (bytePoly a - bytePoly b) = 0 := by
        rw [map_sub, hmk, sub_self]
      exact AdjoinRoot.mk_eq_zero.mp h0
    have hsub0 : bytePoly a - bytePoly b = 0 := by
      by_contra hne
      have hle : aesModPoly.natDegree ≤ (bytePoly a - bytePoly b).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : (bytePoly a - bytePoly b).natDegree < 8 := by
        refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
        exact max_lt (bytePoly_natDegree_lt a) (bytePoly_natDegree_lt b)
      rw [aesModPoly_natDegree] at hle
      omega
    have hpeq : bytePoly a = bytePoly b := sub_eq_zero.mp hsub0
    rw [← byteOfBits_byteBit a, ← byteOfBits_byteBit b]
    congr 1
    ext i
    have hc := congr_arg (fun p => p.coeff i.val) hpeq
    simpa [bytePoly_coeff, i.isLt] using hc
  · intro x
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective x.toAdjoin
    let r := p %ₘ aesModPoly
    have hne1 : aesModPoly ≠ 1 := by
      intro h1
      have := congr_arg Polynomial.natDegree h1
      rw [aesModPoly_natDegree, Polynomial.natDegree_one] at this
      exact absurd this (by decide)
    have hr_lt : r.natDegree < 8 := by
      rw [← aesModPoly_natDegree]
      exact Polynomial.natDegree_modByMonic_lt p aesModPoly_monic hne1
    let b : Byte := byteOfBits fun i => r.coeff i.val
    refine ⟨b, ?_⟩
    have hpb : bytePoly b = r := by
      ext n
      rw [bytePoly_coeff]
      split_ifs with hn
      · exact byteBit_byteOfBits _ ⟨n, hn⟩
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    ext
    change AdjoinRoot.mk aesModPoly (bytePoly b) = x.toAdjoin
    rw [hpb, ← hp]
    symm
    have hdiv := Polynomial.modByMonic_add_div p aesModPoly
    have hmk : AdjoinRoot.mk aesModPoly (p %ₘ aesModPoly + aesModPoly * (p /ₘ aesModPoly)) =
        AdjoinRoot.mk aesModPoly p := congr_arg (AdjoinRoot.mk aesModPoly) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
    exact hmk.symm

/-- Canonical bijection `Cslib.Crypto.Byte ≃ AesGF256`. -/
noncomputable def byteEquivGF256 : Byte ≃ AesGF256 :=
  Equiv.ofBijective byteToGF256 byteToGF256_bijective

noncomputable instance instFintypeAesGF256 : Fintype AesGF256 :=
  Fintype.ofEquiv Byte byteEquivGF256

/-- `AesGF256` has exactly `256` elements. -/
theorem card_aesGF256 : Fintype.card AesGF256 = 256 := by
  rw [Fintype.card_congr byteEquivGF256.symm]
  simp only [Byte, Fintype.card_fin]

/-- `AesGF256` is isomorphic as a `ZMod 2`-algebra to Mathlib's `GaloisField 2 8`. -/
noncomputable def aesGF256AlgEquivGaloisField : AesGF256 ≃ₐ[ZMod 2] GaloisField 2 8 :=
  GaloisField.algEquivGaloisFieldOfFintype (p := 2) (n := 8) (by rw [card_aesGF256]; norm_num)

/-- Bitwise byte XOR corresponds exactly to addition in `AesGF256` (`main.tex:780`). -/
theorem byteEquivGF256_xor (a b : Byte) :
    byteEquivGF256 (byteXor a b) = byteEquivGF256 a + byteEquivGF256 b := by
  apply AesGF256.ringEquivAdjoin.injective
  rw [map_add]
  change AdjoinRoot.mk aesModPoly (bytePoly (byteXor a b)) =
    AdjoinRoot.mk aesModPoly (bytePoly a) + AdjoinRoot.mk aesModPoly (bytePoly b)
  rw [← map_add]
  congr 1
  ext n
  rw [bytePoly_coeff, coeff_add, bytePoly_coeff, bytePoly_coeff]
  split_ifs with h
  · exact byteBit_byteXor a b ⟨n, h⟩
  · simp

/-- `byteEquivGF256 0 = 0`. -/
@[simp] theorem byteEquivGF256_zero : byteEquivGF256 0 = 0 := by
  apply AesGF256.ringEquivAdjoin.injective
  rw [map_zero AesGF256.ringEquivAdjoin]
  change AdjoinRoot.mk aesModPoly (bytePoly 0) = 0
  have hp : bytePoly 0 = 0 := by
    ext n; rw [bytePoly_coeff]; split_ifs <;> simp [byteBit]
  rw [hp, map_zero]

/-- Explicit expansion of `byteEquivGF256 b` as a polynomial in `AesGF256.alpha`. -/
theorem byteEquivGF256_eq_sum (b : Byte) :
    byteEquivGF256 b =
      ∑ i : Fin 8, algebraMap (ZMod 2) AesGF256 (byteBit b i) * AesGF256.alpha ^ i.val := by
  apply AesGF256.ringEquivAdjoin.injective
  rw [map_sum]
  change AdjoinRoot.mk aesModPoly (bytePoly b) =
    ∑ i : Fin 8, AesGF256.ringEquivAdjoin
      (algebraMap (ZMod 2) AesGF256 (byteBit b i) * AesGF256.alpha ^ i.val)
  simp only [bytePoly, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : AesGF256.ringEquivAdjoin (algebraMap (ZMod 2) AesGF256 (byteBit b i)) =
      AdjoinRoot.of aesModPoly (byteBit b i) := rfl
  have h2 : AesGF256.ringEquivAdjoin AesGF256.alpha = AdjoinRoot.root aesModPoly := rfl
  rw [h1, h2]
  rfl

/-! ### Named AES `MixColumns` field constants and exact inversion identities -/

/-- The AES `MixColumns` byte constant `{01}` inside `AesGF256`. -/
noncomputable def gf01 : AesGF256 := byteEquivGF256 ⟨0x01, by decide⟩

/-- The AES `MixColumns` byte constant `{02}` inside `AesGF256`. -/
noncomputable def gf02 : AesGF256 := byteEquivGF256 ⟨0x02, by decide⟩

/-- The AES `MixColumns` byte constant `{03}` inside `AesGF256`. -/
noncomputable def gf03 : AesGF256 := byteEquivGF256 ⟨0x03, by decide⟩

/-- The AES `InvMixColumns` byte constant `{09}` inside `AesGF256`. -/
noncomputable def gf09 : AesGF256 := byteEquivGF256 ⟨0x09, by decide⟩

/-- The AES `InvMixColumns` byte constant `{0b}` inside `AesGF256`. -/
noncomputable def gf0b : AesGF256 := byteEquivGF256 ⟨0x0b, by decide⟩

/-- The AES `InvMixColumns` byte constant `{0d}` inside `AesGF256`. -/
noncomputable def gf0d : AesGF256 := byteEquivGF256 ⟨0x0d, by decide⟩

/-- The AES `InvMixColumns` byte constant `{0e}` inside `AesGF256`. -/
noncomputable def gf0e : AesGF256 := byteEquivGF256 ⟨0x0e, by decide⟩

theorem gf01_eq : gf01 = 1 := by
  rw [gf01, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit]

theorem gf02_eq : gf02 = AesGF256.alpha := by
  rw [gf02, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit]

theorem gf03_eq : gf03 = AesGF256.alpha + 1 := by
  rw [gf03, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit, add_comm]

theorem gf09_eq : gf09 = AesGF256.alpha ^ 3 + 1 := by
  rw [gf09, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit, add_comm]

theorem gf0b_eq : gf0b = AesGF256.alpha ^ 3 + AesGF256.alpha + 1 := by
  rw [gf0b, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit]
  ring

theorem gf0d_eq : gf0d = AesGF256.alpha ^ 3 + AesGF256.alpha ^ 2 + 1 := by
  rw [gf0d, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit]
  ring

theorem gf0e_eq : gf0e = AesGF256.alpha ^ 3 + AesGF256.alpha ^ 2 + AesGF256.alpha := by
  rw [gf0e, byteEquivGF256_eq_sum, Fin.sum_univ_eight]
  simp [byteBit]
  ring

private theorem aesGF256_two_eq_zero : (2 : AesGF256) = 0 :=
  CharTwo.two_eq_zero

/-- Exact AES `MixColumns` / `InvMixColumns` column dot-product identities in `AesGF256`. -/
theorem mixColumns_inv_identities :
    gf0e * gf02 + gf0b * gf01 + gf0d * gf01 + gf09 * gf03 = 1 ∧
    gf0e * gf03 + gf0b * gf02 + gf0d * gf01 + gf09 * gf01 = 0 ∧
    gf0e * gf01 + gf0b * gf03 + gf0d * gf02 + gf09 * gf01 = 0 ∧
    gf0e * gf01 + gf0b * gf01 + gf0d * gf03 + gf09 * gf02 = 0 := by
  rw [gf01_eq, gf02_eq, gf03_eq, gf09_eq, gf0b_eq, gf0d_eq, gf0e_eq]
  have h2 : (2 : AesGF256) = 0 := aesGF256_two_eq_zero
  have h3 : (3 : AesGF256) = 1 := by
    have : (3 : AesGF256) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  have h4 : (4 : AesGF256) = 0 := by
    have : (4 : AesGF256) = 2 * 2 := by norm_num
    rw [this, h2, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp [h2, h3, h4]

end Papers.arxiv_2408_06964
