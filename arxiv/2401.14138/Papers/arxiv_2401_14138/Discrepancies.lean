module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Examples
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Compiled-Source Statement Discrepancy Witnesses

This module provides formal Lean 4 witnesses for the four compiled-source statement
discrepancies in `main.tex` (`arXiv:2401.14138v1`), documented
in `Papers/arxiv-2401.14138/README.md` under `## Formalization Notes`.

## Main declarations

* **Discrepancy 1 (`main.tex:384-386`)**:
  `Papers.«arxiv-2401.14138».exceptionalPrimes_conj_counterexample_three_eleven` — witnesses
  that `E_m` requires disjunction `∨` rather than conjunction (`m = 3`, `ℓ = 11`).
* **Discrepancy 2 (`main.tex:392-395, 413, 430`)**:
  `Papers.«arxiv-2401.14138».Y_nineteen_eq`, `Papers.«arxiv-2401.14138».padicValRat_three_Y_19`,
  `Papers.«arxiv-2401.14138».padicValRat_three_X_19`, `Papers.«arxiv-2401.14138».three_dvd_P_57`,
  and `Papers.«arxiv-2401.14138».mainthm2restated_missing_lt_counterexample` — witnesses that
  `v_q(P_{mq}) = 0` fails without `m < q` (`m = 19`, `q = 3`).
* **Discrepancy 3 (`main.tex:452`)**:
  `Papers.«arxiv-2401.14138».three_mem_exceptionalPrimes_seven` — witnesses that
  `3 ∈ exceptionalPrimes 7`, so `exceptionalPrimes 7 = {3, 11}` rather than `{11}`.
* **Discrepancy 4 (`main.tex:519`)**:
  `Papers.«arxiv-2401.14138».isSquare_discr_truncLogPoly_one` — witnesses that at the lower
  endpoint odd square `n = 1`, `(truncLogPoly 1).discr = 1` is a rational square.
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Local Helpers -/

private lemma cast_zmod_nat {p a : ℕ} :
    Int.castRingHom (ZMod p) (a : ℤ) = (a : ZMod p) := Int.cast_natCast a

private lemma zmod3_nineteen : (19 : ZMod 3) = 1 := by decide
private lemma zmod3_fiftySeven : (57 : ZMod 3) = 0 := by decide
private lemma zmod3_two : (2 : ZMod 3) = -1 := by decide

private theorem three_dvd_lcmUpto_div {n m a k : ℕ} (ha : 3 ^ (a + 1) ∣ Nat.lcmUpto n)
    (hm : m < 3 * 3 ^ (a + 1)) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hne1 : k ≠ 3 ^ (a + 1))
    (hne2 : k ≠ 2 * 3 ^ (a + 1)) (hkn : k ≤ n) : 3 ∣ Nat.lcmUpto n / k := by
  by_contra hndvd
  have hcop : Nat.Coprime (3 ^ (a + 1)) (Nat.lcmUpto n / k) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hndvd).pow_left (a + 1)
  have hdvd_mul : 3 ^ (a + 1) ∣ k * (Nat.lcmUpto n / k) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_lcmUpto hk1 hkn)]
    exact ha
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hdvd_mul
  rcases t with _ | _ | _ | t
  · omega
  · exact hne1 (by omega)
  · exact hne2 (by omega)
  · have hge : 3 * 3 ^ (a + 1) ≤ k := by rw [ht]; nlinarith
    omega

/-! ### Compiled-Source Statement Discrepancy Witnesses -/

/-- **Compiled-source discrepancy 1 witness** (`main.tex:384-386`,
documented in `Papers/arxiv-2401.14138/README.md` under `## Formalization Notes`): at
`(m, ℓ) = (3, 11)`, `11` satisfies `3 < 11`, `gcd(11, 3) = 1`, and `3 * 11 ≡ 1 (mod 4)`, with
`v_{11}(X 3) = 0` and `0 < v_{11}(Y 3)`, yet `11 ∣ P (3 * 11)` — confirming that `E_m` requires
disjunction `∨` rather than conjunction. -/
theorem exceptionalPrimes_conj_counterexample_three_eleven :
    Nat.Prime 11 ∧ 3 < 11 ∧ Nat.Coprime 11 3 ∧ (3 * 11) % 4 = 1 ∧
      padicValRat 11 (X 3) = 0 ∧ 0 < padicValRat 11 (Y 3) ∧ (11 : ℤ) ∣ P (3 * 11) := by
  have hfact : Fact (Nat.Prime 11) := ⟨prime_11⟩
  have hvX : padicValRat 11 (X 3) = 0 := by
    rw [X_three_eq, show (13 : ℚ) / 36 = ((13 : ℕ) : ℚ) / ((36 : ℕ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num
  have hvY : padicValRat 11 (Y 3) = 1 := by
    rw [Y_three_eq, show (11 : ℚ) / 6 = ((11 : ℕ) : ℚ) / ((6 : ℕ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
      Nat.multiplicity_self prime_11.one_lt, multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num
  have hdvdP : (11 : ℤ) ∣ P (3 * 11) := by
    have hcong := P_mul_prime_zmod_eq (m := 3) (q := 11) (by decide) prime_11 (by decide)
    have hYnum : ((Y 3).num : ZMod 11) = 0 := by
      rw [Y_three_eq, show (11 : ℚ) / 6 = ((11 : ℤ) : ℚ) / ((6 : ℕ) : ℚ) by norm_num]
      have hnum : (((11 : ℤ) : ℚ) / ((6 : ℕ) : ℚ)).num = 11 := by norm_num
      rw [hnum, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
    rw [hYnum, zero_mul, zero_pow (by decide), mul_zero] at hcong
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P (3 * 11)) 11).mp hcong
  exact ⟨prime_11, by decide, by decide, by decide, hvX, by omega, hdvdP⟩

/-- Exact value `Y 19 = 275295799 / (3 * 25865840)`. -/
theorem Y_nineteen_eq : Y 19 = 275295799 / (3 * 25865840) := by
  have hIcc : Finset.Icc 1 19 =
      ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) := by
    decide
  rw [Y_def, harmonic_eq_sum_Icc, hIcc]
  norm_num

/-- `padicValRat 3 (Y 19) = -1`. -/
theorem padicValRat_three_Y_19 : padicValRat 3 (Y 19) = -1 := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Y_nineteen_eq, show (275295799 : ℚ) / (3 * 25865840) =
      ((275295799 : ℕ) : ℚ) / ((3 * 25865840 : ℕ) : ℚ) by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by decide), Nat.multiplicity_mul (by decide) (by decide),
    Nat.multiplicity_self Nat.prime_three.one_lt, multiplicity_eq_zero_of_not_dvd (by decide)]
  norm_num

/-- `padicValRat 3 (X 19) = -36`. -/
theorem padicValRat_three_X_19 : padicValRat 3 (X 19) = -36 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hfact : Fact (Nat.Prime 3) := ⟨hp⟩
  have hlog : Nat.log 3 19 = 2 := Nat.log_eq_iff (by decide) |>.mpr ⟨by decide, by decide⟩
  have hvL : padicValNat 3 (Nat.lcmUpto 19) = 2 := by rw [padicValNat_lcmUpto hp, hlog]
  have h9 : 9 ∣ Nat.lcmUpto 19 := (hp.pow_dvd_lcmUpto_iff (by decide : 2 ≠ 0)).mpr (by decide)
  have h27 : ¬ 27 ∣ Nat.lcmUpto 19 := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide, hp.pow_dvd_lcmUpto_iff (by decide : 3 ≠ 0)]
    decide
  have h18_dvd : 18 ∣ Nat.lcmUpto 19 := Nat.dvd_lcmUpto (by decide) (by decide)
  let c18 : ℕ := Nat.lcmUpto 19 / 18
  have hc18_mul : 18 * c18 = Nat.lcmUpto 19 := Nat.mul_div_cancel' h18_dvd
  have h3_ndvd_c18 : ¬ 3 ∣ c18 := fun h3 ↦ h27 <| by
    rw [← hc18_mul, show (27 : ℕ) = 9 * 3 by decide, show (18 : ℕ) = 9 * 2 by decide, mul_assoc]
    exact Nat.mul_dvd_mul_left 9 (dvd_mul_of_dvd_right h3 2)
  have h9_div : Nat.lcmUpto 19 / 9 = 2 * c18 := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    rw [← hc18_mul]; ring
  have h19_div : 3 ∣ Nat.lcmUpto 19 / 19 := by
    have hmul : 19 * (Nat.lcmUpto 19 / 19) = Nat.lcmUpto 19 :=
      Nat.mul_div_cancel' (Nat.dvd_lcmUpto (by decide) le_rfl)
    exact (hp.dvd_mul.mp (hmul ▸ dvd_trans (by decide) h9)).resolve_left (by decide)
  have hother : ∀ k : ℕ, 1 ≤ k → k < 19 → k ≠ 9 → k ≠ 18 → 3 ∣ Nat.lcmUpto 19 / k :=
    fun k hk1 hk19 hne9 hne18 ↦
      three_dvd_lcmUpto_div h9 (by decide : 18 < 3 * 3 ^ 2) hk1 (by omega) hne9 hne18 hk19.le
  let φ : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  let c : ZMod 3 := (c18 : ZMod 3)
  have hc0 : c ≠ 0 := by simpa [c, ZMod.natCast_eq_zero_iff] using h3_ndvd_c18
  have hmapX : (intXPoly 19).map φ = C c * Polynomial.X ^ 9 * (Polynomial.X - 1) ^ 9 := by
    have hpow9 : (Polynomial.X - 1 : (ZMod 3)[X]) ^ 9 = Polynomial.X ^ 9 - 1 := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide, sub_pow_char_pow, one_pow]
    have hrhs : C c * Polynomial.X ^ 9 * (Polynomial.X - 1) ^ 9 =
        C (-c) * Polynomial.X ^ 9 + C c * Polynomial.X ^ 18 := by
      rw [hpow9, show (Polynomial.X : (ZMod 3)[X]) ^ 18 = Polynomial.X ^ 9 * Polynomial.X ^ 9
        by rw [← pow_add], map_neg]
      ring
    rw [hrhs]
    ext k
    rw [coeff_map, coeff_intXPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, OfNat.zero_ne_ofNat, add_zero, φ]
      rw [cast_zmod_nat, ZMod.natCast_eq_zero_iff]
      exact h19_div
    · rw [ite_eq_right hk0]
      by_cases hk19 : k < 19
      · rw [ite_eq_left hk19]
        by_cases hk9 : k = 9
        · subst hk9
          rw [ite_eq_left rfl, ite_eq_right (by decide : (9 : ℕ) ≠ 18), add_zero, h9_div]
          dsimp only [φ, c]
          rw [cast_zmod_nat, Nat.cast_mul, Nat.cast_ofNat, zmod3_two]
          ring
        · by_cases hk18 : k = 18
          · subst hk18
            rw [ite_eq_right hk9, ite_eq_left rfl, zero_add]
            dsimp only [φ, c, c18]; rw [cast_zmod_nat]
          · rw [ite_eq_right hk9, ite_eq_right hk18, add_zero]
            dsimp only [φ]
            rw [cast_zmod_nat, ZMod.natCast_eq_zero_iff]
            exact hother k (by omega) hk19 hk9 hk18
      · rw [ite_eq_right hk19, ite_eq_right (by omega), ite_eq_right (by omega),
          map_zero, add_zero]
  let res := (truncLogDerivPoly 19).resultant (intXPoly 19) 18 18
  have hres_mod : φ res ≠ 0 := by
    have hcomm : res = (intXPoly 19).resultant (truncLogDerivPoly 19) 18 18 := by
      dsimp only [res]
      rw [resultant_comm, show ((-1 : ℤ) ^ (18 * 18)) = 1 by
        rw [show 18 * 18 = 2 * 162 by decide, pow_mul, neg_one_sq, one_pow], one_mul]
    rw [hcomm, ← resultant_map_map, hmapX]
    let g := (truncLogDerivPoly 19).map φ
    have hg_deg : g.natDegree ≤ 18 := natDegree_map_le.trans (natDegree_truncLogDerivPoly 19).le
    have hdeg1 : (C c * Polynomial.X ^ 9 : (ZMod 3)[X]).natDegree ≤ 9 :=
      natDegree_C_mul_X_pow_le c 9
    have hdeg2 : ((Polynomial.X - 1 : (ZMod 3)[X]) ^ 9).natDegree ≤ 9 :=
      natDegree_pow_le.trans (by rw [← C_1, natDegree_X_sub_C, mul_one])
    rw [show (18 : ℕ) = 9 + 9 by decide, resultant_mul_left_of_natDegree_le hdeg1 hdeg2 hg_deg,
      resultant_C_mul_left, resultant_X_pow_left g 9 18 hg_deg,
      show (Polynomial.X - 1 : (ZMod 3)[X]) = Polynomial.X - C (1 : ZMod 3) by simp,
      resultant_X_sub_C_pow_left 1 g 9 18 hg_deg]
    have hg0 : g.coeff 0 = 1 := by
      rw [coeff_map, coeff_truncLogDerivPoly, ite_eq_left (by decide), map_one]
    have hg1 : g.eval 1 = 1 := by
      have h19 : g.eval 1 = (19 : ZMod 3) := by simp [g, map_truncLogDerivPoly]
      rw [h19, zmod3_nineteen]
    rw [hg0, hg1, one_pow, mul_one, mul_one]
    exact pow_ne_zero _ hc0
  have h3_ndvd_res : ¬ (3 : ℤ) ∣ res := fun hd ↦
    hres_mod ((ZMod.intCast_zmod_eq_zero_iff_dvd res 3).mpr hd)
  have hL18 : (Nat.lcmUpto 19 : ℚ) ^ 18 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero 19))
  have hXeq := lcmUpto_pow_mul_X_eq_resultant 19
  change (Nat.lcmUpto 19 : ℚ) ^ 18 * X 19 = (res : ℚ) at hXeq
  have hval := congrArg (padicValRat 3) hXeq
  rw [padicValRat.mul hL18 (X_ne_zero (by decide : 1 ≤ 19)), padicValRat.pow,
    padicValRat.of_nat, ← Nat.padicValNat_def, hvL, padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd h3_ndvd_res] at hval
  omega

/-- `(3 : ℤ) ∣ P 57`. -/
theorem three_dvd_P_57 : (3 : ℤ) ∣ P 57 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have h27 : 27 ∣ Nat.lcmUpto 57 :=
    (hp.pow_dvd_lcmUpto_iff (by decide : 3 ≠ 0)).mpr (by decide)
  have h54_dvd : 54 ∣ Nat.lcmUpto 57 := Nat.dvd_lcmUpto (by decide) (by decide)
  let c54 : ℕ := Nat.lcmUpto 57 / 54
  have hc54_mul : 54 * c54 = Nat.lcmUpto 57 := Nat.mul_div_cancel' h54_dvd
  have h27_div : Nat.lcmUpto 57 / 27 = 2 * c54 := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    rw [← hc54_mul]; ring
  have hother : ∀ k : ℕ, 1 ≤ k → k ≤ 57 → k ≠ 27 → k ≠ 54 → 3 ∣ Nat.lcmUpto 57 / k :=
    fun k hk1 hk57 hne27 hne54 ↦
      three_dvd_lcmUpto_div h27 (by decide : 57 < 3 * 3 ^ 3) hk1 hk57 hne27 hne54 hk57
  let φ : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  let p : (ZMod 3)[X] := (intTruncLogPoly 57).map φ
  let q : (ZMod 3)[X] := (truncLogDerivPoly 57).map φ
  have hp_root : p.IsRoot 1 := by
    rw [IsRoot.def, Polynomial.eval_map]
    simp only [intTruncLogPoly_def, eval₂_add, eval₂_C, eval₂_finsetSum, eval₂_mul,
      eval₂_pow, eval₂_X, one_pow, mul_one, φ]
    have hL3 : (Int.castRingHom (ZMod 3)) (Nat.lcmUpto 57 : ℤ) = 0 := by
      rw [cast_zmod_nat, ZMod.natCast_eq_zero_iff]
      exact dvd_trans (by decide) h27
    rw [hL3, zero_add]
    have h54_mem : (54 : ℕ) ∈ Finset.Icc 1 57 := Finset.mem_Icc.mpr ⟨by decide, by decide⟩
    have h27_mem : (27 : ℕ) ∈ (Finset.Icc 1 57).erase 54 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩
    have hsum : ∑ k ∈ Finset.Icc 1 57,
        (Int.castRingHom (ZMod 3)) ((Nat.lcmUpto 57 / k : ℕ) : ℤ) =
        (Int.castRingHom (ZMod 3)) ((Nat.lcmUpto 57 / 27 : ℕ) : ℤ) +
          (Int.castRingHom (ZMod 3)) ((Nat.lcmUpto 57 / 54 : ℕ) : ℤ) := by
      rw [← Finset.sum_erase_add _ _ h54_mem, ← Finset.sum_erase_add _ _ h27_mem]
      have hz : ∑ k ∈ ((Finset.Icc 1 57).erase 54).erase 27,
          (Int.castRingHom (ZMod 3)) ((Nat.lcmUpto 57 / k : ℕ) : ℤ) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp only [Finset.mem_erase, Finset.mem_Icc] at hk
          rw [cast_zmod_nat, ZMod.natCast_eq_zero_iff]
          exact hother k hk.2.2.1 hk.2.2.2 hk.1 hk.2.1
      rw [hz, zero_add]
    rw [hsum, h27_div]
    dsimp only [c54]
    rw [cast_zmod_nat, cast_zmod_nat, Nat.cast_mul, Nat.cast_ofNat]
    have h3c : (2 : ZMod 3) * ((Nat.lcmUpto 57 / 54 : ℕ) : ZMod 3) +
        ((Nat.lcmUpto 57 / 54 : ℕ) : ZMod 3) =
        ((3 : ℕ) : ZMod 3) * ((Nat.lcmUpto 57 / 54 : ℕ) : ZMod 3) := by push_cast; ring
    rw [h3c, ZMod.natCast_self, zero_mul]
  have hq_root : q.eval 1 = 0 := by
    have h57 : q.eval 1 = (57 : ZMod 3) := by simp [q, map_truncLogDerivPoly]
    rw [h57, zmod3_fiftySeven]
  have hP_mod : φ (P 57) = 0 := by
    have hPdef : φ (P 57) =
        φ ((intTruncLogPoly 57).resultant (truncLogDerivPoly 57) 57 56) := by
      rw [P_def]
    rw [hPdef, ← resultant_map_map]
    change p.resultant q 57 56 = 0
    by_cases hp0 : p = 0
    · rw [hp0, resultant_zero_left, zero_pow (by decide), zero_mul]
    · obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
      have hr0 : r ≠ 0 := by rintro rfl; simp [hp0] at hr
      have hdeg_sum : (Polynomial.X - C (1 : ZMod 3)).natDegree + r.natDegree = p.natDegree := by
        rw [← natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hr0, ← hr]
      have hp_deg : p.natDegree ≤ 57 := natDegree_map_le.trans (natDegree_intTruncLogPoly 57).le
      have hdeg1 : (Polynomial.X - C (1 : ZMod 3)).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
      have hdeg_r : r.natDegree ≤ 56 := by rw [natDegree_X_sub_C] at hdeg_sum; omega
      have hq_deg : q.natDegree ≤ 56 := natDegree_map_le.trans (natDegree_truncLogDerivPoly 57).le
      rw [hr, show (57 : ℕ) = 1 + 56 by decide,
        resultant_mul_left_of_natDegree_le hdeg1 hdeg_r hq_deg,
        resultant_X_sub_C_left q 56 1 hq_deg, hq_root, zero_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P 57) 3).mp hP_mod

/-- **Compiled-source discrepancy 2 witness**
(`main.tex:392-395, 413, 430`, documented in
`Papers/arxiv-2401.14138/README.md` under `## Formalization Notes`): at `(m, q) = (19, 3)`, `3`
is prime, `gcd(3, 19) = 1`, `19 * 3 ≡ 1 (mod 4)`, and `3 ∉ exceptionalPrimes 19` (neither
`v_3(X 19) > 0` nor `v_3(Y 19) > 0`), yet `(3 : ℤ) ∣ P (19 * 3)`. Thus `v_q(P_{mq}) = 0` fails
without `m < q`. -/
theorem mainthm2restated_missing_lt_counterexample :
    Nat.Prime 3 ∧ Nat.Coprime 3 19 ∧ (19 * 3) % 4 = 1 ∧ 3 ∉ exceptionalPrimes 19 ∧
      ¬ 0 < padicValRat 3 (X 19) ∧ ¬ 0 < padicValRat 3 (Y 19) ∧ (3 : ℤ) ∣ P (19 * 3) := by
  have hX : ¬ 0 < padicValRat 3 (X 19) := by rw [padicValRat_three_X_19]; omega
  have hY : ¬ 0 < padicValRat 3 (Y 19) := by rw [padicValRat_three_Y_19]; omega
  have hnotE : 3 ∉ exceptionalPrimes 19 := by
    rw [mem_exceptionalPrimes_iff (by decide : 1 ≤ 19)]
    tauto
  exact ⟨Nat.prime_three, by decide, by decide, hnotE, hX, hY, three_dvd_P_57⟩

/-- **Compiled-source discrepancy 3 witness** (`main.tex:452`,
documented in `Papers/arxiv-2401.14138/README.md` under `## Formalization Notes`):
`3 ∈ exceptionalPrimes 7` (`0 < v_3(Y 7)` and `7 * 3 ≡ 1 (mod 4)`), so
`exceptionalPrimes 7 = {3, 11}` rather than `{11}`. -/
theorem three_mem_exceptionalPrimes_seven :
    Nat.Prime 3 ∧ 0 < padicValRat 3 (Y 7) ∧ (7 * 3) % 4 = 1 ∧
      3 ∈ exceptionalPrimes 7 ∧ exceptionalPrimes 7 = {3, 11} := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hvY : padicValRat 3 (Y 7) = 1 := by
    rw [Y_seven_eq, show (3 * 11 ^ 2 : ℚ) / (2 ^ 2 * 5 * 7) =
        ((3 * 11 ^ 2 : ℕ) : ℚ) / ((2 ^ 2 * 5 * 7 : ℕ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
      Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_self Nat.prime_three.one_lt,
      multiplicity_eq_zero_of_not_dvd (by decide), multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num
  have hmem : 3 ∈ exceptionalPrimes 7 := by rw [exceptionalPrimes_seven]; decide
  exact ⟨Nat.prime_three, by omega, by decide, hmem, exceptionalPrimes_seven⟩

/-- **Compiled-source discrepancy 4 witness** (`main.tex:519`,
documented in `Papers/arxiv-2401.14138/README.md` under `## Formalization Notes`): for the
lower endpoint odd square `n = 1`, `(truncLogPoly 1).discr = 1` is a rational square. -/
theorem isSquare_discr_truncLogPoly_one :
    (1 : ℕ) ≤ 1 ∧ 1 ≤ 1000 ∧ Odd (1 : ℕ) ∧ IsSquare (1 : ℕ) ∧
      IsSquare (truncLogPoly 1).discr := by
  have hdiscr : (truncLogPoly 1).discr = 1 := by
    rw [discr_truncLogPoly le_rfl, Nat.lcmUpto_one, P_one]
    norm_num
  exact ⟨le_rfl, by decide, odd_one, IsSquare.one, hdiscr ▸ IsSquare.one⟩

end Papers.arxiv_2401_14138
