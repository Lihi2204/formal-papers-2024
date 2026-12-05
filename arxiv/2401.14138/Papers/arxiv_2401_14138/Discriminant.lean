module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv-2401.14138/README.md. -/

public import Papers.arxiv_2401_14138.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-! # Resultant, Discriminant, and Complex Root-Product Formulas
Resultant, discriminant, and complex root-product identities for `truncLogPoly`,
`truncLogDerivPoly`, `intTruncLogPoly`, `reducedIntPoly`, and `P`.

## Main declarations

* `pow_eq_one_of_aeval_truncLogDerivPoly_eq_zero`, `aeval_truncLogDerivPoly_eq_zero_iff`:
  root characterization for `truncLogDerivPoly`.
* `P_eq_resultant_reducedIntPoly`, `P_eq_resultant_reducedIntPoly_natDegree`:
  reduced resultant formulas for `P`.
* `discr_eq_sign_mul_inv_leadingCoeff_mul_resultant`, `aroots_truncLogDerivPoly_complex`,
  `P_coe_complex_eq_prod_aroots`, `P_coe_complex_eq_prod`, `discr_truncLogPoly`,
  `discr_truncLogPoly_coe_complex_eq_prod_aroots`, `discr_truncLogPoly_coe_complex_eq_prod`:
  discriminant and complex root-product identities. -/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-- Any root `θ` of `truncLogDerivPoly n` satisfies `θ ^ n = 1`. -/
theorem pow_eq_one_of_aeval_truncLogDerivPoly_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {θ : R} (h : aeval θ (truncLogDerivPoly n) = 0) : θ ^ n = 1 := by
  have h1 := congrArg (aeval θ) (X_sub_one_mul_truncLogDerivPoly n)
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one, h, mul_zero] at h1
  exact sub_eq_zero.mp h1.symm

/-- Over a characteristic-zero domain, for `1 ≤ n`, the roots of `truncLogDerivPoly n` are the
nontrivial `n`-th roots of unity. -/
theorem aeval_truncLogDerivPoly_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) {θ : R} :
    aeval θ (truncLogDerivPoly n) = 0 ↔ θ ^ n = 1 ∧ θ ≠ 1 := by
  refine ⟨fun h ↦ ⟨pow_eq_one_of_aeval_truncLogDerivPoly_eq_zero h, ?_⟩, fun ⟨hpow, hne⟩ ↦ ?_⟩
  · rintro rfl; rw [truncLogDerivPoly_def, map_sum] at h
    simp only [map_pow, aeval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Nat.cast_eq_zero] at h; omega
  · have h1 := congrArg (aeval θ) (X_sub_one_mul_truncLogDerivPoly n)
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, hpow, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)

/-- For `2 ≤ n`, `P n` equals the resultant of `reducedIntPoly n` and `truncLogDerivPoly n` at
degree bounds `n - 2` and `n - 1`. -/
theorem P_eq_resultant_reducedIntPoly {n : ℕ} (hn : 2 ≤ n) :
    P n = (reducedIntPoly n).resultant (truncLogDerivPoly n) (n - 2) (n - 1) := by
  let q : ℤ[X] :=
    C ((Nat.lcmUpto n / n : ℕ) : ℤ) * (Polynomial.X - 1) +
      C ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ)
  have hq : q.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (by rw [← C_1, natDegree_X_sub_C]))
    (by rw [natDegree_C]; exact Nat.zero_le 1))
  have hsub : intTruncLogPoly n = reducedIntPoly n + truncLogDerivPoly n * q := by
    have h := intTruncLogPoly_sub_reducedIntPoly hn; rw [mul_comm] at h; exact eq_add_of_sub_eq' h
  have hres1 : P n = (reducedIntPoly n).resultant (truncLogDerivPoly n) n (n - 1) := by
    rw [P_def, hsub]
    exact resultant_add_mul_left (reducedIntPoly n) (truncLogDerivPoly n) q n (n - 1)
      (by omega) (natDegree_truncLogDerivPoly n).le
  have hres2 : (reducedIntPoly n).resultant (truncLogDerivPoly n) ((n - 2) + 2) (n - 1) =
      (reducedIntPoly n).resultant (truncLogDerivPoly n) (n - 2) (n - 1) := by
    rw [resultant_add_left_deg _ _ _ _ _ (natDegree_reducedIntPoly_le n),
      show (truncLogDerivPoly n).coeff (n - 1) = 1 by
        rw [coeff_truncLogDerivPoly]; simp [show n - 1 < n by omega],
      one_pow, show ((-1 : ℤ) ^ ((n - 1) * 2)) = 1 by rw [mul_comm, pow_mul, neg_one_sq, one_pow],
      one_mul, one_mul]
  rw [show (n - 2) + 2 = n by omega] at hres2; exact hres1.trans hres2

/-- For `2 ≤ n`, `P n` equals `(reducedIntPoly n).resultant (truncLogDerivPoly n)` at the actual
degrees. -/
theorem P_eq_resultant_reducedIntPoly_natDegree {n : ℕ} (hn : 2 ≤ n) :
    P n = (reducedIntPoly n).resultant (truncLogDerivPoly n) := by
  rw [P_eq_resultant_reducedIntPoly hn, natDegree_reducedIntPoly hn, natDegree_truncLogDerivPoly]

/-- Over any field, the discriminant of a positive-degree polynomial equals
`(-1)^(n*(n-1)/2) * a_n⁻¹ * Res(f, f')`. -/
theorem discr_eq_sign_mul_inv_leadingCoeff_mul_resultant {K : Type*} [Field K] {f : K[X]}
    (hf : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      f.leadingCoeff⁻¹ * f.resultant f.derivative f.natDegree (f.natDegree - 1) := by
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hf)
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)
  have hsq : ((-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    f.discr = ((-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 *
        (f.leadingCoeff⁻¹ * f.leadingCoeff) * f.discr := by
      rw [hsq, inv_mul_cancel₀ hlc, mul_one, one_mul]
    _ = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff⁻¹ *
        ((-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr) := by ring
    _ = _ := by rw [hres]

/-- For `1 ≤ n` and any primitive `n`-th root of unity `ω : ℂ`, the multiset of complex roots of
`truncLogDerivPoly n` consists of `ω ^ k` for `1 ≤ k < n`. -/
theorem aroots_truncLogDerivPoly_complex {n : ℕ} (hn : 1 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    (truncLogDerivPoly n).aroots ℂ = (Finset.Ico 1 n).val.map (fun k ↦ ω ^ k) := by
  have hnodup : ((Finset.Ico 1 n).val.map (fun k ↦ ω ^ k)).Nodup :=
    Multiset.nodup_map_iff_inj_on (Finset.Ico 1 n).nodup |>.mpr fun a ha b hb hab ↦ by
      rw [Finset.mem_val, Finset.mem_Ico] at ha hb; exact hω.pow_inj ha.2 hb.2 hab
  refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).mpr ?_) ?_).symm
  · intro z hz; simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Ico] at hz
    obtain ⟨k, ⟨hk1, hkn⟩, rfl⟩ := hz; rw [mem_aroots]
    refine ⟨truncLogDerivPoly_ne_zero hn, (aeval_truncLogDerivPoly_eq_zero_iff hn).mpr ⟨?_, ?_⟩⟩
    · rw [← pow_mul, mul_comm k n, pow_mul, hω.pow_eq_one, one_pow]
    · rw [ne_eq, hω.pow_eq_one_iff_dvd]; exact Nat.not_dvd_of_pos_of_lt hk1 hkn
  · have hdeg : ((truncLogDerivPoly n).map (algebraMap ℤ ℂ)).natDegree = n - 1 := by
      rw [(monic_truncLogDerivPoly hn).natDegree_map, natDegree_truncLogDerivPoly]
    calc ((truncLogDerivPoly n).aroots ℂ).card
          ≤ ((truncLogDerivPoly n).map (algebraMap ℤ ℂ)).natDegree := card_roots' _
      _ = n - 1 := hdeg
      _ = ((Finset.Ico 1 n).val.map (fun k ↦ ω ^ k)).card := by
        rw [Multiset.card_map, Finset.card_val, Nat.card_Ico]

/-- Complex root-product expression for `P n` over `(truncLogDerivPoly n).aroots ℂ`. -/
theorem P_coe_complex_eq_prod_aroots {n : ℕ} (hn : 1 ≤ n) :
    (P n : ℂ) =
      ((truncLogDerivPoly n).aroots ℂ |>.map fun θ ↦ aeval θ (intTruncLogPoly n)).prod := by
  have hcomm : P n = (truncLogDerivPoly n).resultant (intTruncLogPoly n) (n - 1) n := by
    rw [P_def, resultant_comm, (Nat.even_mul_pred_self n).neg_one_pow, one_mul]
  have hcast : (P n : ℂ) = ((truncLogDerivPoly n).map (Int.castRingHom ℂ)).resultant
      ((intTruncLogPoly n).map (Int.castRingHom ℂ)) (n - 1) n := by
    rw [hcomm, resultant_map_map, Int.coe_castRingHom]
  have hmon : ((truncLogDerivPoly n).map (Int.castRingHom ℂ)).Monic :=
    (monic_truncLogDerivPoly hn).map _
  have hdeg1 : ((truncLogDerivPoly n).map (Int.castRingHom ℂ)).natDegree = n - 1 := by
    rw [(monic_truncLogDerivPoly hn).natDegree_map, natDegree_truncLogDerivPoly]
  rw [hcast, ← hdeg1, resultant_eq_prod_eval _ _ n
      (natDegree_map_le.trans (natDegree_intTruncLogPoly n).le) (IsAlgClosed.splits _),
    hmon.leadingCoeff, one_pow, one_mul, aroots_def]
  congr 1; refine Multiset.map_congr rfl fun θ _ ↦ ?_; rw [eval_map, aeval_def]; rfl

/-- Complex root-product expression for `P n` indexed by `1 ≤ k < n` using a primitive `n`-th
root of unity `ω`. -/
theorem P_coe_complex_eq_prod {n : ℕ} (hn : 1 ≤ n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    (P n : ℂ) = ∏ k ∈ Finset.Ico 1 n, aeval (ω ^ k) (intTruncLogPoly n) := by
  rw [P_coe_complex_eq_prod_aroots hn, aroots_truncLogDerivPoly_complex hn hω,
    Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl

/-- Rational discriminant formula for `truncLogPoly n` when `1 ≤ n`. -/
theorem discr_truncLogPoly {n : ℕ} (hn : 1 ≤ n) :
    (truncLogPoly n).discr =
      (-1) ^ (n * (n - 1) / 2) * ((n : ℚ) / (Nat.lcmUpto n : ℚ) ^ (n - 1)) * (P n : ℚ) := by
  have hdiscr := discr_eq_sign_mul_inv_leadingCoeff_mul_resultant
    (f := truncLogPoly n) (by rw [natDegree_truncLogPoly]; exact hn)
  rw [natDegree_truncLogPoly, leadingCoeff_truncLogPoly hn, one_div, inv_inv] at hdiscr
  have hL : (Nat.lcmUpto n : ℚ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n))
  have hres : (P n : ℚ) = (Nat.lcmUpto n : ℚ) ^ (n - 1) *
      (truncLogPoly n).resultant (truncLogPoly n).derivative n (n - 1) := by
    change (Int.castRingHom ℚ) (P n) = _
    rw [P_def, ← resultant_map_map, map_intTruncLogPoly_rat,
      map_truncLogDerivPoly_rat, resultant_C_mul_left]
  rw [hdiscr, show (truncLogPoly n).resultant (truncLogPoly n).derivative n (n - 1) =
    (P n : ℚ) / (Nat.lcmUpto n : ℚ) ^ (n - 1) by rw [hres, mul_div_cancel_left₀ _ hL]]; ring

private theorem aeval_intTruncLogPoly_complex (n : ℕ) (z : ℂ) :
    aeval z (intTruncLogPoly n) = (Nat.lcmUpto n : ℂ) * aeval z (truncLogPoly n) := by
  have h := congrArg (aeval z) (map_intTruncLogPoly_rat n)
  have hl : (aeval z) ((intTruncLogPoly n).map (Int.castRingHom ℚ)) =
      aeval z (intTruncLogPoly n) := by simp only [aeval_def, Polynomial.eval₂_map]; congr 1
  simpa [hl] using h

/-- Complex root-product formula for `(truncLogPoly n).discr` over
`(truncLogDerivPoly n).aroots ℂ`. -/
theorem discr_truncLogPoly_coe_complex_eq_prod_aroots {n : ℕ} (hn : 1 ≤ n) :
    ((truncLogPoly n).discr : ℂ) =
      (-1) ^ (n * (n - 1) / 2) * (n : ℂ) *
        ((truncLogDerivPoly n).aroots ℂ |>.map fun θ ↦ aeval θ (truncLogPoly n)).prod := by
  have hP : (P n : ℂ) = (Nat.lcmUpto n : ℂ) ^ (n - 1) *
      ((truncLogDerivPoly n).aroots ℂ |>.map fun θ ↦ aeval θ (truncLogPoly n)).prod := by
    rw [P_coe_complex_eq_prod_aroots hn,
      Multiset.map_congr rfl (fun θ _ ↦ aeval_intTruncLogPoly_complex n θ),
      Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      show ((truncLogDerivPoly n).aroots ℂ).card = n - 1 by
        rw [aroots_truncLogDerivPoly_complex hn (Complex.isPrimitiveRoot_exp n (by omega)),
          Multiset.card_map, Finset.card_val, Nat.card_Ico]]
  have hdiscr := congrArg (algebraMap ℚ ℂ) (discr_truncLogPoly hn)
  simp only [eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_intCast] at hdiscr
  rw [hdiscr, hP]
  field_simp [pow_ne_zero (n - 1) (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n) :
    (Nat.lcmUpto n : ℂ) ≠ 0)]

/-- Complex root-product formula for `(truncLogPoly n).discr` over `Finset.Ico 1 n` using a
primitive `n`-th root of unity `ω`. -/
theorem discr_truncLogPoly_coe_complex_eq_prod {n : ℕ} (hn : 1 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ((truncLogPoly n).discr : ℂ) =
      (-1) ^ (n * (n - 1) / 2) * (n : ℂ) *
        ∏ k ∈ Finset.Ico 1 n, aeval (ω ^ k) (truncLogPoly n) := by
  rw [discr_truncLogPoly_coe_complex_eq_prod_aroots hn, aroots_truncLogDerivPoly_complex hn hω,
    Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl

end Papers.arxiv_2401_14138
