module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
public import Papers.arxiv_2407_08437.BernoulliSincPolya
public import Papers.arxiv_2407_08437.Defs
public import Papers.arxiv_2407_08437.PowerSeriesIdentities
public import Papers.arxiv_2407_08437.PowerSeriesProducts
public import Papers.arxiv_2407_08437.QSeriesTrig
public import Papers.arxiv_2407_08437.ThetaGenFun
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Lambert Series Relations and Exponential Product Identities

This module establishes the Lambert series relations `\eqref{Sj}` and `\eqref{AA}`, the double
sum evaluations `\eqref{eq1}` and `\eqref{eq2}`, and the exponential generating function
identities `\eqref{identity1}`, `\eqref{keyidentity}`, and their $V_{2t}(q)$ analogues in
Section 3.3 of Amdeberhan, Ono, and Singh (`arXiv:2407.08437`).

## Main declarations

- `Papers.arxiv_2407_08437.lambertOddSeries_eq`,
  `Papers.arxiv_2407_08437.divisorSumSeries_odd_eq`: Lambert series identity `\eqref{Sj}`
  expressing $\mathbf{S}_{2r-1}(q)$ in terms of $E_{2r}(q)$.
- `Papers.arxiv_2407_08437.altLambertOddSeries_eq`: alternating Lambert series identity
  `\eqref{AA}` expressing $\mathbf{A}_{2r-1}(q)$ as
  $\mathbf{S}_{2r-1}(q) - 4^r \mathbf{S}_{2r-1}(q^2)$.
- `Papers.arxiv_2407_08437.cosDoubleSum`, `Papers.arxiv_2407_08437.coeffSwap_cosDoubleSum`,
  `Papers.arxiv_2407_08437.eq2_cosDoubleSum`: double-sum identities `\eqref{eq1}` and
  `\eqref{eq2}`.
- `Papers.arxiv_2407_08437.coeffSwap_uProd_eq_exp`,
  `Papers.arxiv_2407_08437.uGenSeriesR_eq_sin_mul_exp`: `\eqref{identity1}` and
  `\eqref{keyidentity}` for $U_{2t}(q)$.
- `Papers.arxiv_2407_08437.coeffSwap_vProdOne_eq_exp`,
  `Papers.arxiv_2407_08437.coeffSwap_vProdTwo_eq_exp`,
  `Papers.arxiv_2407_08437.vGenSeriesR_eq_cos_mul_exp_pair`: exponential product identities for
  $V_{2t}(q)$ (`main.tex` lines 693–711).

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 3.3: Equations
  `\eqref{Sj}` (lines 613–616), `\eqref{keyidentity}` (lines 622–625), `\eqref{identity1}`
  (lines 627–630), `\eqref{eq1}` (lines 635–638), `\eqref{eq2}` (lines 649–653), `\eqref{AA}`
  (lines 686–689), and the $V_{2t}$ exponential identities (lines 692–711).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

section LambertIdentities

/-- Equation `\eqref{Sj}` of `arXiv:2407.08437` (indexed by $r \ge 1$):
$\mathbf{S}_{2r-1}(q) = \frac{B_{2r}}{4r} (1 - E_{2r}(q))$. -/
theorem lambertOddSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] {r : ℕ} (hr : 1 ≤ r) :
    lambertOddSeries R r =
      C (algebraMap ℚ R (bernoulli (2 * r) / (4 * (r : ℚ)))) * (1 - eisensteinSeriesQ R r) := by
  rw [eisensteinSeriesQ_of_pos R (by omega), sub_sub_cancel, lambertOddSeries_def,
    ← mul_assoc, ← map_mul, ← map_mul]
  have hb : bernoulli (2 * r) ≠ 0 := Bernoulli.bernoulli_two_mul_ne_zero r
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : bernoulli (2 * r) / (4 * (r : ℚ)) * (4 * (r : ℚ) / bernoulli (2 * r)) = 1 := by
    field_simp [hb, hr0]
  rw [hq, map_one, map_one, one_mul]

/-- Equation `\eqref{Sj}` of `arXiv:2407.08437` for an arbitrary positive odd integer $j$:
$\mathbf{S}_j(q) = \frac{B_{j+1}}{2(j+1)} (1 - E_{j+1}(q))$. -/
theorem divisorSumSeries_odd_eq (R : Type*) [CommRing R] [Algebra ℚ R] {j : ℕ} (hj : Odd j) :
    (TauCeti.divisorSumSeries j : R⟦X⟧) =
      C (algebraMap ℚ R (bernoulli (j + 1) / (2 * ((j + 1 : ℕ) : ℚ)))) *
        (1 - eisensteinSeriesQ R ((j + 1) / 2)) := by
  obtain ⟨k, rfl⟩ := hj
  have hk : 1 ≤ k + 1 := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  have h4 : (4 : ℚ) * ((k + 1 : ℕ) : ℚ) = 2 * ((2 * k + 1 + 1 : ℕ) : ℚ) := by
    push_cast; ring
  have h := lambertOddSeries_eq R hk
  rw [lambertOddSeries_def, h1, h2, h4] at h
  rwa [hdiv]

private lemma coeff_expand_two_lambertOddSeries (R : Type*) [CommRing R] (r n : ℕ) :
    coeff n (expand 2 (NeZero.ne 2) (lambertOddSeries R r)) =
      ∑ d ∈ n.divisors.filter Even, ((d / 2 : ℕ) : R) ^ (2 * r - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lambertOddSeries_def, TauCeti.constantCoeff_divisorSumSeries]
  · by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      have hm0 : m ≠ 0 := by intro h; subst h; simp at hn
      rw [coeff_expand_mul, lambertOddSeries_def, TauCeti.coeff_divisorSumSeries,
        ArithmeticFunction.sigma_apply, Nat.cast_sum]
      simp_rw [Nat.cast_pow]
      refine Finset.sum_nbij' (fun k : ℕ ↦ 2 * k) (fun d : ℕ ↦ d / 2) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Nat.mem_divisors] at hk
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left 2 hk.1, hn⟩, even_two_mul k⟩
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        have h2d : 2 ∣ d := even_iff_two_dvd.mp hd.2
        have hd_div : d = 2 * (d / 2) := (Nat.mul_div_cancel' h2d).symm
        have hk_dvd : d / 2 ∣ m := by
          obtain ⟨q, hq⟩ := hd.1.1
          rw [hd_div] at hq
          exact ⟨q, by nlinarith⟩
        exact Nat.mem_divisors.mpr ⟨hk_dvd, hm0⟩
      · intro k _; exact Nat.mul_div_right k (by decide)
      · intro d hd; obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hd).2; omega
      · intro k _; rw [Nat.mul_div_right k (by decide)]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
      symm
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨k, hk⟩ := hd.2
      exact absurd (dvd_trans ⟨k, by omega⟩ hd.1.1) h2

/-- Equation `\eqref{AA}` of `arXiv:2407.08437` ($r \ge 1$):
$\mathbf{A}_{2r-1}(q) = \mathbf{S}_{2r-1}(q) - 4^r \mathbf{S}_{2r-1}(q^2)$. -/
theorem altLambertOddSeries_eq (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    altLambertOddSeries R r =
      lambertOddSeries R r - C ((4 : R) ^ r) * expand 2 (NeZero.ne 2) (lambertOddSeries R r) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [altLambertOddSeries_def, lambertOddSeries_def, TauCeti.constantCoeff_divisorSumSeries]
  · rw [map_sub, coeff_C_mul, altLambertOddSeries_def, coeff_lambertSeries,
      lambertOddSeries_def, TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_apply,
      Nat.cast_sum, ← lambertOddSeries_def, coeff_expand_two_lambertOddSeries, Finset.mul_sum]
    simp_rw [Nat.cast_pow]
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not n.divisors Even]
    conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not n.divisors Even]
    have hodd :
        (∑ d ∈ n.divisors.filter (fun d ↦ ¬ Even d),
            (-1 : R) ^ (d - 1) * (d : R) ^ (2 * r - 1)) =
          ∑ d ∈ n.divisors.filter (fun d ↦ ¬ Even d), (d : R) ^ (2 * r - 1) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hn)
      have hev : Even (d - 1) := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hd.2
        exact ⟨k, by omega⟩
      rw [hev.neg_one_pow, one_mul]
    have hev :
        (∑ d ∈ n.divisors.filter Even, (-1 : R) ^ (d - 1) * (d : R) ^ (2 * r - 1)) =
          (∑ d ∈ n.divisors.filter Even, (d : R) ^ (2 * r - 1)) -
            ∑ d ∈ n.divisors.filter Even, (4 : R) ^ r * ((d / 2 : ℕ) : R) ^ (2 * r - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hn)
      obtain ⟨k, hk⟩ := hd.2
      have hdk : d = 2 * k := by omega
      have hodd1 : Odd (d - 1) := ⟨k - 1, by omega⟩
      have h4pow : (4 : R) ^ r * ((d / 2 : ℕ) : R) ^ (2 * r - 1) = 2 * (d : R) ^ (2 * r - 1) := by
        have hdiv : d / 2 = k := by omega
        rw [hdiv, hdk, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
          show (4 : R) ^ r = (2 : R) ^ (2 * r) by
            rw [show (4 : R) = (2 : R) ^ 2 by norm_num, ← pow_mul]]
        have hexp : (2 : R) ^ (2 * r) = (2 : R) ^ (2 * r - 1) * 2 := by
          rw [← pow_succ, show (2 * r - 1) + 1 = 2 * r by omega]
        rw [hexp]
        ring
      rw [hodd1.neg_one_pow, neg_one_mul, h4pow]
      ring
    rw [hodd, hev]
    ring

end LambertIdentities

section PowerSeriesLogHelpers

private lemma subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {a b : A⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp A).subst (a + b) = (exp A).subst a * (exp A).subst b := by
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  have hcc1 : constantCoeff ((exp A).subst (a + b)) = 1 := constantCoeff_subst_exp hab
  have hcc2 : constantCoeff ((exp A).subst a * (exp A).subst b) = 1 := by
    rw [map_mul, constantCoeff_subst_exp ha, constantCoeff_subst_exp hb, mul_one]
  rw [← logOf_inj hcc1 hcc2, logOf_mul (constantCoeff_subst_exp ha) (constantCoeff_subst_exp hb),
    logOf_subst_exp hab, logOf_subst_exp ha, logOf_subst_exp hb]

private lemma subst_exp_neg_mul {A : Type*} [CommRing A] [Algebra ℚ A] {a : A⟦X⟧}
    (ha : constantCoeff a = 0) :
    (exp A).subst a * (exp A).subst (-a) = 1 := by
  have hneg : constantCoeff (-a) = 0 := by rw [map_neg, ha, neg_zero]
  rw [← subst_exp_add ha hneg, add_neg_cancel]
  exact subst_zero_eq_C_constantCoeff.trans (by simp [constantCoeff_exp])

private lemma logOf_expand {A : Type*} [CommRing A] [Algebra ℚ A] {p : ℕ} (hp : p ≠ 0)
    {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    logOf (expand p hp f) = expand p hp (logOf f) := by
  have hcc0 : constantCoeff (logOf f) = 0 := constantCoeff_logOf hf
  have hexp_cc : constantCoeff (expand p hp (logOf f)) = 0 := by
    rw [constantCoeff_expand, hcc0]
  have hsub' := expand_subst p hp (HasSubst.of_constantCoeff_zero' hcc0) (exp A)
  change expand p hp ((exp A).subst (logOf f)) = (exp A).subst (expand p hp (logOf f)) at hsub'
  rw [subst_exp_logOf hf] at hsub'
  have hlog := congrArg logOf hsub'
  rwa [logOf_subst_exp hexp_cc] at hlog

private lemma map_logOf_self {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →+* B) {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    PowerSeries.map φ (logOf f) = logOf (PowerSeries.map φ f) := by
  have hf1 : constantCoeff (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
  have hms := PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hf1) (h := φ) (log A)
  change PowerSeries.map φ ((log A).subst (f - 1)) =
    (PowerSeries.map φ (log A)).subst (PowerSeries.map φ (f - 1)) at hms
  rw [logOf_eq, logOf_eq, hms, map_sub, map_one, map_log φ]

private lemma coeff_logOf_eq_of_X_pow_dvd_sub {A : Type*} [CommRing A] [Algebra ℚ A]
    {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    {n : ℕ} (hdvd : (X : A⟦X⟧) ^ (n + 1) ∣ f - g) :
    coeff n (logOf f) = coeff n (logOf g) := by
  have hf1 : constantCoeff (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
  have hg1 : constantCoeff (g - 1) = 0 := by rw [map_sub, hg, map_one, sub_self]
  have hsubf := HasSubst.of_constantCoeff_zero' hf1
  have hsubg := HasSubst.of_constantCoeff_zero' hg1
  rw [logOf_eq, logOf_eq, coeff_subst' hsubf, coeff_subst' hsubg]
  have hpow0 : ∀ (h : A⟦X⟧), constantCoeff h = 0 → ∀ d : ℕ, n + 1 ≤ d → coeff n (h ^ d) = 0 := by
    intro h hh d hd
    have hX : (X : A⟦X⟧) ∣ h := X_dvd_iff.mpr hh
    have hXd : (X : A⟦X⟧) ^ (n + 1) ∣ h ^ d :=
      dvd_trans (pow_dvd_pow (X : A⟦X⟧) hd) (pow_dvd_pow_of_dvd hX d)
    exact X_pow_dvd_iff.mp hXd n (Nat.lt_succ_self n)
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ (fun d hd ↦ by
        simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
        by_contra h
        exact hd (by rw [hpow0 (f - 1) hf1 d (by omega), smul_zero])),
      finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ (fun d hd ↦ by
        simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
        by_contra h
        exact hd (by rw [hpow0 (g - 1) hg1 d (by omega), smul_zero]))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hdvd1 : (X : A⟦X⟧) ^ (n + 1) ∣ (f - 1) - (g - 1) := by
    rwa [show (f - 1) - (g - 1) = f - g by ring]
  have hdvd_pow : (X : A⟦X⟧) ^ (n + 1) ∣ (f - 1) ^ d - (g - 1) ^ d :=
    dvd_trans hdvd1 (sub_dvd_pow_sub_pow (f - 1) (g - 1) d)
  have hceq : coeff n ((f - 1) ^ d) = coeff n ((g - 1) ^ d) := by
    have h0 : coeff n ((f - 1) ^ d - (g - 1) ^ d) = 0 :=
      X_pow_dvd_iff.mp hdvd_pow n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hceq]

private lemma constantCoeff_tprod_eq_one_of_dvd {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {f : ℕ → A⟦X⟧}
    (hf : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1)
    (hc : ∀ i, constantCoeff (f i) = 1) :
    constantCoeff (∏' i : ℕ, f i) = 1 := by
  choose B hB using hf
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (B d))
    fun d i hi ↦ hB d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [hp.tprod_eq, ← coeff_zero_eq_constantCoeff, coeff_mk, coeff_zero_eq_constantCoeff, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ hc i

private lemma dvd_finset_prod_sub_one {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) {f : ι → A⟦X⟧} {d : ℕ} (hf : ∀ i ∈ s, (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) :
    (X : A⟦X⟧) ^ (d + 1) ∣ (∏ i ∈ s, f i) - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, show f a * (∏ r ∈ t, f r) - 1 =
      (f a - 1) * (∏ r ∈ t, f r) + ((∏ r ∈ t, f r) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hf a (Finset.mem_cons_self a t)) _)
      (ih fun r hr ↦ hf r (Finset.mem_cons_of_mem hr))

private lemma X_pow_dvd_tprod_sub_prod_range {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {f : ℕ → A⟦X⟧}
    (hf : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1)
    {n N : ℕ} (hN : ∀ i, N ≤ i → (X : A⟦X⟧) ^ (n + 1) ∣ f i - 1) :
    (X : A⟦X⟧) ^ (n + 1) ∣ (∏' i : ℕ, f i) - ∏ i ∈ Finset.range N, f i := by
  choose B hB using hf
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (max N (B d)))
    fun d i hi ↦ hB d i (le_trans (le_max_right N (B d))
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, hp.tprod_eq, coeff_mk]
  let s₁ := Finset.range N
  let s₂ := Finset.range (max N (B k))
  have hs : s₁ ⊆ s₂ := Finset.range_mono (le_max_left N (B k))
  have hprod : ∏ i ∈ s₂, f i = (∏ i ∈ s₁, f i) * ∏ i ∈ s₂ \ s₁, f i :=
    (Finset.prod_sdiff hs).symm.trans (mul_comm _ _)
  have htail : (X : A⟦X⟧) ^ (k + 1) ∣ (∏ i ∈ s₂ \ s₁, f i) - 1 :=
    dvd_finset_prod_sub_one (s₂ \ s₁) fun i hi ↦
      dvd_trans (pow_dvd_pow (X : A⟦X⟧) hk)
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)))
  have hdvd : (X : A⟦X⟧) ^ (k + 1) ∣ (∏ i ∈ s₂, f i) - ∏ i ∈ s₁, f i := by
    rw [hprod, show (∏ i ∈ s₁, f i) * (∏ i ∈ s₂ \ s₁, f i) - ∏ i ∈ s₁, f i =
      (∏ i ∈ s₁, f i) * ((∏ i ∈ s₂ \ s₁, f i) - 1) by ring]
    exact dvd_mul_of_dvd_right htail _
  exact X_pow_dvd_iff.mp hdvd k (Nat.lt_succ_self k)

private lemma coeff_logOf_tprod {A : Type*} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
    [T2Space A] {f : ℕ → A⟦X⟧} (hc : ∀ i, constantCoeff (f i) = 1)
    (hf : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1)
    {n N : ℕ} (hN : ∀ i, N ≤ i → (X : A⟦X⟧) ^ (n + 1) ∣ f i - 1) :
    coeff n (logOf (∏' i : ℕ, f i)) = ∑ i ∈ Finset.range N, coeff n (logOf (f i)) := by
  have hcc_tp : constantCoeff (∏' i : ℕ, f i) = 1 := constantCoeff_tprod_eq_one_of_dvd hf hc
  have hcc_prod : constantCoeff (∏ i ∈ Finset.range N, f i) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i
  rw [coeff_logOf_eq_of_X_pow_dvd_sub hcc_tp hcc_prod (X_pow_dvd_tprod_sub_prod_range hf hN)]
  have hlog_prod : ∀ M : ℕ,
      logOf (∏ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, logOf (f i) := by
    intro M
    induction M with
    | zero => simp [logOf_one]
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
      exact logOf_mul (by rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i) (hc M)
  rw [hlog_prod N, map_sum]

private lemma coeffSwap_subst_exp (R : Type*) [CommRing R] [Algebra ℚ R] {g : (R⟦X⟧)⟦X⟧}
    (hg1 : constantCoeff g = 0) (hg2 : constantCoeff (coeffSwap R g) = 0) :
    coeffSwap R ((exp (R⟦X⟧)).subst g) = (exp (R⟦X⟧)).subst (coeffSwap R g) := by
  have hsub1 := HasSubst.of_constantCoeff_zero' hg1
  have hsub2 := HasSubst.of_constantCoeff_zero' hg2
  ext i j
  rw [coeff_coeff_coeffSwap, coeff_subst' hsub1, coeff_subst' hsub2]
  have hpow1 : ∀ d : ℕ, j + 1 ≤ d → coeff j (g ^ d) = 0 := fun d hd ↦ by
    have hXg : (X : (R⟦X⟧)⟦X⟧) ∣ g := X_dvd_iff.mpr hg1
    exact X_pow_dvd_iff.mp (dvd_trans (pow_dvd_pow _ hd) (pow_dvd_pow_of_dvd hXg d)) j
      (Nat.lt_succ_self j)
  have hpow2 : ∀ d : ℕ, i + 1 ≤ d → coeff i ((coeffSwap R g) ^ d) = 0 := fun d hd ↦ by
    have hXg : (X : (R⟦X⟧)⟦X⟧) ∣ coeffSwap R g := X_dvd_iff.mpr hg2
    exact X_pow_dvd_iff.mp (dvd_trans (pow_dvd_pow _ hd) (pow_dvd_pow_of_dvd hXg d)) i
      (Nat.lt_succ_self i)
  have hsupp1 : Function.HasFiniteSupport fun d ↦ coeff d (exp (R⟦X⟧)) • coeff j (g ^ d) :=
    (Finset.range (max i j + 1)).finite_toSet.subset fun d hd ↦ by
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
      by_contra h
      exact hd (by rw [hpow1 d (by omega), smul_zero])
  have hsupp2 :
      Function.HasFiniteSupport fun d ↦ coeff d (exp (R⟦X⟧)) • coeff i ((coeffSwap R g) ^ d) :=
    (Finset.range (max i j + 1)).finite_toSet.subset fun d hd ↦ by
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
      by_contra h
      exact hd (by rw [hpow2 d (by omega), smul_zero])
  rw [map_finsum _ hsupp1, map_finsum _ hsupp2,
    finsum_eq_sum_of_support_subset (s := Finset.range (max i j + 1)) _ (fun d hd ↦ by
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
      by_contra h
      exact hd (by rw [hpow1 d (by omega), smul_zero, map_zero])),
    finsum_eq_sum_of_support_subset (s := Finset.range (max i j + 1)) _ (fun d hd ↦ by
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
      by_contra h
      exact hd (by rw [hpow2 d (by omega), smul_zero, map_zero]))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcexp : coeff d (exp (R⟦X⟧)) = C (algebraMap ℚ R (d.factorial : ℚ)⁻¹) := by
    rw [coeff_exp, one_div, PowerSeries.algebraMap_apply]
  rw [Algebra.smul_def, Algebra.smul_def, hcexp, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_C_mul, coeff_C_mul, ← map_pow (coeffSwap R), coeff_coeff_coeffSwap]

private lemma coeffSwap_map_rescale (R : Type*) [CommRing R] (c : R)
    (f : (R⟦X⟧)⟦X⟧) :
    coeffSwap R (PowerSeries.map (PowerSeries.rescale c) f) =
      PowerSeries.rescale (C c) (coeffSwap R f) := by
  ext m d
  rw [coeff_coeff_coeffSwap, coeff_map, coeff_rescale, coeff_rescale, ← map_pow C,
    coeff_C_mul, coeff_coeff_coeffSwap]

private lemma coeffSwap_expand (R : Type*) [CommRing R] {p : ℕ} (hp : p ≠ 0) (f : (R⟦X⟧)⟦X⟧) :
    coeffSwap R (expand p hp f) = PowerSeries.map (expand p hp).toRingHom (coeffSwap R f) := by
  ext m d
  rw [coeff_coeff_coeffSwap, coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_expand, coeff_expand]
  split_ifs with hpd
  · rw [coeff_coeff_coeffSwap]
  · simp

private lemma rescale_subst_exp_local {A : Type*} [CommRing A] [Algebra ℚ A] (c : A)
    {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    PowerSeries.rescale c ((exp A).subst g) = (exp A).subst (PowerSeries.rescale c g) := by
  have hc : HasSubst (c • (X : A⟦X⟧)) := HasSubst.of_constantCoeff_zero' (by simp)
  have hg' : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hg' hc,
    ← PowerSeries.rescale_eq_subst]

private lemma map_tprod_dvd_sub_one {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] (φ : A →+* B)
    {f : ℕ → A⟦X⟧} (hf : ∀ d, ∃ B₀, ∀ i, B₀ ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) :
    PowerSeries.map φ (∏' i : ℕ, f i) = ∏' i : ℕ, PowerSeries.map φ (f i) := by
  refine PowerSeries.ext fun d ↦ ?_
  choose B₀ hB₀ using hf
  have h1 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B₀ k))
    fun k i hi ↦ hB₀ k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  have h2 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := B) (fun k ↦ Finset.range (B₀ k))
    fun k i hi ↦ by
      obtain ⟨q, hq⟩ := hB₀ k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
      exact ⟨PowerSeries.map φ q, by
        simpa only [map_sub, map_one, map_mul, map_pow, PowerSeries.map_X] using
          congrArg (PowerSeries.map φ) hq⟩
  rw [h1.tprod_eq, h2.tprod_eq, coeff_map, coeff_mk, coeff_mk, ← map_prod, coeff_map]

private lemma coeff_tprod_eq_coeff_prod_range_local {A : Type*} [CommRing A]
    [TopologicalSpace A] [T2Space A] {f : ℕ → A⟦X⟧}
    (hf : ∀ d, ∃ B₀, ∀ i, B₀ ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1)
    {d N : ℕ} (hN : ∀ i, N ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) :
    coeff d (∏' i : ℕ, f i) = coeff d (∏ i ∈ Finset.range N, f i) := by
  have hdvd := X_pow_dvd_tprod_sub_prod_range hf hN
  have h0 := X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma expand_tprod_dvd_sub_one {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {p : ℕ} (hp : p ≠ 0) {f : ℕ → A⟦X⟧}
    (hf : ∀ d, ∃ B₀, ∀ i, B₀ ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) :
    expand p hp (∏' i : ℕ, f i) = ∏' i : ℕ, expand p hp (f i) := by
  have hfe : ∀ d, ∃ B₀, ∀ i, B₀ ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ expand p hp (f i) - 1 := by
    intro d
    obtain ⟨B₀, hB₀⟩ := hf d
    refine ⟨B₀, fun i hi ↦ ?_⟩
    obtain ⟨q, hq⟩ := hB₀ i hi
    have h1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    have hdvd : (X : A⟦X⟧) ^ (d + 1) ∣ (X : A⟦X⟧) ^ (p * (d + 1)) :=
      pow_dvd_pow _ (Nat.le_mul_of_pos_left _ h1)
    have hq' := congrArg (expand p hp) hq
    rw [map_sub, map_one, map_mul, map_pow, expand_X, ← pow_mul] at hq'
    exact dvd_trans hdvd ⟨expand p hp q, hq'⟩
  have hf' := hf
  have hfe' := hfe
  choose B₀ hB₀ using hf'
  choose B₁ hB₁ using hfe'
  refine PowerSeries.ext fun d ↦ ?_
  rw [coeff_expand]
  split_ifs with hpd
  · obtain ⟨m, rfl⟩ := hpd
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp)]
    let N := max (B₀ m) (B₁ (p * m))
    rw [coeff_tprod_eq_coeff_prod_range_local hf (N := N) fun i hi ↦
        hB₀ m i (le_trans (le_max_left _ _) hi),
      coeff_tprod_eq_coeff_prod_range_local hfe (N := N) fun i hi ↦
        hB₁ (p * m) i (le_trans (le_max_right _ _) hi),
      ← map_prod, coeff_expand_mul]
  · rw [coeff_tprod_eq_coeff_prod_range_local hfe (N := B₁ d) (hB₁ d), ← map_prod,
      coeff_expand_of_not_dvd p hp _ hpd]

private lemma tprod_even_mul_tprod_odd {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f : ℕ → A⟦X⟧} (hf : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f i - 1) :
    (∏' j : ℕ, f j) = (∏' j : ℕ, f (2 * j)) * (∏' j : ℕ, f (2 * j + 1)) := by
  have hf_even : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f (2 * i) - 1 := fun d ↦ by
    obtain ⟨B, hB⟩ := hf d; exact ⟨B, fun i hi ↦ hB (2 * i) (by omega)⟩
  have hf_odd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : A⟦X⟧) ^ (d + 1) ∣ f (2 * i + 1) - 1 := fun d ↦ by
    obtain ⟨B, hB⟩ := hf d; exact ⟨B, fun i hi ↦ hB (2 * i + 1) (by omega)⟩
  rw [PowerSeries.tprod_mul_tprod hf_even hf_odd]
  refine PowerSeries.ext fun d ↦ ?_
  have hf' := hf
  choose B hB using hf'
  let N := B d + 1
  have hprod_split : ∀ M : ℕ,
      (∏ j ∈ Finset.range (2 * M), f j) = ∏ j ∈ Finset.range M, (f (2 * j) * f (2 * j + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]
  rw [coeff_tprod_eq_coeff_prod_range_local hf (N := 2 * N) fun i hi ↦ hB d i (by omega),
    hprod_split N]
  symm
  refine coeff_tprod_eq_coeff_prod_range_local (fun n ↦ by
    obtain ⟨B₀, hB₀⟩ := hf n
    exact ⟨B₀, fun i hi ↦ by
      rw [show f (2 * i) * f (2 * i + 1) - 1 =
        (f (2 * i) - 1) * f (2 * i + 1) + (f (2 * i + 1) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hB₀ (2 * i) (by omega)) _)
        (hB₀ (2 * i + 1) (by omega))⟩) (N := N) fun i hi ↦ by
    rw [show f (2 * i) * f (2 * i + 1) - 1 =
      (f (2 * i) - 1) * f (2 * i + 1) + (f (2 * i + 1) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB d (2 * i) (by omega)) _)
      (hB d (2 * i + 1) (by omega))

private lemma map_ringInverse_of_isUnit {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {u : A} (hu : IsUnit u) :
    φ (Ring.inverse u) = Ring.inverse (φ u) :=
  (hu.map φ).mul_left_cancel
    (by rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one, Ring.mul_inverse_cancel _ (hu.map φ)])

private lemma sum_filter_range_dvd_eq_sum_divisors {M : Type*} [AddCommMonoid M]
    {n : ℕ} (hn : n ≠ 0) (g : ℕ → M) :
    ∑ j ∈ (Finset.range n).filter (fun j ↦ j + 1 ∣ n), g (n / (j + 1)) =
      ∑ k ∈ n.divisors, g k := by
  refine Finset.sum_nbij' (fun j ↦ n / (j + 1)) (fun k ↦ n / k - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hj.2, hn⟩
  · intro k hk
    rw [Nat.mem_divisors] at hk
    have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk.1 (Nat.pos_of_ne_zero hn)
    have hdiv_pos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hk.1) hk1
    have hdiv_le : n / k ≤ n := Nat.div_le_self n k
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hdiv_pos]
    exact Nat.div_dvd_of_dvd hk.1
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hdiv : n / (n / (j + 1)) = j + 1 := Nat.div_div_self hj.2 hn
    omega
  · intro k hk
    rw [Nat.mem_divisors] at hk
    have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk.1 (Nat.pos_of_ne_zero hn)
    have hdiv_pos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hk.1) hk1
    rw [Nat.sub_add_cancel hdiv_pos]
    exact Nat.div_div_self hk.1 hn
  · intro j _; rfl

end PowerSeriesLogHelpers

section DoubleSumAndUExponential

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $q$-product factor appearing in `Theorem \ref{PowerSeriesIdentities}` (1):
$\prod_{j \ge 1} \left(1 + \frac{4\sin^2(Y) q^j}{(1 - q^j)^2}\right)$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
noncomputable def uProdSeries [TopologicalSpace R] : (R⟦X⟧)⟦X⟧ :=
  ∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
    Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))

theorem uProdSeries_def [TopologicalSpace R] :
    uProdSeries R = ∏' j : ℕ, (1 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
      Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) := by
  rw [uProdSeries]

/-- Bivariate double sum $\sum_{j, k \ge 1} \frac{q^{kj} \cos(2kY)}{k}$ represented in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
noncomputable def cosDoubleSum : (R⟦X⟧)⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else
    ∑ k ∈ n.divisors, algebraMap ℚ R (k : ℚ)⁻¹ • cosScaled R (2 * k)

theorem cosDoubleSum_def :
    cosDoubleSum R = mk fun n ↦ if n = 0 then 0 else
      ∑ k ∈ n.divisors, algebraMap ℚ R (k : ℚ)⁻¹ • cosScaled R (2 * k) := by
  rw [cosDoubleSum]

@[simp]
theorem constantCoeff_cosDoubleSum : constantCoeff (cosDoubleSum R) = 0 := by
  simp [cosDoubleSum_def]

/-- Bivariate Lambert-expanded form `\eqref{eq1}` of `cosDoubleSum` in
$(R\llbracket q \rrbracket)\llbracket Y \rrbracket$:
$-\log(q)_\infty + \sum_{r \ge 1} \frac{\mathbf{S}_{2r-1}(q)}{(2r)!} (-4Y^2)^r$. -/
noncomputable def cosDoubleSumExponent : (R⟦X⟧)⟦X⟧ :=
  mk fun m ↦
    if m = 0 then -logOf (pentagonalSeries R)
    else if Even m then
      C (algebraMap ℚ R ((-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) * lambertOddSeries R (m / 2)
    else 0

theorem cosDoubleSumExponent_def :
    cosDoubleSumExponent R = mk fun m ↦
      if m = 0 then -logOf (pentagonalSeries R)
      else if Even m then
        C (algebraMap ℚ R ((-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) * lambertOddSeries R (m / 2)
      else 0 := by
  rw [cosDoubleSumExponent]

/-- Exponential argument $-2 \sum_{r \ge 1} \frac{\mathbf{S}_{2r-1}(q)}{(2r)!} (-4Y^2)^r$ in
$(R\llbracket q \rrbracket)\llbracket Y \rrbracket$. -/
noncomputable def uExpSeries : (R⟦X⟧)⟦X⟧ :=
  mk fun m ↦ if Even m ∧ 2 ≤ m then
    C (algebraMap ℚ R (-2 * (-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) * lambertOddSeries R (m / 2)
  else 0

theorem uExpSeries_def :
    uExpSeries R = mk fun m ↦ if Even m ∧ 2 ≤ m then
      C (algebraMap ℚ R (-2 * (-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) * lambertOddSeries R (m / 2)
    else 0 := by
  rw [uExpSeries]

@[simp]
theorem constantCoeff_uExpSeries : constantCoeff (uExpSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, uExpSeries_def, coeff_mk]
  simp

private lemma coeff_logOf_one_sub_X_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    {m n : ℕ} (hm : m ≠ 0) (_hn : n ≠ 0) :
    coeff n (logOf (1 - (X : A⟦X⟧) ^ m)) =
      if m ∣ n then -algebraMap ℚ A (((n / m : ℕ) : ℚ)⁻¹) else 0 := by
  have h1 : (1 - (X : A⟦X⟧) ^ m) = expand m hm (1 - C (1 : A) * X) := by
    rw [map_sub, map_one, map_mul, expand_C, expand_X, map_one, one_mul]
  rw [h1, logOf_expand hm (by simp), logOf_one_sub_C_mul_X, coeff_expand]
  split_ifs with hd
  · rw [coeff_mk, one_pow, Algebra.smul_def]
    ring
  · rfl

private lemma coeff_logOf_pentagonalSeries (n : ℕ) :
    coeff n (logOf (pentagonalSeries R)) =
      if n = 0 then 0 else -∑ k ∈ n.divisors, algebraMap ℚ R (k : ℚ)⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [constantCoeff_logOf (constantCoeff_pentagonalSeries R)]
  · rw [ite_eq_right hn]
    let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    rw [← WithPiTopology.tprod_one_sub_X_pow]
    have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (i + 1)) - 1 :=
      fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
    rw [coeff_logOf_tprod (fun _ ↦ by simp) hdvd (n := n) (N := n) fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow _ (by omega))]
    simp_rw [coeff_logOf_one_sub_X_pow (Nat.add_one_ne_zero _) hn]
    rw [← Finset.sum_filter, Finset.sum_neg_distrib]
    congr 1
    rw [← sum_filter_range_dvd_eq_sum_divisors hn]

private lemma coeff_two_mul_cosScaled (k r : ℕ) :
    coeff (2 * r) (cosScaled R (2 * k)) =
      algebraMap ℚ R ((-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) * ((k : R) ^ (2 * r)) := by
  rw [cosScaled_def, coeff_rescale, PowerSeries.cos, coeff_mk,
    ite_eq_left (even_two_mul r), Nat.mul_div_right r (by decide),
    Nat.cast_mul, Nat.cast_ofNat, mul_pow,
    show (2 : R) ^ (2 * r) = algebraMap ℚ R ((4 : ℚ) ^ r) by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, map_pow, map_ofNat],
    show (algebraMap ℚ R ((4 : ℚ) ^ r) * (k : R) ^ (2 * r)) *
        algebraMap ℚ R ((-1 : ℚ) ^ r / ((2 * r).factorial : ℚ)) =
      (algebraMap ℚ R ((4 : ℚ) ^ r) * algebraMap ℚ R ((-1 : ℚ) ^ r / ((2 * r).factorial : ℚ))) *
        (k : R) ^ (2 * r) by ring,
    ← map_mul]
  congr 1
  congr 1
  have hneg4 : (-4 : ℚ) ^ r = (-1 : ℚ) ^ r * (4 : ℚ) ^ r := by
    rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by norm_num, mul_pow]
  rw [hneg4]
  ring

/-- Equation `\eqref{eq1}` of `arXiv:2407.08437`:
$\sum_{j, k \ge 1} \frac{q^{kj} \cos(2kY)}{k} = -\log(q)_\infty +
\sum_{r \ge 1} \frac{\mathbf{S}_{2r-1}(q)}{(2r)!} (-4Y^2)^r$. -/
theorem coeffSwap_cosDoubleSum :
    coeffSwap R (cosDoubleSum R) = cosDoubleSumExponent R := by
  ext m n
  rw [coeff_coeff_coeffSwap, cosDoubleSum_def, cosDoubleSumExponent_def, coeff_mk, coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ite_eq_left rfl, map_neg, coeff_logOf_pentagonalSeries]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, neg_neg, map_sum, coeff_smul, coeff_zero_eq_constantCoeff,
        constantCoeff_cosScaled, smul_eq_mul, mul_one]
  · rw [ite_eq_right hm]
    rcases Nat.even_or_odd m with hev | hodd
    · rw [ite_eq_left hev]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [lambertOddSeries_def, TauCeti.constantCoeff_divisorSumSeries]
      · rw [ite_eq_right hn, coeff_C_mul, lambertOddSeries_def, TauCeti.coeff_divisorSumSeries,
          ArithmeticFunction.sigma_apply, Nat.cast_sum, map_sum, Finset.mul_sum]
        simp_rw [Nat.cast_pow]
        obtain ⟨r, rfl⟩ := hev
        have hr1 : 1 ≤ r := by omega
        rw [show r + r = 2 * r by omega, Nat.mul_div_right r (by decide)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 (Nat.pos_of_ne_zero hn)
        have hterm : algebraMap ℚ R (k : ℚ)⁻¹ *
            (algebraMap ℚ R ((-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) * (k : R) ^ (2 * r)) =
            algebraMap ℚ R ((-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) * (k : R) ^ (2 * r - 1) := by
          have hkpow : (k : R) ^ (2 * r) * algebraMap ℚ R (k : ℚ)⁻¹ = (k : R) ^ (2 * r - 1) := by
            conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
            rw [mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one, mul_one]
          rw [← hkpow]
          ring
        rw [coeff_smul, coeff_two_mul_cosScaled R k r, smul_eq_mul, hterm]
    · have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
      rw [ite_eq_right hne, map_zero]
      split_ifs with hn
      · simp
      · rw [map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [coeff_smul, cosScaled_def, coeff_rescale, PowerSeries.cos, coeff_mk,
          ite_eq_right hne, mul_zero, smul_zero]

private lemma cos_two_mul_rec (k : ℕ) :
    2 * cosScaled R (2 * (k + 2)) =
      (2 * cosScaled R 2) * (2 * cosScaled R (2 * (k + 1))) - 1 * (2 * cosScaled R (2 * k)) := by
  have h := two_cos_mul_cos R ((2 * (k + 1) : ℕ) : R) (2 : R)
  have h1 : PowerSeries.rescale ((2 * (k + 1) : ℕ) : R) (PowerSeries.cos R) =
      cosScaled R (2 * (k + 1)) := (cosScaled_def R (2 * (k + 1))).symm
  have h2 : PowerSeries.rescale (2 : R) (PowerSeries.cos R) = cosScaled R 2 := by
    rw [cosScaled_def, Nat.cast_ofNat]
  have hadd : PowerSeries.rescale (((2 * (k + 1) : ℕ) : R) + 2) (PowerSeries.cos R) =
      cosScaled R (2 * (k + 2)) := by
    rw [cosScaled_def, show ((2 * (k + 1) : ℕ) : R) + 2 = ((2 * (k + 2) : ℕ) : R) by
      push_cast; ring]
  have hsub : PowerSeries.rescale (((2 * (k + 1) : ℕ) : R) - 2) (PowerSeries.cos R) =
      cosScaled R (2 * k) := by
    rw [cosScaled_def, show ((2 * (k + 1) : ℕ) : R) - 2 = ((2 * k : ℕ) : R) by
      push_cast; ring]
  rw [h1, h2, hadd, hsub] at h
  linear_combination -2 * h

private lemma logOf_quad_factor_coeff (m n : ℕ) (hm : m ≠ 0) (_hn : n ≠ 0) :
    coeff n (logOf (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ m +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * m))) =
      if m ∣ n then
        (-2 : R⟦X⟧) * (algebraMap ℚ R (((n / m : ℕ) : ℚ)⁻¹) • cosScaled R (2 * (n / m)))
      else 0 := by
  have hquad : (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ m + (X : (R⟦X⟧)⟦X⟧) ^ (2 * m)) =
      expand m hm (1 - C (2 * cosScaled R 2) * X + C (1 : R⟦X⟧) * X ^ 2) := by
    simp only [map_add, map_sub, map_one, map_mul, map_pow, expand_C, expand_X, one_mul,
      ← pow_mul, mul_comm m 2]
  have hlog := logOf_one_sub_C_mul_X_add_C_mul_X_sq (2 * cosScaled R 2) (1 : R⟦X⟧)
    (t := fun k ↦ 2 * cosScaled R (2 * k)) (by simp) (by simp) (cos_two_mul_rec R)
  rw [hquad, logOf_expand hm (by simp), hlog, coeff_expand]
  split_ifs with hd
  · rw [coeff_mk, Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  · rfl

section TopologicalU

variable [TopologicalSpace R] [T2Space R]

omit [TopologicalSpace R] [T2Space R] in
private lemma dvd_u_quad_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 := by
  refine ⟨d + 1, fun i hi ↦ ?_⟩
  rw [show (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) +
      (X : (R⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 =
    (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) * (-C (2 * cosScaled R 2) + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) by
      rw [two_mul (i + 1), pow_add]; ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private lemma logOf_tprod_u_quad :
    logOf (∏' j : ℕ, (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) =
      C (-2 : R⟦X⟧) * cosDoubleSum R := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hcc : constantCoeff (∏' j : ℕ, (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) = 1 :=
      constantCoeff_tprod_eq_one_of_dvd (dvd_u_quad_factor R) fun j ↦ by simp
    rw [coeff_zero_eq_constantCoeff, constantCoeff_logOf hcc,
      map_mul, constantCoeff_cosDoubleSum, mul_zero]
  · rw [coeff_logOf_tprod (fun j ↦ by simp) (dvd_u_quad_factor R) (n := n) (N := n) fun i hi ↦ by
        rw [show (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) +
            (X : (R⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 =
          (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) * (-C (2 * cosScaled R 2) + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) by
            rw [two_mul (i + 1), pow_add]; ring]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _]
    simp_rw [logOf_quad_factor_coeff R _ n (Nat.add_one_ne_zero _) hn]
    rw [← Finset.sum_filter, ← Finset.mul_sum, coeff_C_mul, cosDoubleSum_def, coeff_mk,
      ite_eq_right hn]
    refine congrArg ((-2 : R⟦X⟧) * ·) ?_
    rw [← sum_filter_range_dvd_eq_sum_divisors hn]

/-- Equation `\eqref{eq2}` of `arXiv:2407.08437`:
$\sum_{j, k \ge 1} \frac{q^{kj} \cos(2kY)}{k} = -\log(q)_\infty - \frac{1}{2} \log\left(
\prod_{j \ge 1} \left[1 + \frac{4(\sin^2 Y) q^j}{(1 - q^j)^2}\right]\right)$. -/
theorem eq2_cosDoubleSum :
    cosDoubleSum R =
      -PowerSeries.map C (logOf (pentagonalSeries R)) -
        C (C (algebraMap ℚ R (1 / 2 : ℚ))) * logOf (uProdSeries R) := by
  have hprod := tprod_one_sub_sq_mul_uProd R
  rw [← tprod_one_sub_X_pow_sq R, ← map_C_tprod_one_sub_X_pow R,
    WithPiTopology.tprod_one_sub_X_pow, ← uProdSeries_def R] at hprod
  have hccP' : constantCoeff (PowerSeries.map (C : R →+* R⟦X⟧) (pentagonalSeries R)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_pentagonalSeries, map_one]
  have hccP2 : constantCoeff (PowerSeries.map (C : R →+* R⟦X⟧) (pentagonalSeries R) ^ 2) = 1 := by
    rw [map_pow, hccP', one_pow]
  have hccU : constantCoeff (uProdSeries R) = 1 := constantCoeff_uProd R
  have hlog := congrArg logOf hprod
  rw [logOf_mul hccP2 hccU, sq, logOf_mul hccP' hccP', ← two_mul,
    ← map_logOf_self (C : R →+* R⟦X⟧) (constantCoeff_pentagonalSeries R),
    logOf_tprod_u_quad R] at hlog
  have h2 : C (C (algebraMap ℚ R (1 / 2 : ℚ))) * C (-2 : R⟦X⟧) = -1 := by
    rw [← map_mul, show C (algebraMap ℚ R (1 / 2 : ℚ)) * (-2 : R⟦X⟧) = -1 by
      rw [show (-2 : R⟦X⟧) = -C (2 : R) by rw [← map_ofNat (C : R →+* R⟦X⟧) 2], mul_neg,
        ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
        show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one],
      map_neg, map_one]
  have h2' : C (C (algebraMap ℚ R (1 / 2 : ℚ))) * (2 : (R⟦X⟧)⟦X⟧) = 1 := by
    rw [show (2 : (R⟦X⟧)⟦X⟧) = C (C (2 : R)) by
          rw [← map_ofNat (C : R⟦X⟧ →+* (R⟦X⟧)⟦X⟧) 2, ← map_ofNat (C : R →+* R⟦X⟧) 2],
        ← map_mul, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul,
        show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, map_one, map_one]
  have hmul := congrArg (fun f : (R⟦X⟧)⟦X⟧ ↦ C (C (algebraMap ℚ R (1 / 2 : ℚ))) * f) hlog
  rw [mul_add, ← mul_assoc, h2', one_mul, ← mul_assoc, h2, neg_one_mul] at hmul
  linear_combination hmul

private lemma coeffSwap_logOf_uProd :
    coeffSwap R (logOf (uProdSeries R)) = uExpSeries R := by
  have heq2 := congrArg (coeffSwap R) (eq2_cosDoubleSum R)
  rw [coeffSwap_cosDoubleSum, map_sub, map_neg, coeffSwap_map_C, map_mul, coeffSwap_C] at heq2
  have hmul := congrArg (fun f : (R⟦X⟧)⟦X⟧ ↦ C (C (-2 : R) : R⟦X⟧) * f) heq2
  have hc_inv : C (C (-2 : R) : R⟦X⟧) *
      PowerSeries.map (C : R →+* R⟦X⟧) (C (algebraMap ℚ R (1 / 2 : ℚ))) = -1 := by
    rw [PowerSeries.map_C, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_neg,
      ← map_mul, ← map_mul]
    norm_num
  rw [mul_sub, mul_neg, ← mul_assoc, hc_inv, neg_one_mul, sub_neg_eq_add] at hmul
  have hu : coeffSwap R (logOf (uProdSeries R)) =
      C (C (-2 : R) : R⟦X⟧) * (cosDoubleSumExponent R + C (logOf (pentagonalSeries R))) := by
    linear_combination -hmul
  rw [hu]
  ext m n
  rw [coeff_C_mul, map_add, uExpSeries_def, cosDoubleSumExponent_def, coeff_mk, coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [coeff_C]
  · rw [coeff_C, ite_eq_right hm, ite_eq_right hm, add_zero]
    rcases Nat.even_or_odd m with hev | hodd
    · have h2le : 2 ≤ m := by obtain ⟨r, rfl⟩ := hev; omega
      rw [ite_eq_left hev, ite_eq_left ⟨hev, h2le⟩, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        ← mul_assoc]
      congr 1
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_neg, ← map_mul]
      congr 1
      ring
    · have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
      rw [ite_eq_right hne, ite_eq_right (fun h ↦ hne h.1), map_zero, mul_zero, map_zero]

/-- Equation `\eqref{identity1}` of `arXiv:2407.08437` in
$(R\llbracket q \rrbracket)\llbracket Y \rrbracket$:
$\prod_{j \ge 1} \left[1 + \frac{4(\sin^2 Y) q^j}{(1 - q^j)^2}\right] =
\exp\left(-2 \sum_{r \ge 1} \frac{\mathbf{S}_{2r-1}(q)}{(2r)!} (-4Y^2)^r\right)$. -/
theorem coeffSwap_uProd_eq_exp :
    coeffSwap R (uProdSeries R) = (exp (R⟦X⟧)).subst (uExpSeries R) := by
  have hlog : logOf (uProdSeries R) = coeffSwap R (uExpSeries R) := by
    rw [← coeffSwap_logOf_uProd R, coeffSwap_coeffSwap]
  have hccU : constantCoeff (uProdSeries R) = 1 := constantCoeff_uProd R
  have hcc1 : constantCoeff (logOf (uProdSeries R)) = 0 := constantCoeff_logOf hccU
  have hcc2 : constantCoeff (coeffSwap R (logOf (uProdSeries R))) = 0 := by
    rw [coeffSwap_logOf_uProd, constantCoeff_uExpSeries]
  calc coeffSwap R (uProdSeries R)
      = coeffSwap R ((exp (R⟦X⟧)).subst (logOf (uProdSeries R))) := by
          rw [subst_exp_logOf hccU]
    _ = (exp (R⟦X⟧)).subst (coeffSwap R (logOf (uProdSeries R))) :=
          coeffSwap_subst_exp R hcc1 hcc2
    _ = (exp (R⟦X⟧)).subst (uExpSeries R) := by rw [coeffSwap_logOf_uProd]

/-- Equation `\eqref{identity1}` in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem uProd_eq_coeffSwap_exp :
    uProdSeries R = coeffSwap R ((exp (R⟦X⟧)).subst (uExpSeries R)) := by
  rw [← coeffSwap_uProd_eq_exp R, coeffSwap_coeffSwap]

/-- Equation `\eqref{keyidentity}` of `arXiv:2407.08437`:
$\sum_{t \ge 0} (-1)^t U_{2t}(q) \frac{Y^{2t+1}}{(2t+1)!} =
\sin Y \cdot \exp\left(-2 \sum_{r \ge 1} \frac{\mathbf{S}_{2r-1}(q)}{(2r)!} (-4Y^2)^r\right)$. -/
theorem uGenSeriesR_eq_sin_mul_exp :
    uGenSeriesR R = PowerSeries.sin (R⟦X⟧) * (exp (R⟦X⟧)).subst (uExpSeries R) := by
  rw [powerSeriesIdentities_one_y R, ← uProdSeries_def R, coeffSwap_uProd_eq_exp R]

end TopologicalU

end DoubleSumAndUExponential

section AltDoubleSumAndVExponential

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- First $V_{2t}(q)$ product factor in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$:
$\prod_{j \ge 1} \left(1 - \frac{4\sin^2(Y) q^j}{(1 + q^j)^2}\right)$. -/
noncomputable def vProdOneSeries [TopologicalSpace R] : (R⟦X⟧)⟦X⟧ :=
  ∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
    Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2))

theorem vProdOneSeries_def [TopologicalSpace R] :
    vProdOneSeries R =
      ∏' j : ℕ, (1 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) := by
  rw [vProdOneSeries]

/-- Second $V_{2t}(q)$ product factor in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$:
$\prod_{j \ge 1} \left(1 + \frac{4\sin^2(2Y) q^{2j-1}}{(1 - q^{2j-1})^2}\right)$. -/
noncomputable def vProdTwoSeries [TopologicalSpace R] : (R⟦X⟧)⟦X⟧ :=
  ∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
    Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2))

theorem vProdTwoSeries_def [TopologicalSpace R] :
    vProdTwoSeries R =
      ∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2)) := by
  rw [vProdTwoSeries]

/-- Alternating bivariate double sum $\sum_{j, k \ge 1} \frac{(-1)^{k-1} q^{kj} \cos(2kY)}{k}$
in $(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
noncomputable def altCosDoubleSum : (R⟦X⟧)⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else
    ∑ k ∈ n.divisors, ((-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹) • cosScaled R (2 * k)

theorem altCosDoubleSum_def :
    altCosDoubleSum R = mk fun n ↦ if n = 0 then 0 else
      ∑ k ∈ n.divisors, ((-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹) • cosScaled R (2 * k) := by
  rw [altCosDoubleSum]

/-- First exponential argument for $V_{2t}(q)$ (`main.tex` line 694):
$2 \sum_{r \ge 1} \frac{\mathbf{A}_{2r-1}(q) (-4Y^2)^r}{(2r)!}$. -/
noncomputable def vExpOneSeries : (R⟦X⟧)⟦X⟧ :=
  mk fun m ↦ if Even m ∧ 2 ≤ m then
    C (algebraMap ℚ R (2 * (-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) * altLambertOddSeries R (m / 2)
  else 0

theorem vExpOneSeries_def :
    vExpOneSeries R = mk fun m ↦ if Even m ∧ 2 ≤ m then
      C (algebraMap ℚ R (2 * (-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) *
        altLambertOddSeries R (m / 2)
    else 0 := by
  rw [vExpOneSeries]

@[simp]
theorem constantCoeff_vExpOneSeries : constantCoeff (vExpOneSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, vExpOneSeries_def, coeff_mk]
  simp

/-- Second exponential argument for $V_{2t}(q)$ (`main.tex` lines 702–703):
$-2 \sum_{r \ge 1} \frac{(\mathbf{S}_{2r-1}(q) - \mathbf{S}_{2r-1}(q^2)) (-16Y^2)^r}{(2r)!}$. -/
noncomputable def vExpTwoSeries : (R⟦X⟧)⟦X⟧ :=
  mk fun m ↦ if Even m ∧ 2 ≤ m then
    C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) *
      (lambertOddSeries R (m / 2) - expand 2 (NeZero.ne 2) (lambertOddSeries R (m / 2)))
  else 0

theorem vExpTwoSeries_def :
    vExpTwoSeries R = mk fun m ↦ if Even m ∧ 2 ≤ m then
      C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) *
        (lambertOddSeries R (m / 2) - expand 2 (NeZero.ne 2) (lambertOddSeries R (m / 2)))
    else 0 := by
  rw [vExpTwoSeries]

@[simp]
theorem constantCoeff_vExpTwoSeries : constantCoeff (vExpTwoSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, vExpTwoSeries_def, coeff_mk]
  simp

private lemma alt_cos_two_mul_rec (k : ℕ) :
    (-1 : R⟦X⟧) ^ (k + 2) * (2 * cosScaled R (2 * (k + 2))) =
      (-2 * cosScaled R 2) * ((-1 : R⟦X⟧) ^ (k + 1) * (2 * cosScaled R (2 * (k + 1)))) -
        1 * ((-1 : R⟦X⟧) ^ k * (2 * cosScaled R (2 * k))) := by
  have h := cos_two_mul_rec R k
  rw [pow_succ, pow_succ]
  linear_combination (-1 : R⟦X⟧) ^ k * h

private lemma logOf_one_add_X_pow_coeff {A : Type*} [CommRing A] [Algebra ℚ A]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    coeff n (logOf (1 + (X : A⟦X⟧) ^ m)) =
      if m ∣ n then (-1 : A) ^ (n / m - 1) * algebraMap ℚ A (((n / m : ℕ) : ℚ)⁻¹) else 0 := by
  have h1 : (1 + (X : A⟦X⟧) ^ m) = expand m hm (1 - C (-1 : A) * X) := by
    rw [map_sub, map_one, map_mul, expand_C, map_neg, map_one, expand_X]
    ring
  rw [h1, logOf_expand hm (by simp), logOf_one_sub_C_mul_X, coeff_expand]
  split_ifs with hd
  · have hpos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
      (Nat.pos_of_ne_zero hm)
    have hpow : -((-1 : A) ^ (n / m)) = (-1 : A) ^ (n / m - 1) := by
      conv_lhs => rw [show n / m = (n / m - 1) + 1 by omega, pow_succ]
      ring
    rw [coeff_mk, Algebra.smul_def, mul_comm (algebraMap ℚ A (((n / m : ℕ) : ℚ)⁻¹)), hpow]
  · rfl

private lemma logOf_alt_quad_factor_coeff (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    coeff n (logOf (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ m +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * m))) =
      if m ∣ n then
        (2 : R⟦X⟧) * (((-1 : R) ^ (n / m - 1) * algebraMap ℚ R (((n / m : ℕ) : ℚ)⁻¹)) •
          cosScaled R (2 * (n / m)))
      else 0 := by
  have hquad : (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ m + (X : (R⟦X⟧)⟦X⟧) ^ (2 * m)) =
      expand m hm (1 - C (-2 * cosScaled R 2) * X + C (1 : R⟦X⟧) * X ^ 2) := by
    simp only [map_add, map_one, map_mul, map_pow, expand_C, expand_X, one_mul,
      map_neg, neg_mul, sub_neg_eq_add, ← pow_mul, mul_comm m 2]
  have hlog := logOf_one_sub_C_mul_X_add_C_mul_X_sq (-2 * cosScaled R 2) (1 : R⟦X⟧)
    (t := fun k ↦ (-1 : R⟦X⟧) ^ k * (2 * cosScaled R (2 * k)))
    (by simp) (by simp) (alt_cos_two_mul_rec R)
  rw [hquad, logOf_expand hm (by simp), hlog, coeff_expand]
  split_ifs with hd
  · have hpos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
      (Nat.pos_of_ne_zero hm)
    have hpow : -((-1 : R⟦X⟧) ^ (n / m)) = C ((-1 : R) ^ (n / m - 1)) := by
      conv_lhs =>
        rw [show n / m = (n / m - 1) + 1 by omega, pow_succ,
          show (-1 : R⟦X⟧) = C (-1 : R) by rw [map_neg, map_one], ← map_pow]
      rw [map_neg, map_one]
      ring
    rw [coeff_mk, Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_mul, mul_neg,
      show -(C (algebraMap ℚ R (((n / m : ℕ) : ℚ)⁻¹)) *
          ((-1 : R⟦X⟧) ^ (n / m) * (2 * cosScaled R (2 * (n / m))))) =
        (-((-1 : R⟦X⟧) ^ (n / m))) * C (algebraMap ℚ R (((n / m : ℕ) : ℚ)⁻¹)) *
          (2 * cosScaled R (2 * (n / m))) by ring,
      hpow]
    ring
  · rfl

section TopologicalV

variable [TopologicalSpace R] [T2Space R]

omit [Algebra ℚ R] [TopologicalSpace R] [T2Space R] in
private lemma dvd_one_add_X_pow_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i → (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣ (1 + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) - 1 :=
  ⟨d + 1, fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩

omit [TopologicalSpace R] [T2Space R] in
private lemma dvd_v_quad_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) +
          (X : (R⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 := by
  refine ⟨d + 1, fun i hi ↦ ?_⟩
  rw [show (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) +
      (X : (R⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 =
    (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) * (C (2 * cosScaled R 2) + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) by
      rw [two_mul (i + 1), pow_add]; ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private lemma logOf_tprod_v_quad :
    logOf (∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) =
      C (2 : R⟦X⟧) * altCosDoubleSum R := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hcc : constantCoeff (∏' j : ℕ, (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) = 1 :=
      constantCoeff_tprod_eq_one_of_dvd (dvd_v_quad_factor R) fun j ↦ by simp
    rw [coeff_zero_eq_constantCoeff, constantCoeff_logOf hcc,
      map_mul, altCosDoubleSum_def, ← coeff_zero_eq_constantCoeff, coeff_mk]
    simp
  · rw [coeff_logOf_tprod (fun j ↦ by simp) (dvd_v_quad_factor R) (n := n) (N := n) fun i hi ↦ by
        rw [show (1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) +
            (X : (R⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 =
          (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) * (C (2 * cosScaled R 2) + (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) by
            rw [two_mul (i + 1), pow_add]; ring]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _]
    simp_rw [logOf_alt_quad_factor_coeff R _ n (Nat.add_one_ne_zero _) hn]
    rw [← Finset.sum_filter, ← Finset.mul_sum, coeff_C_mul, altCosDoubleSum_def, coeff_mk,
      ite_eq_right hn]
    refine congrArg ((2 : R⟦X⟧) * ·) ?_
    rw [← sum_filter_range_dvd_eq_sum_divisors hn]

private lemma coeff_logOf_tprod_one_add_X_pow (n : ℕ) :
    coeff n (logOf (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)))) =
      if n = 0 then 0 else
        C (∑ k ∈ n.divisors, (-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hcc : constantCoeff (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) = 1 :=
      constantCoeff_tprod_eq_one_of_dvd (dvd_one_add_X_pow_factor R) fun j ↦ by simp
    simp [constantCoeff_logOf hcc]
  · rw [ite_eq_right hn,
      coeff_logOf_tprod (fun j ↦ by simp) (dvd_one_add_X_pow_factor R) (n := n) (N := n)
        fun i hi ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)]
    simp_rw [logOf_one_add_X_pow_coeff (Nat.succ_ne_zero _) hn]
    rw [← Finset.sum_filter, map_sum]
    rw [← sum_filter_range_dvd_eq_sum_divisors hn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_neg, map_one, PowerSeries.algebraMap_apply]

private lemma coeffSwap_logOf_vProdOne :
    coeffSwap R (logOf (vProdOneSeries R)) = vExpOneSeries R := by
  have hprod := tprod_one_add_sq_mul_vProd_one R
  rw [← tprod_one_add_X_pow_sq R, ← vProdOneSeries_def R] at hprod
  have hccA : constantCoeff (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) = 1 :=
    constantCoeff_tprod_eq_one_of_dvd (dvd_one_add_X_pow_factor R) fun _ ↦ by simp
  have hccA2 : constantCoeff ((∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) ^ 2) = 1 := by
    rw [map_pow, hccA, one_pow]
  have hccV : constantCoeff (vProdOneSeries R) = 1 := constantCoeff_vProdOne R
  have hlog := congrArg logOf hprod
  rw [logOf_mul hccA2 hccV, sq, logOf_mul hccA hccA, ← two_mul, logOf_tprod_v_quad R] at hlog
  have hlogV : logOf (vProdOneSeries R) =
      C (2 : R⟦X⟧) * altCosDoubleSum R -
        2 * logOf (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) := by
    linear_combination hlog
  ext m n
  rw [coeff_coeff_coeffSwap, hlogV, map_sub, coeff_C_mul,
    show (2 : (R⟦X⟧)⟦X⟧) * logOf (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) =
      C (2 : R⟦X⟧) * logOf (∏' j : ℕ, (1 + (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) from by
        rw [← map_ofNat C 2],
    coeff_C_mul, coeff_logOf_tprod_one_add_X_pow R n, altCosDoubleSum_def, vExpOneSeries_def,
    coeff_mk, coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 : ¬ (Even 0 ∧ 2 ≤ 0) := by omega
    rw [ite_eq_right h0, map_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, coeff_zero_eq_constantCoeff, map_sub, map_mul, map_ofNat,
        map_sum, Algebra.smul_def, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, constantCoeff_C, constantCoeff_cosScaled, mul_one, sub_self]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, mul_zero, sub_self, map_zero]
      split_ifs
      · rw [coeff_C_mul, altLambertOddSeries_def, coeff_zero_eq_constantCoeff,
          constantCoeff_lambertSeries, mul_zero]
      · rw [map_zero]
    · rw [ite_eq_right hn, ite_eq_right hn, map_sub,
        show (2 : R⟦X⟧) = C (2 : R) by rw [← map_ofNat (C : R →+* R⟦X⟧) 2],
        coeff_C_mul, coeff_C_mul, coeff_C, ite_eq_right hm, mul_zero, sub_zero]
      rcases Nat.even_or_odd m with hev | hodd
      · have h2le : 2 ≤ m := by obtain ⟨r, rfl⟩ := hev; omega
        rw [ite_eq_left ⟨hev, h2le⟩, coeff_C_mul, altLambertOddSeries_def, coeff_lambertSeries,
          map_sum, Finset.mul_sum, Finset.mul_sum]
        obtain ⟨r, rfl⟩ := hev
        have hr1 : 1 ≤ r := by omega
        rw [show r + r = 2 * r by omega, Nat.mul_div_right r (by decide)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 (Nat.pos_of_ne_zero hn)
        have hterm : 2 * (((-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹) *
            (algebraMap ℚ R ((-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) * (k : R) ^ (2 * r))) =
            algebraMap ℚ R (2 * (-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) *
              ((-1 : R) ^ (k - 1) * (k : R) ^ (2 * r - 1)) := by
          have hkpow : (k : R) ^ (2 * r) * algebraMap ℚ R (k : ℚ)⁻¹ = (k : R) ^ (2 * r - 1) := by
            conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
            rw [mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one, mul_one]
          have h2q : (2 : R) * algebraMap ℚ R ((-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) =
              algebraMap ℚ R (2 * (-4 : ℚ) ^ r / ((2 * r).factorial : ℚ)) := by
            rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, mul_div_assoc']
          rw [← hkpow, ← h2q]
          ring
        rw [coeff_smul, coeff_two_mul_cosScaled R k r, smul_eq_mul, hterm]
      · have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
        rw [ite_eq_right (fun h ↦ hne h.1), map_zero, map_sum, Finset.mul_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [coeff_smul, cosScaled_def, coeff_rescale, PowerSeries.cos, coeff_mk,
          ite_eq_right hne, mul_zero, smul_zero, mul_zero]

/-- Exponential representation of the first $V_{2t}(q)$ product (`main.tex` lines 693–694):
$\prod_{j \ge 1} \left[1 - \frac{4\sin^2(Y) q^j}{(1+q^j)^2}\right] =
\exp\left(2 \sum_{r \ge 1} \frac{\mathbf{A}_{2r-1}(q) (-4Y^2)^r}{(2r)!}\right)$. -/
theorem coeffSwap_vProdOne_eq_exp :
    coeffSwap R (vProdOneSeries R) = (exp (R⟦X⟧)).subst (vExpOneSeries R) := by
  have hccV : constantCoeff (vProdOneSeries R) = 1 := constantCoeff_vProdOne R
  have hcc1 : constantCoeff (logOf (vProdOneSeries R)) = 0 := constantCoeff_logOf hccV
  have hcc2 : constantCoeff (coeffSwap R (logOf (vProdOneSeries R))) = 0 := by
    rw [coeffSwap_logOf_vProdOne, constantCoeff_vExpOneSeries]
  calc coeffSwap R (vProdOneSeries R)
      = coeffSwap R ((exp (R⟦X⟧)).subst (logOf (vProdOneSeries R))) := by
          rw [subst_exp_logOf hccV]
    _ = (exp (R⟦X⟧)).subst (coeffSwap R (logOf (vProdOneSeries R))) :=
          coeffSwap_subst_exp R hcc1 hcc2
    _ = (exp (R⟦X⟧)).subst (vExpOneSeries R) := by rw [coeffSwap_logOf_vProdOne]

omit [TopologicalSpace R] [T2Space R] in
private lemma dvd_uProd_two_factor (d : ℕ) :
    ∃ B, ∀ i, B ≤ i →
      (X : (R⟦X⟧)⟦X⟧) ^ (d + 1) ∣
        (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (i + 1) *
          Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (i + 1)) ^ 2)) - 1 := by
  refine ⟨d + 1, fun i hi ↦ ?_⟩
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

private lemma uProdSeries_map_rescale_two :
    PowerSeries.map (PowerSeries.rescale (2 : R)) (uProdSeries R) =
      ∏' j : ℕ, (1 + C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) *
        Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) := by
  rw [uProdSeries_def, map_tprod_dvd_sub_one (PowerSeries.rescale (2 : R)) fun d ↦
    ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _⟩]
  congr 1; funext j
  have hsin : PowerSeries.rescale (2 : R) (sinScaled R 1) = sinScaled R 2 := by
    rw [sinScaled_one, sinScaled_def, Nat.cast_ofNat]
  have hinv : PowerSeries.map (PowerSeries.rescale (2 : R))
      (Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) =
      Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2) := by
    have h := map_ringInverse_of_isUnit (PowerSeries.map (PowerSeries.rescale (2 : R)))
      ((isUnit_one_sub_X_pow (R⟦X⟧) (Nat.succ_ne_zero j)).pow 2)
    simpa only [map_pow, map_sub, map_one, PowerSeries.map_X] using h
  rw [map_add, map_one, map_mul, map_mul, map_C, map_mul, map_ofNat, map_pow, hsin, map_pow,
    PowerSeries.map_X, hinv]

private lemma uProdSeries_map_rescale_two_split :
    PowerSeries.map (PowerSeries.rescale (2 : R)) (uProdSeries R) =
      vProdTwoSeries R *
        expand 2 (NeZero.ne 2) (PowerSeries.map (PowerSeries.rescale (2 : R)) (uProdSeries R)) := by
  rw [uProdSeries_map_rescale_two R]
  conv_lhs => rw [tprod_even_mul_tprod_odd (dvd_uProd_two_factor R)]
  rw [vProdTwoSeries_def]
  congr 1
  rw [expand_tprod_dvd_sub_one (NeZero.ne 2) (dvd_uProd_two_factor R)]
  congr 1; funext j
  have hinv : expand 2 (NeZero.ne 2)
      (Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2)) =
      Ring.inverse ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1 + 1)) ^ 2) := by
    have hu : IsUnit ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1 + 1)) ^ 2) :=
      (isUnit_one_sub_X_pow (R⟦X⟧) (Nat.succ_ne_zero (2 * j + 1))).pow 2
    have hmap_eq : expand 2 (NeZero.ne 2)
        ((1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1)) ^ 2) =
        (1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1 + 1)) ^ 2 := by
      simp only [map_pow, map_sub, map_one, expand_X, ← pow_mul,
        show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    refine hu.mul_left_cancel ?_
    rw [← hmap_eq, ← map_mul,
      Ring.mul_inverse_cancel _ ((isUnit_one_sub_X_pow (R⟦X⟧) (Nat.succ_ne_zero j)).pow 2),
      map_one, hmap_eq, Ring.mul_inverse_cancel _ hu]
  simp only [map_add, map_one, map_mul, map_pow, expand_C, expand_X, ← pow_mul,
    show 2 * (j + 1) = 2 * j + 1 + 1 by omega, hinv]

/-- Exponential representation of the second $V_{2t}(q)$ product (`main.tex` lines 699–703):
$\prod_{j \ge 1} \left[1 + \frac{4\sin^2(2Y) q^{2j-1}}{(1 - q^{2j-1})^2}\right] =
\exp\left(-2 \sum_{r \ge 1}
\frac{(\mathbf{S}_{2r-1}(q) - \mathbf{S}_{2r-1}(q^2)) (-16Y^2)^r}{(2r)!}\right)$. -/
theorem coeffSwap_vProdTwo_eq_exp :
    coeffSwap R (vProdTwoSeries R) = (exp (R⟦X⟧)).subst (vExpTwoSeries R) := by
  have hsplit := congrArg (coeffSwap R) (uProdSeries_map_rescale_two_split R)
  have hcc_res : constantCoeff (PowerSeries.rescale (C (2 : R)) (uExpSeries R)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_uExpSeries]
  have hms := PowerSeries.map_subst (h := (expand 2 (NeZero.ne 2)).toRingHom)
    (HasSubst.of_constantCoeff_zero' hcc_res) (exp (R⟦X⟧))
  change PowerSeries.map (expand 2 (NeZero.ne 2)).toRingHom
      ((exp (R⟦X⟧)).subst (PowerSeries.rescale (C (2 : R)) (uExpSeries R))) =
    (PowerSeries.map (expand 2 (NeZero.ne 2)).toRingHom (exp (R⟦X⟧))).subst
      (PowerSeries.map (expand 2 (NeZero.ne 2)).toRingHom
        (PowerSeries.rescale (C (2 : R)) (uExpSeries R))) at hms
  erw [PowerSeries.map_exp] at hms
  rw [coeffSwap_map_rescale, coeffSwap_uProd_eq_exp R, map_mul, coeffSwap_expand,
    coeffSwap_map_rescale, coeffSwap_uProd_eq_exp R,
    rescale_subst_exp_local (C (2 : R)) (constantCoeff_uExpSeries R), hms] at hsplit
  let e1 := PowerSeries.rescale (C (2 : R)) (uExpSeries R)
  let e2 := PowerSeries.map (expand 2 (NeZero.ne 2)).toRingHom e1
  have he1 : constantCoeff e1 = 0 := hcc_res
  have he2 : constantCoeff e2 = 0 := by
    dsimp [e2]; rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, he1,
      map_zero]
  have hneg2 : constantCoeff (-e2) = 0 := by rw [map_neg, he2, neg_zero]
  have hmul := congrArg (fun f : (R⟦X⟧)⟦X⟧ ↦ f * (exp (R⟦X⟧)).subst (-e2)) hsplit
  rw [mul_assoc, show (exp (R⟦X⟧)).subst e2 * (exp (R⟦X⟧)).subst (-e2) = 1 from
      subst_exp_neg_mul he2,
    mul_one, ← subst_exp_add he1 hneg2] at hmul
  have hexp_eq : e1 + -e2 = vExpTwoSeries R := by
    dsimp only [e1, e2]
    refine PowerSeries.ext fun m ↦ ?_
    rw [map_add, map_neg, coeff_map, coeff_rescale, uExpSeries_def, vExpTwoSeries_def, coeff_mk,
      coeff_mk]
    split_ifs with hm
    · have hconst : C (2 : R) ^ m *
          C (algebraMap ℚ R (-2 * (-4 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) =
          C (algebraMap ℚ R (-2 * (-16 : ℚ) ^ (m / 2) / (m.factorial : ℚ))) := by
        obtain ⟨r, rfl⟩ := hm.1
        rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega, ← map_pow C,
          ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul]
        congr 1
        congr 1
        have h16 : (-16 : ℚ) ^ r = 4 ^ r * (-4 : ℚ) ^ r := by
          rw [show (-16 : ℚ) = 4 * (-4) by norm_num, mul_pow]
        have h4 : (2 : ℚ) ^ (2 * r) = 4 ^ r := by
          rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h16, h4]
        ring
      rw [← sub_eq_add_neg, ← mul_assoc, hconst, map_mul, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, expand_C, ← mul_sub]
    · simp
  rw [hexp_eq] at hmul
  exact hmul.symm

/-- Exponential representation of `vGenSeriesR R` (`main.tex` lines 708–711):
$\sum_{t \ge 0} (-1)^t V_{2t}(q) \frac{Y^{2t}}{(2t)!} = \cos Y \cdot
\exp\left(2 \sum_{r \ge 1} \frac{\mathbf{A}_{2r-1}(q)(-4Y^2)^r}{(2r)!}\right) \cdot
\exp\left(-2 \sum_{r \ge 1}
\frac{(\mathbf{S}_{2r-1}(q) - \mathbf{S}_{2r-1}(q^2)) (-16Y^2)^r}{(2r)!}\right)$. -/
theorem vGenSeriesR_eq_cos_mul_exp_pair :
    vGenSeriesR R =
      PowerSeries.cos (R⟦X⟧) * (exp (R⟦X⟧)).subst (vExpOneSeries R) *
        (exp (R⟦X⟧)).subst (vExpTwoSeries R) := by
  have h := congrArg (coeffSwap R) (powerSeriesIdentities_two_split R)
  rw [coeffSwap_coeffSwap, map_mul, map_mul, coeffSwap_C_cos_one, ← vProdOneSeries_def R,
    ← vProdTwoSeries_def R, coeffSwap_vProdOne_eq_exp R, coeffSwap_vProdTwo_eq_exp R,
    ← mul_assoc] at h
  exact h

end TopologicalV

end AltDoubleSumAndVExponential

end Papers.arxiv_2407_08437

end
