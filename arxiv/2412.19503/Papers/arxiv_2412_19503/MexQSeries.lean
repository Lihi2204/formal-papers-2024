module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2412_19503.ModularMex

/-!
# Formal $q$-Series Identities and Generating Functions for Odd/Even Minimal Excludants

Formalization of Section 3 of Taichiro Takagi,
*A polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant
in integer partitions* (`arXiv:2412.19503v2`, `takagi2024_2_revised_eps.tex`), covering:
1. Formal Cauchy / Euler–Durfee identity (`hasSum_cauchy_durfee`, `tsum_cauchy_durfee`),
2. Infinite-product and bosonic generating series (`hasSum_countMexOdd`, `hasSum_countMexEven`,
   `hasSum_countMexEvenModFour`),
3. Conjugate Bailey pair identities (`gammaL_eq_tsum_delta`, `gammaL_one_eq_tsum_delta`,
   `gammaL_X_eq_tsum_delta`), and
4. Complex analytic evaluations (`tsum_bosonicZ_zero_complex`, `tsum_bosonicZ_one_complex`) and
   concrete non-vacuity witnesses (`mex_qseries_witnesses`).

## Main declarations

- `Papers.arxiv_2412_19503.hasSum_cauchy_durfee`,
  `Papers.arxiv_2412_19503.tsum_cauchy_durfee`: formal Cauchy / Euler–Durfee identity in
  `R⟦X⟧`.
- `Papers.arxiv_2412_19503.mk_countMexOdd_eq_X_pow_mul_genFun`,
  `Papers.arxiv_2412_19503.mk_countMexEven_eq_X_pow_mul_genFun`,
  `Papers.arxiv_2412_19503.mk_countMexOdd_eq_sub_mul_invOfUnit`,
  `Papers.arxiv_2412_19503.mk_countMexEven_eq_sub_mul_invOfUnit`: infinite-product generating
  series for $p^{(r)}_{2,1}(n)$ and $p^{(r)}_{2,2}(n)$.
- `Papers.arxiv_2412_19503.hasSum_countMexOdd`,
  `Papers.arxiv_2412_19503.hasSum_countMexEven`,
  `Papers.arxiv_2412_19503.hasSum_countMexEvenModFour`: bosonic generating series identities
  for $p^{(r)}_{2,1}(n)$, $p^{(r)}_{2,2}(n)$, and $p_{2,2}(n)$.
- `Papers.arxiv_2412_19503.gammaL_eq_tsum_delta`,
  `Papers.arxiv_2412_19503.gammaL_one_eq_tsum_delta`,
  `Papers.arxiv_2412_19503.gammaL_X_eq_tsum_delta`: conjugate Bailey pair identities.
- `Papers.arxiv_2412_19503.tsum_bosonicZ_zero_complex`,
  `Papers.arxiv_2412_19503.tsum_bosonicZ_one_complex`,
  `Papers.arxiv_2412_19503.mex_qseries_witnesses`: complex analytic specializations and
  concrete witnesses.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`,
  Section 3):
  - `\eqref{eq:2024july11_3}`: `Papers.arxiv_2412_19503.hasSum_cauchy_durfee`,
    `Papers.arxiv_2412_19503.tsum_cauchy_durfee`.
  - `\label{prop:2024oct16_2}`, `\eqref{eq:2024nov21_1}`, `\eqref{eq:2024nov21_2}`,
    `\eqref{eq:2025june23_1}`, `\eqref{eq:2025june23_2}`:
    `Papers.arxiv_2412_19503.hasSum_intQBinom_div`,
    `Papers.arxiv_2412_19503.hasSum_countMexOdd`,
    `Papers.arxiv_2412_19503.hasSum_countMexEven`,
    `Papers.arxiv_2412_19503.tsum_bosonicZ_zero_complex`,
    `Papers.arxiv_2412_19503.tsum_bosonicZ_one_complex`.
  - Remark 1 (`\eqref{eq:2024dec25_1}`): `Papers.arxiv_2412_19503.hasSum_countMexEvenModFour`.
  - Remark 3: `Papers.arxiv_2412_19503.gammaL_eq_tsum_delta`,
    `Papers.arxiv_2412_19503.gammaL_one_eq_tsum_delta`,
    `Papers.arxiv_2412_19503.gammaL_X_eq_tsum_delta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open PowerSeries QAnalogue
open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Formal Cauchy / Euler–Durfee Identity -/

section FormalQSeries

variable {R : Type*} [CommRing R]

private lemma cc_qPochhammer {w : R⟦X⟧} (hw : constantCoeff w = 0) (k : ℕ) :
    constantCoeff (QAnalogue.qPochhammer w (X : R⟦X⟧) k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hw]

private lemma dvd_X_pow_mul3 {d k : ℕ} (h : d + 1 ≤ k) (a b : R⟦X⟧) :
    (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ k * a * b :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _) _

private lemma invOfUnit_mul_invOfUnit {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hu : IsUnit (a * b) := by
    rw [isUnit_iff_constantCoeff, map_mul, ha, hb, mul_one]; exact isUnit_one
  refine hu.mul_left_cancel ?_; rw [mul_invOfUnit _ 1 (by rw [map_mul, ha, hb, mul_one]; rfl)]
  calc a * b * (invOfUnit a 1 * invOfUnit b 1)
      = (a * invOfUnit a 1) * (b * invOfUnit b 1) := by ring
    _ = 1 := by rw [mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

private lemma invOfUnit_mul_eq_mul_invOfUnit {a b c q : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) (hc : constantCoeff c = 1)
    (h : c = q * (a * b)) : invOfUnit a 1 * invOfUnit b 1 = q * invOfUnit c 1 := by
  rw [invOfUnit_mul_invOfUnit ha hb]
  have hcc : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  have huc : IsUnit c := by rw [isUnit_iff_constantCoeff, hc]; exact isUnit_one
  have huab : IsUnit (a * b) := by rw [isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  refine huc.mul_right_cancel (huab.mul_left_cancel ?_)
  calc a * b * (invOfUnit (a * b) 1 * c) = (a * b * invOfUnit (a * b) 1) * c := by ring
    _ = q * (a * b) := by rw [mul_invOfUnit _ 1 hcc, one_mul, h]
    _ = a * b * (q * invOfUnit c 1 * c) := by rw [mul_assoc q, invOfUnit_mul _ 1 hc, mul_one]; ring

lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

lemma hasSum_of_X_pow_dvd_sum_sub [TopologicalSpace R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (B : ℕ → ℕ) (hsupp : ∀ d m, B d ≤ m → X ^ (d + 1) ∣ f m)
    (heq : ∀ d, coeff d (∑ m ∈ Finset.range (B d), f m) = coeff d g) : HasSum f g := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

lemma X_pow_dvd_sum_sub_of_hasSum [TopologicalSpace R] [T2Space R] {f : ℕ → R⟦X⟧}
    {g : R⟦X⟧} (hf : HasSum f g) {d B : ℕ} (hB : ∀ m, B ≤ m → X ^ (d + 1) ∣ f m) :
    X ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf e)

private lemma hasSum_sub_of_X_pow_dvd [TopologicalSpace R] [T2Space R]
    {f₁ f₂ : ℕ → R⟦X⟧} {S₁ S₂ : R⟦X⟧} (h₁ : HasSum f₁ S₁) (h₂ : HasSum f₂ S₂)
    (B : ℕ → ℕ) (hs₁ : ∀ d n, B d ≤ n → X ^ (d + 1) ∣ f₁ n)
    (hs₂ : ∀ d n, B d ≤ n → X ^ (d + 1) ∣ f₂ n) : HasSum (fun n ↦ f₁ n - f₂ n) (S₁ - S₂) := by
  refine hasSum_of_X_pow_dvd_sum_sub B (fun d n hn ↦ dvd_sub (hs₁ d n hn) (hs₂ d n hn))
    fun d ↦ coeff_eq_of_X_pow_dvd_sub ?_
  rw [Finset.sum_sub_distrib, show (∑ n ∈ Finset.range (B d), f₁ n) -
      (∑ n ∈ Finset.range (B d), f₂ n) - (S₁ - S₂) =
      ((∑ n ∈ Finset.range (B d), f₁ n) - S₁) - ((∑ n ∈ Finset.range (B d), f₂ n) - S₂) by ring]
  exact dvd_sub (X_pow_dvd_sum_sub_of_hasSum h₁ (hs₁ d)) (X_pow_dvd_sum_sub_of_hasSum h₂ (hs₂ d))

private lemma X_pow_dvd_tprod_sub_prod_range [TopologicalSpace R] [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private noncomputable def tprodOneSub [TopologicalSpace R] (w : R⟦X⟧) : R⟦X⟧ :=
  ∏' m : ℕ, (1 - w * (X : R⟦X⟧) ^ m)

private lemma tprodOneSub_def [TopologicalSpace R] (w : R⟦X⟧) :
    tprodOneSub w = ∏' m : ℕ, (1 - w * (X : R⟦X⟧) ^ m) := by rfl

private lemma cc_tprodOneSub [TopologicalSpace R] [T2Space R] {w : R⟦X⟧}
    (hw : constantCoeff w = 0) : constantCoeff (tprodOneSub w) = 1 := by
  rw [tprodOneSub_def, constantCoeff_tprod_one_sub_mul_pow w constantCoeff_X, hw, sub_zero]

private lemma tprodOneSub_X_eq [TopologicalSpace R] :
    tprodOneSub (X : R⟦X⟧) = ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1)) := by
  rw [tprodOneSub_def]; exact tprod_congr fun m ↦ by rw [← pow_succ']

private lemma cc_tprod_one_sub_X_pow_succ [TopologicalSpace R] [T2Space R] :
    constantCoeff (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) = 1 := by
  rw [← tprodOneSub_X_eq]; exact cc_tprodOneSub constantCoeff_X

private lemma tprodOneSub_eq_one_sub_mul [TopologicalSpace R] [T2Space R] (w : R⟦X⟧) :
    tprodOneSub w = (1 - w) * tprodOneSub (w * X) := by
  have hdvd : ∀ (v : R⟦X⟧) (d N : ℕ), (∀ m, N ≤ m → d + 1 ≤ m) →
      X ^ (d + 1) ∣ tprodOneSub v - ∏ m ∈ Finset.range N, (1 - v * (X : R⟦X⟧) ^ m) :=
    fun v d N hN ↦ X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨e + 1, fun m hm ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) v)⟩)
      d N fun m hm ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (hN m hm)) v)
  ext d
  have h1 := hdvd w d (d + 2) (fun _ h ↦ by omega)
  have h2 := hdvd (w * X) d (d + 1) (fun _ h ↦ h)
  have hprod : (∏ m ∈ Finset.range (d + 2), (1 - w * (X : R⟦X⟧) ^ m)) =
      (1 - w) * ∏ m ∈ Finset.range (d + 1), (1 - (w * X) * (X : R⟦X⟧) ^ m) := by
    rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - w)]; congr 1
    exact Finset.prod_congr rfl fun m _ ↦ by rw [mul_assoc, ← pow_succ']
  have h2' : X ^ (d + 1) ∣ (1 - w) * ∏ m ∈ Finset.range (d + 1), (1 - (w * X) * (X : R⟦X⟧) ^ m) -
      (1 - w) * tprodOneSub (w * X) := by
    rw [← mul_sub, ← neg_sub (tprodOneSub _)]; exact dvd_mul_of_dvd_right (dvd_neg.mpr h2) (1 - w)
  rw [coeff_eq_of_X_pow_dvd_sub h1, hprod, coeff_eq_of_X_pow_dvd_sub h2']

private lemma qPochhammer_mul_tprodOneSub [TopologicalSpace R] [T2Space R] (w : R⟦X⟧) (n : ℕ) :
    QAnalogue.qPochhammer w (X : R⟦X⟧) n * tprodOneSub (w * X ^ n) = tprodOneSub w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qPochhammer_succ_right, mul_assoc, ← ih]; congr 1
    have hs := tprodOneSub_eq_one_sub_mul (w * (X : R⟦X⟧) ^ n)
    rw [show w * (X : R⟦X⟧) ^ n * X = w * X ^ (n + 1) by rw [pow_succ]; ring] at hs; exact hs.symm

private noncomputable def durfeeNumTerm [TopologicalSpace R] (w : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (n * (n - 1)) * w ^ n * tprodOneSub (w * X ^ n) *
    invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X n) 1

private lemma durfeeNumTerm_sum_step [TopologicalSpace R] [T2Space R] (w : R⟦X⟧) (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1), durfeeNumTerm w n) -
        ∑ n ∈ Finset.range (M + 1), durfeeNumTerm (w * X) n =
      -((w * (X : R⟦X⟧) ^ M) * durfeeNumTerm (w * X) M) := by
  have hXmul : ∀ n : ℕ, (1 - w * (X : R⟦X⟧) ^ n) * durfeeNumTerm (w * X) n =
      (X : R⟦X⟧) ^ n * durfeeNumTerm w n := fun n ↦ by
    dsimp only [durfeeNumTerm]
    have hs := tprodOneSub_eq_one_sub_mul (w * (X : R⟦X⟧) ^ n)
    rw [show w * (X : R⟦X⟧) ^ n * X = (w * X) * X ^ n by ring] at hs
    rw [show (1 - w * X ^ n) * (X ^ (n * (n - 1)) * (w * X) ^ n * tprodOneSub (w * X * X ^ n) *
        invOfUnit (qPochhammer X X n) 1) = X ^ (n * (n - 1)) * (w * X) ^ n *
        ((1 - w * X ^ n) * tprodOneSub (w * X * X ^ n)) * invOfUnit (qPochhammer X X n) 1 by ring,
      ← hs, mul_pow]; ring
  have hinv_step : ∀ m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1)) *
      invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (m + 1)) 1 =
      invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X m) 1 := fun m ↦ by
    have hcc1 := cc_qPochhammer (R := R) constantCoeff_X (m + 1)
    have hcc0 := cc_qPochhammer (R := R) constantCoeff_X m
    have hu : IsUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X m) := by
      rw [isUnit_iff_constantCoeff, hcc0]; exact isUnit_one
    refine hu.mul_left_cancel ?_; rw [mul_invOfUnit _ 1 hcc0,
      show QAnalogue.qPochhammer (X : R⟦X⟧) X m * ((1 - (X : R⟦X⟧) ^ (m + 1)) *
          invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (m + 1)) 1) =
        (QAnalogue.qPochhammer (X : R⟦X⟧) X m * (1 - (X : R⟦X⟧) * X ^ m)) *
          invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (m + 1)) 1 by rw [pow_succ']; ring,
      ← QAnalogue.qPochhammer_succ_right, mul_invOfUnit _ 1 hcc1]
  have hstep : ∀ m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1)) * durfeeNumTerm w (m + 1) =
      (w * (X : R⟦X⟧) ^ m) * durfeeNumTerm (w * X) m := fun m ↦ by
    dsimp only [durfeeNumTerm]
    have hXpow : (X : R⟦X⟧) ^ ((m + 1) * (m + 1 - 1)) =
        (X : R⟦X⟧) ^ (m * (m - 1)) * (X ^ m * X ^ m) := by
      rw [← pow_add, ← pow_add]; congr 1
      cases m with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [show w * (X : R⟦X⟧) ^ (m + 1) = (w * X) * X ^ m by rw [pow_succ']; ring,
      hXpow, pow_succ w m, mul_pow,
      show (1 - (X : R⟦X⟧) ^ (m + 1)) * (X ^ (m * (m - 1)) * (X ^ m * X ^ m) * (w ^ m * w) *
          tprodOneSub (w * X * X ^ m) * invOfUnit (qPochhammer X X (m + 1)) 1) =
        (w * X ^ m) * (X ^ (m * (m - 1)) * (w ^ m * X ^ m) * tprodOneSub (w * X * X ^ m) *
          ((1 - X ^ (m + 1)) * invOfUnit (qPochhammer X X (m + 1)) 1)) by ring, hinv_step]
  let h : ℕ → R⟦X⟧ := fun n ↦ (1 - w * (X : R⟦X⟧) ^ n) * durfeeNumTerm (w * X) n
  have h0 : h 0 = durfeeNumTerm w 0 := by dsimp only [h]; simpa using hXmul 0
  have hdiff : (∑ n ∈ Finset.range (M + 1), durfeeNumTerm w n) - ∑ n ∈ Finset.range (M + 1), h n =
      ∑ m ∈ Finset.range M, (w * (X : R⟦X⟧) ^ m) * durfeeNumTerm (w * X) m := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ' _ M, h0, sub_self, add_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [h]; rw [hXmul (m + 1), ← one_sub_mul, hstep]
  have hh_sum : ∑ n ∈ Finset.range (M + 1), h n =
      (∑ n ∈ Finset.range (M + 1), durfeeNumTerm (w * X) n) -
        ∑ n ∈ Finset.range (M + 1), (w * (X : R⟦X⟧) ^ n) * durfeeNumTerm (w * X) n := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [h]; ring
  rw [hh_sum, Finset.sum_range_succ (fun n ↦ (w * (X : R⟦X⟧) ^ n) * durfeeNumTerm (w * X) n) M]
    at hdiff; linear_combination hdiff

private lemma X_pow_dvd_durfeeNumTerm_sum_sub_one [TopologicalSpace R] [T2Space R]
    (z : R⟦X⟧) (d : ℕ) : X ^ (d + 1) ∣ (∑ n ∈ Finset.range (d + 2), durfeeNumTerm z n) - 1 := by
  have hstep : ∀ w : R⟦X⟧, X ^ (d + 1) ∣ (∑ n ∈ Finset.range (d + 2), durfeeNumTerm w n) -
      ∑ n ∈ Finset.range (d + 2), durfeeNumTerm (w * X) n := fun w ↦ by
    rw [durfeeNumTerm_sum_step w (d + 1)]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) w) _)
  have hiter : ∀ N : ℕ, X ^ (d + 1) ∣ (∑ n ∈ Finset.range (d + 2), durfeeNumTerm z n) -
      ∑ n ∈ Finset.range (d + 2), durfeeNumTerm (z * (X : R⟦X⟧) ^ N) n := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := hstep (z * (X : R⟦X⟧) ^ N)
      rw [show z * (X : R⟦X⟧) ^ N * X = z * X ^ (N + 1) by rw [pow_succ]; ring] at hs
      simpa only [sub_add_sub_cancel] using dvd_add ih hs
  have htail : X ^ (d + 1) ∣
      (∑ n ∈ Finset.range (d + 2), durfeeNumTerm (z * (X : R⟦X⟧) ^ (d + 1)) n) - 1 := by
    rw [Finset.sum_range_succ' _ (d + 1), add_sub_assoc]
    refine dvd_add (Finset.dvd_sum fun n _ ↦ ?_) ?_
    · dsimp only [durfeeNumTerm]; rw [mul_pow, ← pow_mul]
      have hdvd : (X : R⟦X⟧) ^ (d + 1) ∣ z ^ (n + 1) * X ^ ((d + 1) * (n + 1)) :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _) _
    · have h1 : invOfUnit (1 : R⟦X⟧) 1 = 1 := by simpa using invOfUnit_mul (1 : R⟦X⟧) 1 (map_one _)
      simp only [durfeeNumTerm, Nat.zero_sub, mul_zero, pow_zero, one_mul, mul_one,
        QAnalogue.qPochhammer_zero, h1, tprodOneSub_def]
      exact X_pow_dvd_tprod_sub_prod_range (g := fun m : ℕ ↦ 1 - z * (X : R⟦X⟧) ^ (d + 1) * X ^ m)
        (fun e ↦ ⟨e + 1, fun m hm ↦ by
          rw [sub_sub_cancel_left]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _)⟩)
        d 0 fun m _ ↦ by
          rw [sub_sub_cancel_left]
          exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) z) _)
  simpa only [sub_add_sub_cancel] using dvd_add (hiter (d + 1)) htail

/-- **Formal Cauchy / Euler–Durfee identity** (Andrews (2.2.8), `\eqref{eq:2024july11_3}`) in
`R⟦X⟧`. -/
theorem hasSum_cauchy_durfee [TopologicalSpace R] [T2Space R] {z : R⟦X⟧}
    (hz : constantCoeff z = 0) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n - 1)) * z ^ n *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X n * QAnalogue.qPochhammer z X n) 1)
      (invOfUnit (∏' m : ℕ, (1 - z * (X : R⟦X⟧) ^ m)) 1) := by
  have hTcc : constantCoeff (tprodOneSub z) = 1 := cc_tprodOneSub hz
  have hge : ∀ d n : ℕ, d + 2 ≤ n → d + 1 ≤ n * (n - 1) := fun d n hn ↦ by
    have : d + 1 ≤ n - 1 := (by omega)
    have : (d + 2) * (d + 1) ≤ n * (n - 1) := Nat.mul_le_mul hn this; nlinarith
  refine hasSum_of_X_pow_dvd_sum_sub (· + 2) (fun d n hn ↦ dvd_X_pow_mul3 (hge d n hn) _ _)
    fun d ↦ coeff_eq_of_X_pow_dvd_sub ?_
  rw [← tprodOneSub_def]
  have hmul : ((∑ n ∈ Finset.range (d + 2), (X : R⟦X⟧) ^ (n * (n - 1)) * z ^ n *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X n * QAnalogue.qPochhammer z X n) 1) -
      invOfUnit (tprodOneSub z) 1) * tprodOneSub z =
      (∑ n ∈ Finset.range (d + 2), durfeeNumTerm z n) - 1 := by
    rw [sub_mul, invOfUnit_mul _ 1 hTcc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← invOfUnit_mul_invOfUnit (cc_qPochhammer constantCoeff_X n) (cc_qPochhammer hz n)]
    have hinv : invOfUnit (QAnalogue.qPochhammer z (X : R⟦X⟧) n) 1 * tprodOneSub z =
        tprodOneSub (z * X ^ n) := by
      rw [← qPochhammer_mul_tprodOneSub z n, ← mul_assoc,
        invOfUnit_mul _ 1 (cc_qPochhammer hz n), one_mul]
    calc _ = (X : R⟦X⟧) ^ (n * (n - 1)) * z ^ n *
          (invOfUnit (QAnalogue.qPochhammer z X n) 1 * tprodOneSub z) *
          invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X n) 1 := by ring
      _ = durfeeNumTerm z n := by rw [hinv]; rfl
  have hdvd := X_pow_dvd_durfeeNumTerm_sum_sub_one z d; rw [← hmul] at hdvd
  obtain ⟨u, hu⟩ : IsUnit (tprodOneSub z) := by
    rw [isUnit_iff_constantCoeff, hTcc]; exact isUnit_one
  have hdvd' := dvd_mul_of_dvd_left hdvd (u⁻¹ : (R⟦X⟧)ˣ).val
  have h1 : tprodOneSub z * (u⁻¹ : (R⟦X⟧)ˣ).val = 1 := by rw [← hu, Units.mul_inv]
  rwa [mul_assoc, h1, mul_one] at hdvd'

/-- `tsum` form of the formal Cauchy / Euler–Durfee identity in `R⟦X⟧`. -/
theorem tsum_cauchy_durfee [TopologicalSpace R] [T2Space R] {z : R⟦X⟧}
    (hz : constantCoeff z = 0) :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (n * (n - 1)) * z ^ n *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X n * QAnalogue.qPochhammer z X n) 1) =
      invOfUnit (∏' m : ℕ, (1 - z * (X : R⟦X⟧) ^ m)) 1 :=
  (hasSum_cauchy_durfee hz).tsum_eq

end FormalQSeries

/-! ### 2. Generating Functions for `countMexOdd` and `countMexEven` via `Nat.Partition.genFun` -/

section MexGenFun

private lemma coeff_genFun_exclude {R : Type*} [CommSemiring R] (m₀ m : ℕ) :
    (Nat.Partition.genFun (fun i _ ↦ if i = m₀ then (0 : R) else 1)).coeff m =
      (#{q : m.Partition | m₀ ∉ q.parts} : R) := by
  rw [Nat.Partition.coeff_genFun]
  have hprod : ∀ q : m.Partition,
      q.parts.toFinsupp.prod (fun i _ ↦ if i = m₀ then (0 : R) else 1) =
        if m₀ ∉ q.parts then (1 : R) else 0 := fun q ↦ by
    rw [Finsupp.prod, Multiset.toFinsupp_support]; by_cases hmem : m₀ ∈ q.parts
    · simp only [hmem, not_true_eq_false, ↓reduceIte]
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hmem) (by simp)
    · simp only [hmem, not_false_eq_true, ↓reduceIte]; refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i ≠ m₀ := fun h ↦ hmem (h ▸ Multiset.mem_toFinset.mp hi); simp [hne]
  simp_rw [hprod, Finset.sum_boole]

private def noPartEquivMex {n c r m : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (hm : m = r ^ 2 + (c - 1) * r) (h : m ≤ n) :
    {p : n.Partition // mexMod 2 c p = 2 * r + c} ≃
      {q : (n - m).Partition // 2 * r + c ∉ q.parts} where
  toFun p :=
    have hp := (mexMod_two_eq_iff hc1 hc2).mp p.2
    have hsub := sum_stepPartsMultiset_le_of_forall hc1 hp.1
    ⟨{ parts := p.1.parts - stepPartsMultiset c r
       parts_pos := fun ha ↦ p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
       parts_sum := by
         have hs := congrArg Multiset.sum (add_tsub_cancel_of_le hsub.1)
         rw [Multiset.sum_add, sum_stepPartsMultiset hc1, p.1.parts_sum] at hs
         omega },
      fun ha ↦ hp.2 (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)⟩
  invFun q :=
    ⟨{ parts := stepPartsMultiset c r + q.1.parts
       parts_pos := fun ha ↦ by
         rcases Multiset.mem_add.mp ha with ha1 | ha2
         · obtain ⟨k, _, rfl⟩ := mem_stepPartsMultiset_iff.mp ha1; omega
         · exact q.1.parts_pos ha2
       parts_sum := by
         rw [Multiset.sum_add, sum_stepPartsMultiset hc1, q.1.parts_sum]; omega },
      (mexMod_two_eq_iff hc1 hc2).mpr
        ⟨fun k hk ↦ Multiset.mem_add.mpr (Or.inl (mem_stepPartsMultiset_iff.mpr ⟨k, hk, rfl⟩)),
         fun ha ↦ by
           rcases Multiset.mem_add.mp ha with ha1 | ha2
           · obtain ⟨k, _, _⟩ := mem_stepPartsMultiset_iff.mp ha1; omega
           · exact q.2 ha2⟩⟩
  left_inv p := by
    ext1; apply Nat.Partition.ext
    exact add_tsub_cancel_of_le (sum_stepPartsMultiset_le_of_forall hc1
      ((mexMod_two_eq_iff hc1 hc2).mp p.2).1).1
  right_inv q := by ext1; apply Nat.Partition.ext; exact add_tsub_cancel_left _ _

/-- Generating function of `countMexOdd r` as `X ^ (r ^ 2) * Nat.Partition.genFun`. -/
theorem mk_countMexOdd_eq_X_pow_mul_genFun (R : Type*) [CommSemiring R] (r : ℕ) :
    (PowerSeries.mk fun n ↦ (countMexOdd r n : R)) =
      (X : R⟦X⟧) ^ (r ^ 2) *
        Nat.Partition.genFun (fun i _ ↦ if i = 2 * r + 1 then (0 : R) else 1) := by
  ext n; rw [coeff_mk, coeff_X_pow_mul']; split_ifs with hle
  · rw [coeff_genFun_exclude]; congr 1
    rw [countMexOdd_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
    simp_rw [mexOdd_def]
    exact Fintype.card_congr (noPartEquivMex le_rfl (by decide) (by simp) hle)
  · rw [countMexOdd_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero]

/-- Generating function of `countMexEven r` as `X ^ (r ^ 2 + r) * Nat.Partition.genFun`. -/
theorem mk_countMexEven_eq_X_pow_mul_genFun (R : Type*) [CommSemiring R] (r : ℕ) :
    (PowerSeries.mk fun n ↦ (countMexEven r n : R)) =
      (X : R⟦X⟧) ^ (r ^ 2 + r) *
        Nat.Partition.genFun (fun i _ ↦ if i = 2 * r + 2 then (0 : R) else 1) := by
  ext n; rw [coeff_mk, coeff_X_pow_mul']; split_ifs with hle
  · rw [coeff_genFun_exclude]; congr 1
    rw [countMexEven_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
    simp_rw [mexEven_def]
    exact Fintype.card_congr (noPartEquivMex (by decide) le_rfl (by simp) hle)
  · rw [countMexEven_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero]

private lemma X_pow_dvd_genFun_factor_sub_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m₀ : ℕ) : ∀ d, ∃ B, ∀ i, B ≤ i →
      X ^ (d + 1) ∣ (1 + ∑' j : ℕ, (if i + 1 = m₀ then (0 : R) else 1) •
        (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) - 1 := fun d ↦ ⟨d, fun i hi ↦ by
  rw [add_sub_cancel_left, X_pow_dvd_iff]; intro k hk
  have hs := (Nat.Partition.summable_genFun_term (fun a _ ↦ if a = m₀ then (0 : R) else 1)
    i).hasSum.map (coeff k) (WithPiTopology.continuous_coeff R k)
  rw [← hs.tsum_eq]
  have h0 : (fun j : ℕ ↦ coeff k ((if i + 1 = m₀ then (0 : R) else 1) •
      (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))) = fun _ ↦ 0 := funext fun j ↦ by
    have hne : k ≠ (i + 1) * (j + 1) := by nlinarith
    rw [map_smul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  rw [show (⇑(coeff k) ∘ fun j ↦ (if i + 1 = m₀ then (0 : R) else (1 : R)) •
    (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = _ from h0, tsum_zero]⟩

private lemma one_add_tsum_X_pow_mul_one_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {m : ℕ} (hm : m ≠ 0) :
    (1 + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ (m * (j + 1))) * (1 - (X : R⟦X⟧) ^ m) = 1 := by
  set s : R⟦X⟧ := 1 + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ (m * (j + 1))
  have hs_coeff : ∀ e : ℕ, coeff e s = if m ∣ e then 1 else 0 := fun e ↦ by
    have hsum := ((Nat.Partition.summable_genFun_term' (fun _ _ ↦ (1 : R)) hm).hasSum.map
      (coeff e) (WithPiTopology.continuous_coeff R e)).tsum_eq
    have heq : coeff e s = coeff e 1 + ∑' j : ℕ, coeff e ((1 : R) • (X : R⟦X⟧) ^ (m * (j + 1))) :=
      by simp only [s, map_add]; rw [← hsum]; rfl
    rw [heq]; rcases Nat.eq_zero_or_pos e with rfl | he
    · have h0 : (fun j : ℕ ↦ coeff 0 ((1 : R) • (X : R⟦X⟧) ^ (m * (j + 1)))) = fun _ ↦ 0 :=
        funext fun j ↦ by
          rw [one_smul, coeff_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h
            (Nat.ne_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.succ_pos j)))
      rw [h0, tsum_zero, add_zero, coeff_zero_eq_constantCoeff, map_one,
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero m) h]
    · rw [coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h he.ne', zero_add]
      by_cases hdvd : m ∣ e
      · obtain ⟨q, rfl⟩ := hdvd
        have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ he.ne' (by simp [h0])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right m q) h, tsum_eq_single (q - 1)]
        · rw [one_smul, coeff_X_pow,
            ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Nat.sub_add_cancel hq]) h]
        · intro j hj; rw [one_smul, coeff_X_pow]; exact ite_eq_right_iff.mpr fun heq ↦ absurd
            (by have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) heq; omega) hj
      · have h0 : (fun j : ℕ ↦ coeff e ((1 : R) • (X : R⟦X⟧) ^ (m * (j + 1)))) = fun _ ↦ 0 :=
          funext fun j ↦ by
            rw [one_smul, coeff_X_pow]
            exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨j + 1, heq⟩ hdvd
        rw [h0, tsum_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
  ext d; rw [mul_sub, mul_one, mul_comm s ((X : R⟦X⟧) ^ m), map_sub, coeff_X_pow_mul', coeff_one]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [hs_coeff, Nat.not_le_of_gt (Nat.pos_of_ne_zero hm)]
  · simp only [hd0.ne', ↓reduceIte]; by_cases hle : m ≤ d
    · simp only [hle, ↓reduceIte, hs_coeff]; by_cases hd : m ∣ d
      · simp only [hd, Nat.dvd_sub hd (dvd_refl m), ↓reduceIte, sub_self]
      · have hnd : ¬ m ∣ d - m := fun h ↦
          hd (by rw [← Nat.sub_add_cancel hle]; exact Nat.dvd_add h (dvd_refl m))
        simp only [hd, hnd, ↓reduceIte, sub_zero]
    · have hnd : ¬ m ∣ d := fun h ↦ hd0.ne' (Nat.eq_zero_of_dvd_of_lt h (Nat.lt_of_not_ge hle))
      simp only [hle, ↓reduceIte, hs_coeff, hnd, sub_zero]

private lemma genFun_exclude_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {m₀ : ℕ} (hm₀ : 0 < m₀) :
    Nat.Partition.genFun (fun i _ ↦ if i = m₀ then (0 : R) else 1) *
        ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1)) = 1 - (X : R⟦X⟧) ^ m₀ := by
  rw [Nat.Partition.genFun_eq_tprod, tprod_mul_tprod (X_pow_dvd_genFun_factor_sub_one m₀)
    (fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩)]
  have hfac : (fun i : ℕ ↦ (1 + ∑' j : ℕ, (if i + 1 = m₀ then (0 : R) else 1) •
        (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) * (1 - (X : R⟦X⟧) ^ (i + 1))) =
      fun i : ℕ ↦ if i = m₀ - 1 then 1 - (X : R⟦X⟧) ^ m₀ else 1 := by
    funext i; by_cases hi : i = m₀ - 1
    · have hi1 : i + 1 = m₀ := by omega
      have h0 : (fun j : ℕ ↦ (if i + 1 = m₀ then (0 : R) else (1 : R)) •
          (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = fun _ ↦ 0 := funext fun j ↦ by simp [hi1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, h0, tsum_zero, add_zero, one_mul, hi1]
    · have hne : i + 1 ≠ m₀ := by omega
      have heq : (fun j : ℕ ↦ (if i + 1 = m₀ then (0 : R) else (1 : R)) •
            (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          fun j ↦ (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := funext fun j ↦ by simp [hne]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, heq]
      exact one_add_tsum_X_pow_mul_one_sub (Nat.succ_ne_zero i)
  rw [hfac, tprod_ite_eq]

private lemma invOfUnit_tprod_one_sub_X_pow_succ_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (g : R⟦X⟧) (a m₀ : ℕ)
    (hg : g * ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1)) = (X : R⟦X⟧) ^ a - (X : R⟦X⟧) ^ (a + m₀)) :
    g = ((X : R⟦X⟧) ^ a - (X : R⟦X⟧) ^ (a + m₀)) *
      invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
  have hu : IsUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) := by
    rw [isUnit_iff_constantCoeff, cc_tprod_one_sub_X_pow_succ]; exact isUnit_one
  refine hu.mul_right_cancel ?_
  rw [mul_assoc, invOfUnit_mul _ 1 cc_tprod_one_sub_X_pow_succ, mul_one, hg]

/-- Infinite-product generating series for `countMexOdd r` in `R⟦X⟧`. -/
theorem mk_countMexOdd_eq_sub_mul_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) : (PowerSeries.mk fun n ↦ (countMexOdd r n : R)) =
      ((X : R⟦X⟧) ^ (r ^ 2) - (X : R⟦X⟧) ^ ((r + 1) ^ 2)) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
  rw [show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring]
  refine invOfUnit_tprod_one_sub_X_pow_succ_eq _ (r ^ 2) (2 * r + 1) ?_
  rw [mk_countMexOdd_eq_X_pow_mul_genFun, mul_assoc,
    genFun_exclude_mul_tprod (Nat.succ_pos _), mul_sub, mul_one, ← pow_add]

/-- Infinite-product generating series for `countMexEven r` in `R⟦X⟧`. -/
theorem mk_countMexEven_eq_sub_mul_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) : (PowerSeries.mk fun n ↦ (countMexEven r n : R)) =
      ((X : R⟦X⟧) ^ (r ^ 2 + r) - (X : R⟦X⟧) ^ ((r + 1) ^ 2 + (r + 1))) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
  rw [show (r + 1) ^ 2 + (r + 1) = (r ^ 2 + r) + (2 * r + 2) by ring]
  refine invOfUnit_tprod_one_sub_X_pow_succ_eq _ (r ^ 2 + r) (2 * r + 2) ?_
  rw [mk_countMexEven_eq_X_pow_mul_genFun, mul_assoc,
    genFun_exclude_mul_tprod (Nat.succ_pos _), mul_sub, mul_one, ← pow_add]

end MexGenFun

/-! ### 3. Proposition `prop:2024oct16_2`, Remark 1, and Remark 3 in `R⟦X⟧` -/

section BosonicSeriesAndBailey

variable {R : Type*} [CommRing R]

private lemma hasSum_scale_shift [TopologicalSpace R] [T2Space R] {u f : ℕ → R⟦X⟧} {S : R⟦X⟧}
    (L : ℕ) (c : R⟦X⟧) (hu : HasSum u S) (hsupp_u : ∀ d k, d + 2 ≤ k → X ^ (d + 1) ∣ u k)
    (hlow : ∀ n < L, f n = 0) (hterm : ∀ k, c * u k = f (L + k))
    (hsupp_f : ∀ d n, L + d + 2 ≤ n → X ^ (d + 1) ∣ f n) : HasSum f (c * S) := by
  refine hasSum_of_X_pow_dvd_sum_sub (fun d ↦ L + d + 2) hsupp_f fun d ↦
    coeff_eq_of_X_pow_dvd_sub ?_
  rw [show L + d + 2 = L + (d + 2) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun n hn ↦ hlow n (Finset.mem_range.mp hn)), zero_add]
  simp_rw [← hterm, ← Finset.mul_sum, ← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_dvd_sum_sub_of_hasSum hu (hsupp_u d)) c

private lemma hasSum_conjugate_bailey_shift [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) (L : ℕ) :
    HasSum
      (fun r : ℕ ↦ if L ≤ r then a ^ r * (X : R⟦X⟧) ^ (r ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (r - L) *
          QAnalogue.qPochhammer (a * X) X (r + L)) 1 else 0)
      (a ^ L * (X : R⟦X⟧) ^ (L ^ 2) *
        invOfUnit (∏' m : ℕ, (1 - a * (X : R⟦X⟧) ^ (m + 1))) 1) := by
  set z : R⟦X⟧ := a * (X : R⟦X⟧) ^ (2 * L + 1)
  have hz : constantCoeff z = 0 := by simp [z]
  have hdurf := hasSum_cauchy_durfee (R := R) hz; rw [← tprodOneSub_def] at hdurf
  have hPinf_eq : QAnalogue.qPochhammer (a * X) (X : R⟦X⟧) (2 * L) * tprodOneSub z =
      tprodOneSub (a * X) := by
    have hs := qPochhammer_mul_tprodOneSub (a * X) (2 * L)
    rwa [show a * (X : R⟦X⟧) * X ^ (2 * L) = z by simp only [z]; rw [mul_assoc, ← pow_succ']] at hs
  have hcc_qP := cc_qPochhammer (R := R) (w := a * X) (by simp) (2 * L)
  have hPinf : tprodOneSub (a * X) = ∏' m : ℕ, (1 - a * (X : R⟦X⟧) ^ (m + 1)) := by
    rw [tprodOneSub_def]; exact tprod_congr fun m ↦ by rw [mul_assoc, ← pow_succ']
  have hconst : (a ^ L * (X : R⟦X⟧) ^ (L ^ 2) *
      invOfUnit (QAnalogue.qPochhammer (a * X) (X : R⟦X⟧) (2 * L)) 1) *
      invOfUnit (tprodOneSub z) 1 =
      a ^ L * (X : R⟦X⟧) ^ (L ^ 2) * invOfUnit (∏' m : ℕ, (1 - a * (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [mul_assoc, invOfUnit_mul_invOfUnit hcc_qP (cc_tprodOneSub hz), hPinf_eq, hPinf]
  rw [← hconst]; refine hasSum_scale_shift L _ hdurf (fun d k hk ↦ by
    have hk1 : d + 1 ≤ k - 1 := (by omega)
    exact dvd_X_pow_mul3 (by nlinarith) _ _)
    (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)) (fun k ↦ ?_)
    fun d r hr ↦ by
      split_ifs with hLr
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _
      · simp
  have hadd_qp : QAnalogue.qPochhammer (a * X) (X : R⟦X⟧) (L + k + L) =
      QAnalogue.qPochhammer (a * X) X (2 * L) * QAnalogue.qPochhammer z X k := by
    rw [show L + k + L = 2 * L + k by omega, QAnalogue.qPochhammer_add,
      show a * (X : R⟦X⟧) * X ^ (2 * L) = z by simp only [z]; rw [mul_assoc, ← pow_succ']]
  have hcc1 : constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X k *
      QAnalogue.qPochhammer z X k) = 1 := by
    rw [map_mul, cc_qPochhammer constantCoeff_X k, cc_qPochhammer hz k, mul_one]
  have hcc2 : constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X (L + k - L) *
      QAnalogue.qPochhammer (a * X) X (L + k + L)) = 1 := by
    rw [map_mul, cc_qPochhammer constantCoeff_X (L + k - L),
      cc_qPochhammer (w := a * X) (by simp) (L + k + L), mul_one]
  have hinv := invOfUnit_mul_eq_mul_invOfUnit hcc_qP hcc1 hcc2 (q := (1 : R⟦X⟧))
    (by rw [one_mul, Nat.add_sub_cancel_left, hadd_qp]; ring)
  rw [one_mul] at hinv
  have hexp : L ^ 2 + (k * (k - 1) + (2 * L + 1) * k) = (L + k) ^ 2 := by
    cases k with | zero => simp | succ k => rw [Nat.add_sub_cancel]; ring
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right L k) h]
  calc _ = a ^ (L + k) * (X : R⟦X⟧) ^ (L ^ 2 + (k * (k - 1) + (2 * L + 1) * k)) *
          (invOfUnit (QAnalogue.qPochhammer (a * X) (X : R⟦X⟧) (2 * L)) 1 *
            invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X k * QAnalogue.qPochhammer z X k) 1) := by
        simp only [z, mul_pow, ← pow_mul, pow_add]; ring
    _ = _ := by rw [hexp, hinv]

/-- **Conjugate Bailey pair identity** in `R⟦X⟧` (Section 3, Remark 3). -/
theorem gammaL_eq_tsum_delta [TopologicalSpace R] [T2Space R] (a : R⟦X⟧) (L : ℕ) :
    a ^ L * (X : R⟦X⟧) ^ (L ^ 2) * invOfUnit (∏' m : ℕ, (1 - a * (X : R⟦X⟧) ^ (m + 1))) 1 =
      ∑' r : ℕ, if L ≤ r then a ^ r * (X : R⟦X⟧) ^ (r ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (r - L) *
          QAnalogue.qPochhammer (a * X) X (r + L)) 1 else 0 :=
  (hasSum_conjugate_bailey_shift a L).tsum_eq.symm

/-- Conjugate Bailey pair identity specialized at `a = 1` in `R⟦X⟧`. -/
theorem gammaL_one_eq_tsum_delta [TopologicalSpace R] [T2Space R] (L : ℕ) :
    (X : R⟦X⟧) ^ (L ^ 2) * invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 =
      ∑' r : ℕ, if L ≤ r then (X : R⟦X⟧) ^ (r ^ 2) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (r - L) *
          QAnalogue.qPochhammer (X : R⟦X⟧) X (r + L)) 1 else 0 := by
  simpa only [one_pow, one_mul] using gammaL_eq_tsum_delta (R := R) (1 : R⟦X⟧) L

/-- Conjugate Bailey pair identity specialized at `a = X` in `R⟦X⟧`. -/
theorem gammaL_X_eq_tsum_delta [TopologicalSpace R] [T2Space R] (L : ℕ) :
    (X : R⟦X⟧) ^ (L ^ 2 + L) * invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 2))) 1 =
      ∑' r : ℕ, if L ≤ r then (X : R⟦X⟧) ^ (r ^ 2 + r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (r - L) *
          QAnalogue.qPochhammer ((X : R⟦X⟧) ^ 2) X (r + L)) 1 else 0 := by
  have h := gammaL_eq_tsum_delta (R := R) (X : R⟦X⟧) L
  have hpow : ∀ n : ℕ, (X : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n ^ 2) = (X : R⟦X⟧) ^ (n ^ 2 + n) :=
    fun n ↦ by rw [← pow_add, add_comm]
  have hfac : (fun m : ℕ ↦ 1 - (X : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) =
      fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (m + 2) := funext fun m ↦ by rw [← pow_succ']
  rw [hpow L, hfac] at h
  refine h.trans (tsum_congr fun r ↦ ?_); split_ifs <;> [rw [hpow r, sq (X : R⟦X⟧)]; rfl]

/-- Formal series evaluation of the one-sided Gaussian-polynomial sum in `R⟦X⟧`
(`\eqref{eq:2025june23_1}`, `\eqref{eq:2025june23_2}`). -/
theorem hasSum_intQBinom_div [TopologicalSpace R] [T2Space R] (a r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2 + a * n) *
        intQBinom (X : R⟦X⟧) (2 * n + a) ((n : ℤ) - r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1)
      ((X : R⟦X⟧) ^ (r ^ 2 + a * r) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1) := by
  have hb := hasSum_conjugate_bailey_shift ((X : R⟦X⟧) ^ a) r
  have hP : tprodOneSub ((X : R⟦X⟧) ^ (a + 1)) =
      ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (m + 1)) :=
    tprod_congr fun m ↦ by rw [← pow_add, ← pow_add, show a + 1 + m = a + (m + 1) by omega]
  have hPinf_eq : QAnalogue.qPochhammer (X : R⟦X⟧) X a *
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (m + 1))) =
      ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1)) := by
    have hs := qPochhammer_mul_tprodOneSub (X : R⟦X⟧) a
    rwa [tprodOneSub_X_eq, show (X : R⟦X⟧) * X ^ a = X ^ (a + 1) by rw [← pow_succ'], hP] at hs
  have hcc_a := cc_qPochhammer (R := R) constantCoeff_X a
  have hcc_sub : constantCoeff (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (m + 1))) = 1 := by
    rw [← hP]; exact cc_tprodOneSub (by simp)
  have hconst : invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X a) 1 *
      (((X : R⟦X⟧) ^ a) ^ r * (X : R⟦X⟧) ^ (r ^ 2) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (m + 1))) 1) =
      (X : R⟦X⟧) ^ (r ^ 2 + a * r) * invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
    calc _ = (((X : R⟦X⟧) ^ a) ^ r * (X : R⟦X⟧) ^ (r ^ 2)) *
            (invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X a) 1 *
              invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (m + 1))) 1) := by ring
      _ = _ := by rw [invOfUnit_mul_invOfUnit hcc_a hcc_sub, hPinf_eq, ← pow_mul, ← pow_add,
        show a * r + r ^ 2 = r ^ 2 + a * r by ring]
  rw [← hconst]; refine hasSum_scale_shift 0 _ hb (fun d n hn ↦ by
    split_ifs with hrn
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _
    · simp) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun n ↦ ?_)
    (fun d n hn ↦ dvd_X_pow_mul3 (by nlinarith) _ _)
  rw [zero_add]; by_cases hnr : r ≤ n
  · simp only [hnr, ↓reduceIte]
    have hqb := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (X : R⟦X⟧)
      (n := 2 * n + a) (k := n - r) (by omega)
    have hadd_qp : QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a - (n - r)) =
        QAnalogue.qPochhammer (X : R⟦X⟧) X a *
          QAnalogue.qPochhammer ((X : R⟦X⟧) ^ a * X) X (n + r) := by
      rw [show 2 * n + a - (n - r) = a + (n + r) by omega, QAnalogue.qPochhammer_add, mul_comm X]
    have hcc1 : constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X (n - r) *
        QAnalogue.qPochhammer ((X : R⟦X⟧) ^ a * X) X (n + r)) = 1 := by
      rw [map_mul, cc_qPochhammer constantCoeff_X, cc_qPochhammer (by simp) _, mul_one]
    have hinv := invOfUnit_mul_eq_mul_invOfUnit hcc_a hcc1
      (cc_qPochhammer (R := R) constantCoeff_X (2 * n + a))
      (q := QAnalogue.qBinom (X : R⟦X⟧) (2 * n + a) (n - r)) (by rw [← hqb, hadd_qp]; ring)
    rw [show (n : ℤ) - r = ((n - r : ℕ) : ℤ) by omega, intQBinom_natCast]
    calc _ = ((X : R⟦X⟧) ^ (a * n) * (X : R⟦X⟧) ^ (n ^ 2)) *
            (invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X a) 1 *
              invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (n - r) *
                QAnalogue.qPochhammer ((X : R⟦X⟧) ^ a * X) X (n + r)) 1) := by rw [← pow_mul]; ring
      _ = _ := by rw [← pow_add, add_comm (a * n), hinv]; ring
  · rw [intQBinom_of_neg _ _ (by omega)]; simp only [hnr, ↓reduceIte, mul_zero, zero_mul]

private lemma hasSum_bosonicZ_sub [TopologicalSpace R] [T2Space R] (a r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2 + a * n) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n a r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1)
      (((X : R⟦X⟧) ^ (r ^ 2 + a * r) - (X : R⟦X⟧) ^ ((r + 1) ^ 2 + a * (r + 1))) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1) := by
  have halg : algebraMap R[X] R⟦X⟧ (Polynomial.X : R[X]) = (X : R⟦X⟧) := by
    rw [algebraMap_apply']; simp
  have hterm : ∀ n : ℕ, (X : R⟦X⟧) ^ (n ^ 2 + a * n) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n a r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1 =
      (X : R⟦X⟧) ^ (n ^ 2 + a * n) * intQBinom (X : R⟦X⟧) (2 * n + a) ((n : ℤ) - r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1 -
      (X : R⟦X⟧) ^ (n ^ 2 + a * n) *
        intQBinom (X : R⟦X⟧) (2 * n + a) ((n : ℤ) - ↑(r + 1)) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + a)) 1 := fun n ↦ by
    rw [map_bosonicZ, halg, bosonicZ_def,
      show (n : ℤ) - r - 1 = (n : ℤ) - ↑(r + 1) by omega]; ring
  simp_rw [hterm, sub_mul]
  exact hasSum_sub_of_X_pow_dvd (hasSum_intQBinom_div a r) (hasSum_intQBinom_div a (r + 1))
    (· + 1) (fun _ _ _ ↦ dvd_X_pow_mul3 (by nlinarith) _ _)
    (fun _ _ _ ↦ dvd_X_pow_mul3 (by nlinarith) _ _)

/-- **Generating function for $p^{(r)}_{2,1}(n)$ via bosonic forms** (`\eqref{eq:2024nov21_1}`) in
`R⟦X⟧`. -/
theorem hasSum_countMexOdd [TopologicalSpace R] [T2Space R] (r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 0 r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1)
      (PowerSeries.mk fun n ↦ (countMexOdd r n : R)) := by
  rw [mk_countMexOdd_eq_sub_mul_invOfUnit]
  simpa only [zero_mul, add_zero] using hasSum_bosonicZ_sub (R := R) 0 r

/-- **Generating function for $p^{(r)}_{2,2}(n)$ via bosonic forms** (`\eqref{eq:2024nov21_2}`) in
`R⟦X⟧`. -/
theorem hasSum_countMexEven [TopologicalSpace R] [T2Space R] (r : ℕ) :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2 + n) *
        algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 1 r) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1)
      (PowerSeries.mk fun n ↦ (countMexEven r n : R)) := by
  rw [mk_countMexEven_eq_sub_mul_invOfUnit]
  simpa only [one_mul] using hasSum_bosonicZ_sub (R := R) 1 r

/-- **Andrews–Newman generating series for $p_{2,2}(n)$** (`\eqref{eq:2024dec25_1}`) in `R⟦X⟧`. -/
theorem hasSum_countMexEvenModFour [TopologicalSpace R] [T2Space R] :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n ^ 2 + n) *
        algebraMap R[X] R⟦X⟧ (andrewsNewmanB (Polynomial.X : R[X]) n) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1)
      (PowerSeries.mk fun n ↦ (countMexEvenModFour n : R)) := by
  refine hasSum_of_X_pow_dvd_sum_sub (· + 1)
    (fun _ _ _ ↦ dvd_X_pow_mul3 (by nlinarith) _ _) fun d ↦ ?_
  have hsum_b :
      ∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (n ^ 2 + n) *
        algebraMap R[X] R⟦X⟧ (andrewsNewmanB (Polynomial.X : R[X]) n) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1 =
      ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (n ^ 2 + n) *
          algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 1 (2 * m)) *
          invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.mem_range] at hn
    rw [← sum_even_bosonicZ_eq_andrewsNewmanB_of_lt (Polynomial.X : R[X])
      (n := n) (M := d + 1) (by omega), map_sum, Finset.mul_sum, Finset.sum_mul]
  have hdvd : X ^ (d + 1) ∣
      (∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        (X : R⟦X⟧) ^ (n ^ 2 + n) *
          algebraMap R[X] R⟦X⟧ (bosonicZ (Polynomial.X : R[X]) n 1 (2 * m)) *
          invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1) -
      ∑ m ∈ Finset.range (d + 1), (PowerSeries.mk fun k ↦ (countMexEven (2 * m) k : R)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun m _ ↦ ?_
    exact X_pow_dvd_sum_sub_of_hasSum (hasSum_countMexEven (2 * m))
      fun _ _ ↦ dvd_X_pow_mul3 (by nlinarith) _ _
  rw [hsum_b, coeff_eq_of_X_pow_dvd_sub hdvd, map_sum, coeff_mk]
  simp_rw [coeff_mk]; rw [countMexEvenModFour_eq_sum_range d, Nat.cast_sum]

end BosonicSeriesAndBailey

/-! ### 4. Complex Analytic Specialization via `QCalculus.tsum_durfee` and Concrete Witnesses -/

section AnalyticAndWitnesses

private lemma pow_intQBinom_div_eq_durfee {q : ℂ} (hq : ‖q‖ < 1) (a r k : ℕ) :
    q ^ ((r + k) ^ 2 + a * (r + k)) *
        intQBinom q (2 * (r + k) + a) (((r + k : ℕ) : ℤ) - r) /
        TauCeti.qPochhammer q q (2 * (r + k) + a) =
      (q ^ (r ^ 2 + a * r) / TauCeti.qPochhammer q q (2 * r + a)) *
        (q ^ (k * (k - 1)) * (q ^ (2 * r + a + 1)) ^ k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (2 * r + a + 1)) q k)) := by
  have hqb : QAnalogue.qBinom q (2 * (r + k) + a) k *
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * r + a + k) =
      TauCeti.qPochhammer q q (2 * (r + k) + a) := by
    simpa [QAnalogue.qPochhammer_def, TauCeti.qPochhammer_def,
      show 2 * (r + k) + a - k = 2 * r + a + k by omega] using
      QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer q (n := 2 * (r + k) + a) (k := k) (by omega)
  have hadd : TauCeti.qPochhammer q q (2 * r + a + k) =
      TauCeti.qPochhammer q q (2 * r + a) * TauCeti.qPochhammer (q ^ (2 * r + a + 1)) q k := by
    rw [TauCeti.qPochhammer_add, pow_succ']
  have hne1 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * (r + k) + a)
  have hne2 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * r + a)
  have hne3 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have hne4 : TauCeti.qPochhammer (q ^ (2 * r + a + 1)) q k ≠ 0 := by
    have h := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * r + a + k)
    rw [hadd] at h; exact right_ne_zero_of_mul h
  have hexp : q ^ ((r + k) ^ 2 + a * (r + k)) =
      q ^ (r ^ 2 + a * r) * (q ^ (k * (k - 1)) * (q ^ (2 * r + a + 1)) ^ k) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
    cases k with | zero => simp | succ k => rw [Nat.add_sub_cancel]; ring
  rw [show (((r + k : ℕ) : ℤ) - r) = (k : ℤ) by omega, intQBinom_natCast, hexp]
  field_simp [hne1, hne2, hne3, hne4]
  calc _ = q ^ (r ^ 2 + a * r) * q ^ (k * (k - 1)) * (q ^ (2 * r + a + 1)) ^ k *
          (QAnalogue.qBinom q (2 * (r + k) + a) k * TauCeti.qPochhammer q q k *
            TauCeti.qPochhammer q q (2 * r + a + k)) := by rw [hadd]; ring
    _ = _ := by rw [hqb]

private lemma summable_and_tsum_intQBinom_complex {q : ℂ} (hq : ‖q‖ < 1) (a r : ℕ) :
    Summable (fun n : ℕ ↦ q ^ (n ^ 2 + a * n) *
        intQBinom q (2 * n + a) ((n : ℤ) - r) / TauCeti.qPochhammer q q (2 * n + a)) ∧
      (∑' n : ℕ, q ^ (n ^ 2 + a * n) *
          intQBinom q (2 * n + a) ((n : ℤ) - r) / TauCeti.qPochhammer q q (2 * n + a)) =
        q ^ (r ^ 2 + a * r) / TauCeti.qPochhammerInf q q := by
  set z : ℂ := q ^ (2 * r + a + 1)
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  have hz : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz_norm
  have hdurf_sum : Summable fun k : ℕ ↦ q ^ (k * (k - 1)) * z ^ k /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer z q k) := by
    refine ((QCalculus.summable_norm_durfee_mul_qPochhammerInf hq z).of_norm.div_const
      (TauCeti.qPochhammerInf z q)).congr fun k ↦ ?_
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z k
    have hne_rem : TauCeti.qPochhammerInf (z * q ^ k) q ≠ 0 := by
      rw [hfac] at hz; exact right_ne_zero_of_mul hz
    rw [hfac]; field_simp [hne_rem]
  have hfull_sum : Summable fun n : ℕ ↦ q ^ (n ^ 2 + a * n) *
      intQBinom q (2 * n + a) ((n : ℤ) - r) / TauCeti.qPochhammer q q (2 * n + a) := by
    rw [← summable_nat_add_iff r]
    exact ((hdurf_sum.mul_left (q ^ (r ^ 2 + a * r) / TauCeti.qPochhammer q q (2 * r + a))).congr
      fun k ↦ (pow_intQBinom_div_eq_durfee hq a r k).symm).congr fun k ↦ by rw [add_comm k r]
  refine ⟨hfull_sum, ?_⟩; rw [← hfull_sum.sum_add_tsum_nat_add r]
  have hzero : (∑ n ∈ Finset.range r, q ^ (n ^ 2 + a * n) *
      intQBinom q (2 * n + a) ((n : ℤ) - r) / TauCeti.qPochhammer q q (2 * n + a)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [intQBinom_of_neg _ _ (by rw [Finset.mem_range] at hn; omega), mul_zero, zero_div]
  have hadd_tsum : (∑' k : ℕ, q ^ ((k + r) ^ 2 + a * (k + r)) *
      intQBinom q (2 * (k + r) + a) (((k + r : ℕ) : ℤ) - r) /
      TauCeti.qPochhammer q q (2 * (k + r) + a)) =
      (q ^ (r ^ 2 + a * r) / TauCeti.qPochhammer q q (2 * r + a)) *
        (∑' k : ℕ, q ^ (k * (k - 1)) * z ^ k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer z q k)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [add_comm k r]; exact pow_intQBinom_div_eq_durfee hq a r k
  rw [hzero, zero_add, hadd_tsum, QCalculus.tsum_durfee hq hz]
  have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (2 * r + a); rw [← pow_succ'] at hinf
  have hne1 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * r + a)
  change TauCeti.qPochhammerInf q q = TauCeti.qPochhammer q q (2 * r + a) *
    TauCeti.qPochhammerInf z q at hinf
  rw [hinf]; field_simp [hne1, hz]

private lemma tsum_bosonicZ_complex {q : ℂ} (hq : ‖q‖ < 1) (a r : ℕ) :
    (∑' n : ℕ, q ^ (n ^ 2 + a * n) * bosonicZ q n a r / TauCeti.qPochhammer q q (2 * n + a)) =
      (q ^ (r ^ 2 + a * r) - q ^ ((r + 1) ^ 2 + a * (r + 1))) / TauCeti.qPochhammerInf q q := by
  have ⟨hs1, ht1⟩ := summable_and_tsum_intQBinom_complex hq a r
  have ⟨hs2, ht2⟩ := summable_and_tsum_intQBinom_complex hq a (r + 1)
  have hterm : ∀ n : ℕ,
      q ^ (n ^ 2 + a * n) * bosonicZ q n a r / TauCeti.qPochhammer q q (2 * n + a) =
      (q ^ (n ^ 2 + a * n) * intQBinom q (2 * n + a) ((n : ℤ) - r) /
        TauCeti.qPochhammer q q (2 * n + a)) -
      (q ^ (n ^ 2 + a * n) * intQBinom q (2 * n + a) ((n : ℤ) - ↑(r + 1)) /
        TauCeti.qPochhammer q q (2 * n + a)) := fun n ↦ by
    rw [bosonicZ_def, show (n : ℤ) - r - 1 = (n : ℤ) - ↑(r + 1) by omega]; ring
  simp_rw [hterm]; rw [hs1.tsum_sub hs2, ht1, ht2]; ring

/-- Complex analytic specialization of the odd-mex bosonic generating series for `‖q‖ < 1`. -/
theorem tsum_bosonicZ_zero_complex {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    (∑' n : ℕ, q ^ (n ^ 2) * bosonicZ q n 0 r / TauCeti.qPochhammer q q (2 * n)) =
      q ^ (r ^ 2) * (1 - q ^ (2 * r + 1)) / TauCeti.qPochhammerInf q q := by
  simpa only [zero_mul, add_zero, show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add,
    ← mul_sub, ← mul_one_sub] using tsum_bosonicZ_complex hq 0 r

/-- Complex analytic specialization of the even-mex bosonic generating series for `‖q‖ < 1`. -/
theorem tsum_bosonicZ_one_complex {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    (∑' n : ℕ, q ^ (n ^ 2 + n) * bosonicZ q n 1 r / TauCeti.qPochhammer q q (2 * n + 1)) =
      q ^ (r ^ 2 + r) * (1 - q ^ (2 * r + 2)) / TauCeti.qPochhammerInf q q := by
  simpa only [one_mul, show (r + 1) ^ 2 + (r + 1) = (r ^ 2 + r) + (2 * r + 2) by ring, pow_add,
    ← mul_sub, ← mul_one_sub] using tsum_bosonicZ_complex hq 1 r

private lemma partition_two_cases (p : (2 : ℕ).Partition) :
    p = Nat.Partition.indiscrete 2 ∨ p = TauCeti.Nat.Partition.ones 2 := by
  by_cases h2 : 2 ∈ p.parts
  · left; apply Nat.Partition.ext; obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
    have hsum : s.sum = 0 := by have := p.parts_sum; rw [hs, Multiset.sum_cons] at this; omega
    have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
      (p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)).ne' (Multiset.sum_eq_zero_iff.mp hsum x hx)
    rw [hs, hs0, Nat.Partition.indiscrete_parts (by decide)]; rfl
  · right; apply Nat.Partition.ext
    have hall1 : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
      have := p.parts_pos hx; have := p.le_of_mem_parts hx; have : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
      omega
    have hrep := Multiset.eq_replicate_card.mpr hall1
    have hcard : p.parts.card = 2 := by
      have := congrArg Multiset.sum hrep; simpa [p.parts_sum] using this.symm
    rw [hrep, hcard, TauCeti.Nat.Partition.ones_parts]

private lemma card_partition_filter_two {f : (2 : ℕ).Partition → ℕ} {a b v : ℕ}
    (h1 : f (Nat.Partition.indiscrete 2) = a) (h2 : f (TauCeti.Nat.Partition.ones 2) = b)
    (hne : a ≠ b) (hv : v = a ∨ v = b) : #{p : (2 : ℕ).Partition | f p = v} = 1 := by
  rw [Finset.card_eq_one]; rcases hv with rfl | rfl
  · refine ⟨Nat.Partition.indiscrete 2, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, fun p hp ↦ ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases partition_two_cases p with rfl | rfl <;> [rfl; exact absurd (h2 ▸ hp) hne.symm]
  · refine ⟨TauCeti.Nat.Partition.ones 2, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, fun p hp ↦ ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases partition_two_cases p with rfl | rfl <;> [exact absurd (h1 ▸ hp) hne; rfl]

private lemma countMexOdd_and_Even_one_two :
    (countMexOdd 0 1 = 0 ∧ countMexOdd 1 1 = 1 ∧
      countMexOdd 0 2 = 1 ∧ countMexOdd 1 2 = 1) ∧
    (countMexEven 0 1 = 1 ∧ countMexEven 1 1 = 0 ∧
      countMexEven 0 2 = 1 ∧ countMexEven 1 2 = 1) := by
  have ho1 : ∀ p : (1 : ℕ).Partition, mexOdd p = 3 := fun p ↦
    (mexOdd_eq_two_mul_add_one_iff (r := 1)).mpr
      ⟨fun k hk ↦ by obtain rfl : k = 0 := (by omega); simp,
       by rw [Nat.Partition.partition_one_parts]; decide⟩
  have he1 : ∀ p : (1 : ℕ).Partition, mexEven p = 2 := fun p ↦
    (mexEven_eq_two_mul_add_two_iff (r := 0)).mpr
      ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by rw [Nat.Partition.partition_one_parts]; decide⟩
  have hoi : mexOdd (Nat.Partition.indiscrete 2) = 1 :=
    (mexOdd_eq_two_mul_add_one_iff (r := 0)).mpr
      ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
       by rw [Nat.Partition.indiscrete_parts (by decide)]; decide⟩
  have hoo : mexOdd (TauCeti.Nat.Partition.ones 2) = 3 :=
    (mexOdd_eq_two_mul_add_one_iff (r := 1)).mpr
      ⟨fun k hk ↦ by
        obtain rfl : k = 0 := (by omega)
        rw [TauCeti.Nat.Partition.ones_parts]; decide,
       by rw [TauCeti.Nat.Partition.ones_parts]; decide⟩
  have hei : mexEven (Nat.Partition.indiscrete 2) = 4 :=
    (mexEven_eq_two_mul_add_two_iff (r := 1)).mpr
      ⟨fun k hk ↦ by
        obtain rfl : k = 0 := (by omega)
        rw [Nat.Partition.indiscrete_parts (by decide)]; decide,
       by rw [Nat.Partition.indiscrete_parts (by decide)]; decide⟩
  have heo : mexEven (TauCeti.Nat.Partition.ones 2) = 2 :=
    (mexEven_eq_two_mul_add_two_iff (r := 0)).mpr
      ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by rw [TauCeti.Nat.Partition.ones_parts]; decide⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [countMexOdd_def, count_filter_subsingleton ho1]; decide
  · rw [countMexOdd_def, count_filter_subsingleton ho1]; decide
  · rw [countMexOdd_def]; exact card_partition_filter_two hoi hoo (by decide) (Or.inl rfl)
  · rw [countMexOdd_def]; exact card_partition_filter_two hoi hoo (by decide) (Or.inr rfl)
  · rw [countMexEven_def, count_filter_subsingleton he1]; decide
  · rw [countMexEven_def, count_filter_subsingleton he1]; decide
  · rw [countMexEven_def]; exact card_partition_filter_two hei heo (by decide) (Or.inr rfl)
  · rw [countMexEven_def]; exact card_partition_filter_two hei heo (by decide) (Or.inl rfl)

/-- Concrete non-vacuity witnesses: `countMexOdd` and `countMexEven` at `n = 0, 1, 2`,
`countMexEvenModFour` at `n = 0, 1, 2`, `bosonicZ` and `andrewsNewmanB` at `q = 1, n = 2`,
and nonvanishing of the complex `q = 1 / 2` evaluation. -/
theorem mex_qseries_witnesses :
    (countMexOdd 0 0 = 1 ∧ countMexOdd 1 0 = 0 ∧
      countMexOdd 0 1 = 0 ∧ countMexOdd 1 1 = 1 ∧
      countMexOdd 0 2 = 1 ∧ countMexOdd 1 2 = 1) ∧
    (countMexEven 0 0 = 1 ∧ countMexEven 1 0 = 0 ∧
      countMexEven 0 1 = 1 ∧ countMexEven 1 1 = 0 ∧
      countMexEven 0 2 = 1 ∧ countMexEven 1 2 = 1) ∧
    (countMexEvenModFour 0 = 1 ∧ countMexEvenModFour 1 = 1 ∧
      countMexEvenModFour 2 = 1) ∧
    (andrewsNewmanB (1 : ℤ) 2 = 6 ∧ bosonicZ (1 : ℤ) 2 1 0 + bosonicZ (1 : ℤ) 2 1 2 = 6) ∧
    (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) * bosonicZ (1 / 2 : ℂ) n 0 0 /
      TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) (2 * n)) ≠ 0 := by
  have hc0 : countMexOdd 0 0 = 1 ∧ countMexOdd 1 0 = 0 := by simp
  have he0 : countMexEven 0 0 = 1 ∧ countMexEven 1 0 = 0 := by simp
  have hf0 : countMexEvenModFour 0 = 1 := by
    rw [countMexEvenModFour_eq_sum_range, Finset.sum_range_one, countMexEven_zero]; simp
  have hf1 : countMexEvenModFour 1 = 1 := by
    rw [countMexEvenModFour_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_one, mul_zero, mul_one, countMexOdd_and_Even_one_two.2.1,
      countMexEven_eq_zero_of_lt (by decide)]
  have hf2 : countMexEvenModFour 2 = 1 := by
    rw [countMexEvenModFour_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, mul_zero, mul_one, mul_two,
      countMexOdd_and_Even_one_two.2.2.2.1, countMexEven_eq_zero_of_lt (by decide),
      countMexEven_eq_zero_of_lt (by decide)]
  have hB2 : andrewsNewmanB (1 : ℤ) 2 = 6 := by
    rw [andrewsNewmanB_def]; simp_rw [intQBinom_def]; decide
  have hZ2 : bosonicZ (1 : ℤ) 2 1 0 + bosonicZ (1 : ℤ) 2 1 2 = 6 := by
    simp_rw [bosonicZ_def, intQBinom_def]; decide
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hne : (∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) * bosonicZ (1 / 2 : ℂ) n 0 0 /
      TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) (2 * n)) ≠ 0 := by
    rw [tsum_bosonicZ_zero_complex hq 0]
    refine div_ne_zero ?_ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq); norm_num
  exact ⟨⟨hc0.1, hc0.2, countMexOdd_and_Even_one_two.1.1, countMexOdd_and_Even_one_two.1.2.1,
      countMexOdd_and_Even_one_two.1.2.2.1, countMexOdd_and_Even_one_two.1.2.2.2⟩,
    ⟨he0.1, he0.2, countMexOdd_and_Even_one_two.2.1, countMexOdd_and_Even_one_two.2.2.1,
      countMexOdd_and_Even_one_two.2.2.2.1, countMexOdd_and_Even_one_two.2.2.2.2⟩,
    ⟨hf0, hf1, hf2⟩, ⟨hB2, hZ2⟩, hne⟩

end AnalyticAndWitnesses

end Papers.arxiv_2412_19503
