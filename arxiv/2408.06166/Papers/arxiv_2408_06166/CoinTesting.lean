module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Probability.HasLaw

import Mathlib.Probability.Moments.SubGaussian

/-!
# Adversarial Sign-Flip Testing on Biased {-1, 1} Trials

This module formalizes biased `{-1, 1}` sign distributions, empirical sample means, Hoeffding's
one-sided tail inequality for independent biased sign trials, and consistent Borel hypothesis tests
detecting adversarial sign-flip perturbations.

In the partial sign-flip regime with fixed bias `p ∈ (1 / 2, 1]`, an adversary observes `n`
independent `{-1, 1}`-valued trials of mean `2 * p - 1` and flips the signs of all coordinates
except a subset of fraction strictly below `(2 * p - 1) - ε`. Thresholding the centered rescaled
sample mean `√n * (sampleMean z - (2 * p - 1))` at `-lam` controls both false alarm and false
negative probabilities below any prescribed `α > 0` for all sufficiently large `n`. In the full
sign-flip regime (`z' = -z`) with vanishing bias satisfying `√n * (2 * p n - 1) → ∞`, the
positivity region `{z | 0 < sampleMean z}` similarly achieves asymptotic error at most `α`.

## Main declarations

- `Papers.«arxiv-2408.06166».biasedSignMeasure`,
  `Papers.«arxiv-2408.06166».isProbabilityMeasure_biasedSignMeasure`,
  `Papers.«arxiv-2408.06166».biasedSignMeasure_apply_pair`,
  `Papers.«arxiv-2408.06166».integral_id_biasedSignMeasure`,
  `Papers.«arxiv-2408.06166».ae_mem_Icc_biasedSignMeasure`,
  `Papers.«arxiv-2408.06166».hasLaw_biasedSignMeasure_of_ae_mem_pair`,
  `Papers.«arxiv-2408.06166».hasLaw_biasedSignMeasure_of_measureReal_sub`:
  biased `{-1, 1}` sign law.
- `Papers.«arxiv-2408.06166».sampleMean`, `Papers.«arxiv-2408.06166».sampleMean_neg`,
  `Papers.«arxiv-2408.06166».measurable_sampleMean`,
  `Papers.«arxiv-2408.06166».measureReal_sampleMean_sub_le_exp_of_iIndepFun`,
  `Papers.«arxiv-2408.06166».measureReal_sampleMean_sub_le_exp_pi`: empirical sample mean and
  Hoeffding lower-tail exponential inequality.
- `Papers.«arxiv-2408.06166».IsPartialCoinFlip`,
  `Papers.«arxiv-2408.06166».sampleMean_lt_neg_add_two_mul_of_isPartialCoinFlip`,
  `Papers.«arxiv-2408.06166».coinThresholdTest`, `Papers.«arxiv-2408.06166».coinPositivityTest`:
  adversarial partial sign-flip relation and Borel acceptance regions.
- `Papers.«arxiv-2408.06166».exists_coin_test_of_partial_flip`,
  `Papers.«arxiv-2408.06166».exists_coin_test_rv_of_partial_flip`,
  `Papers.«arxiv-2408.06166».exists_coin_test_of_full_flip`,
  `Papers.«arxiv-2408.06166».exists_coin_test_rv_of_full_flip`: consistent Borel tests against
  partial and full sign-flip attacks on product space and across arbitrary probability spaces.

## Source correspondence

Corresponds to Section 3 (`\label{coin_testing}`, lines 371–440) of `arXiv:2408.06166v1`:

- Section 3 setup and `\label{noga}` (lines 372–384):
  `Papers.«arxiv-2408.06166».biasedSignMeasure`,
  `Papers.«arxiv-2408.06166».integral_id_biasedSignMeasure`,
  `Papers.«arxiv-2408.06166».sampleMean`,
  `Papers.«arxiv-2408.06166».measureReal_sampleMean_sub_le_exp_of_iIndepFun`,
  `Papers.«arxiv-2408.06166».measureReal_sampleMean_sub_le_exp_pi`.
- `\label{coin_lemma}` and proof (lines 374–412):
  `Papers.«arxiv-2408.06166».IsPartialCoinFlip`,
  `Papers.«arxiv-2408.06166».sampleMean_lt_neg_add_two_mul_of_isPartialCoinFlip`,
  `Papers.«arxiv-2408.06166».coinThresholdTest`,
  `Papers.«arxiv-2408.06166».notMem_coinThresholdTest_of_isPartialCoinFlip`,
  `Papers.«arxiv-2408.06166».exists_coin_test_of_partial_flip`,
  `Papers.«arxiv-2408.06166».exists_coin_test_rv_of_partial_flip`.
- `\label{coin_lemma_n}` and proof (lines 414–440):
  `Papers.«arxiv-2408.06166».coinPositivityTest`,
  `Papers.«arxiv-2408.06166».exists_coin_test_of_full_flip`,
  `Papers.«arxiv-2408.06166».exists_coin_test_rv_of_full_flip`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06166

open ProbabilityTheory
open scoped ProbabilityTheory

section BiasedSignMeasure

/-- Biased sign distribution on `ℝ` assigning weight `ENNReal.ofReal p` to `1` and weight
`ENNReal.ofReal (1 - p)` to `-1`. -/
noncomputable def biasedSignMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ)

/-- Unfolding lemma for `Papers.«arxiv-2408.06166».biasedSignMeasure`. -/
lemma biasedSignMeasure_def (p : ℝ) :
    biasedSignMeasure p =
      ENNReal.ofReal p • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ) := rfl

@[simp, grind =]
lemma biasedSignMeasure_singleton_one (p : ℝ) :
    biasedSignMeasure p ({1} : Set ℝ) = ENNReal.ofReal p := by
  simp [biasedSignMeasure_def, (by norm_num : (1 : ℝ) ≠ -1)]

@[simp, grind =]
lemma biasedSignMeasure_singleton_neg_one (p : ℝ) :
    biasedSignMeasure p ({-1} : Set ℝ) = ENNReal.ofReal (1 - p) := by
  simp [biasedSignMeasure_def, (by norm_num : (-1 : ℝ) ≠ 1)]

/-- For `p ∈ [0, 1]`, `biasedSignMeasure p` assigns total mass `1` to `{-1, 1}`. -/
lemma biasedSignMeasure_apply_pair {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    biasedSignMeasure p ({-1, 1} : Set ℝ) = 1 := by
  rw [biasedSignMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (by simp), Measure.dirac_apply_of_mem (by simp)]
  simp only [smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
    add_sub_cancel, ENNReal.ofReal_one]

/-- For `p ∈ [0, 1]`, `biasedSignMeasure p` is a probability measure on `ℝ`. -/
lemma isProbabilityMeasure_biasedSignMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (biasedSignMeasure p) := by
  refine ⟨?_⟩
  rw [biasedSignMeasure_def, add_apply, smul_apply, smul_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Almost every point under `biasedSignMeasure p` lies in `{-1, 1}`. -/
lemma ae_mem_pair_biasedSignMeasure (p : ℝ) :
    ∀ᵐ z ∂biasedSignMeasure p, z ∈ ({-1, 1} : Set ℝ) := by
  rw [ae_iff]; simp [biasedSignMeasure_def]

/-- Almost every point under `biasedSignMeasure p` lies in `Set.Icc (-1 : ℝ) 1`. -/
lemma ae_mem_Icc_biasedSignMeasure (p : ℝ) :
    ∀ᵐ z ∂biasedSignMeasure p, z ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [ae_mem_pair_biasedSignMeasure p] with z hz
  rcases hz with rfl | rfl <;> norm_num

/-- For `p ∈ [0, 1]`, the expectation of the identity under `biasedSignMeasure p` is `2 * p - 1`. -/
lemma integral_id_biasedSignMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ z, z ∂biasedSignMeasure p = 2 * p - 1 := by
  have hint1 : Integrable (id : ℝ → ℝ) (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (id : ℝ → ℝ) (ENNReal.ofReal (1 - p) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change ∫ z, id z ∂biasedSignMeasure p = 2 * p - 1
  rw [biasedSignMeasure_def, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  ring

private lemma measureReal_one_add_neg_one_of_ae_mem_pair
    {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : AEMeasurable Z P) (hpair : ∀ᵐ ω ∂P, Z ω ∈ ({-1, 1} : Set ℝ)) :
    P.map Z = P (Z ⁻¹' {1}) • Measure.dirac 1 + P (Z ⁻¹' {-1}) • Measure.dirac (-1) ∧
      P.real {ω | Z ω = 1} + P.real {ω | Z ω = -1} = 1 := by
  have hor : ∀ᵐ ω ∂P, Z ω = 1 ∨ Z ω = -1 := by
    filter_upwards [hpair] with ω hω using by simpa [or_comm] using hω
  have hmap :=
    (Measure.ae_eq_or_eq_iff_map_eq_dirac_add_dirac hZ (by norm_num : (1 : ℝ) ≠ -1)).mp hor
  have huniv : (P.map Z) Set.univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [hmap] at huniv
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one] at huniv
  have hto := congrArg ENNReal.toReal huniv
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at hto
  exact ⟨hmap, hto⟩

/-- A real random variable supported almost surely on `{-1, 1}` with `P.real {ω | Z ω = 1} = p`
has law `biasedSignMeasure p`. -/
lemma hasLaw_biasedSignMeasure_of_ae_mem_pair
    {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : AEMeasurable Z P) (hpair : ∀ᵐ ω ∂P, Z ω ∈ ({-1, 1} : Set ℝ))
    {p : ℝ} (hone : P.real {ω | Z ω = 1} = p) :
    HasLaw Z (biasedSignMeasure p) P := by
  obtain ⟨hmap, hsum⟩ := measureReal_one_add_neg_one_of_ae_mem_pair hZ hpair
  have hsub : 1 - p = P.real {ω | Z ω = -1} := by linarith
  have h1_pre : Z ⁻¹' ({1} : Set ℝ) = {ω | Z ω = 1} := rfl
  have hm1_pre : Z ⁻¹' ({-1} : Set ℝ) = {ω | Z ω = -1} := rfl
  refine ⟨hZ, ?_⟩
  rw [hmap, biasedSignMeasure_def, hsub, ← hone, h1_pre, hm1_pre]
  simp only [measureReal_def]
  rw [ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- A real random variable supported almost surely on `{-1, 1}` satisfying
`P.real {ω | Z ω = 1} - P.real {ω | Z ω = -1} = 2 * p - 1` has law `biasedSignMeasure p`. -/
lemma hasLaw_biasedSignMeasure_of_measureReal_sub
    {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : AEMeasurable Z P) (hpair : ∀ᵐ ω ∂P, Z ω ∈ ({-1, 1} : Set ℝ))
    {p : ℝ} (hdiff : P.real {ω | Z ω = 1} - P.real {ω | Z ω = -1} = 2 * p - 1) :
    HasLaw Z (biasedSignMeasure p) P := by
  obtain ⟨_, hsum⟩ := measureReal_one_add_neg_one_of_ae_mem_pair hZ hpair
  exact hasLaw_biasedSignMeasure_of_ae_mem_pair hZ hpair (by linarith)

end BiasedSignMeasure

section SampleMean

/-- Empirical sample mean `(n : ℝ)⁻¹ * ∑ i : Fin n, z i` of `z : Fin n → ℝ` (`0` at `n = 0`). -/
noncomputable def sampleMean {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, z i

/-- Unfolding lemma for `Papers.«arxiv-2408.06166».sampleMean`. -/
lemma sampleMean_def {n : ℕ} (z : Fin n → ℝ) : sampleMean z = (n : ℝ)⁻¹ * ∑ i : Fin n, z i := rfl

@[simp, grind =]
lemma sampleMean_neg {n : ℕ} (z : Fin n → ℝ) : sampleMean (-z) = -sampleMean z := by
  simp [sampleMean_def, Finset.sum_neg_distrib]

/-- Measurability of `Papers.«arxiv-2408.06166».sampleMean` on `Fin n → ℝ`. -/
@[fun_prop]
lemma measurable_sampleMean {n : ℕ} : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
  unfold sampleMean; fun_prop

/-- **Hoeffding's lower-tail inequality for biased `{-1, 1}` trials**: for `n > 0` independent
random variables `Z i` of law `biasedSignMeasure p` (`p ∈ [0, 1]`) and `lam > 0`,
`P.real {ω | sampleMean (Z · ω) - (2 * p - 1) ≤ -lam / √n} ≤ Real.exp (-lam ^ 2 / 2)`. -/
theorem measureReal_sampleMean_sub_le_exp_of_iIndepFun
    {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Z : Fin n → W → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) (biasedSignMeasure p) P) {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | sampleMean (fun i ↦ Z i ω) - (2 * p - 1) ≤ -lam / Real.sqrt n} ≤
      Real.exp (-lam ^ 2 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hn_pos
  let Y : Fin n → W → ℝ := fun i ω ↦ (2 * p - 1) - Z i ω
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ x ↦ (2 * p - 1) - x) (fun _ ↦ by fun_prop)
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) 1 P := by
    intro i _
    have hIcc : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (-1 : ℝ) 1 :=
      ((hlaw i).ae_iff (measurableSet_setOfPred.mp measurableSet_Icc)).mpr
        (ae_mem_Icc_biasedSignMeasure p)
    have hmean : P[Z i] = 2 * p - 1 := by
      rw [(hlaw i).integral_eq, integral_id_biasedSignMeasure hp0 hp1]
    have hsub := hasSubgaussianMGF_of_mem_Icc (hlaw i).aemeasurable hIcc
    have hnorm : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by ext; norm_num
    rw [hmean, hnorm] at hsub
    simpa [Y, Pi.neg_def, sub_eq_add_neg, add_comm] using hsub.neg
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
    (ε := lam * Real.sqrt n) (mul_nonneg hlam.le hsqrt_pos.le)
  have hset :
      {ω | sampleMean (fun i ↦ Z i ω) - (2 * p - 1) ≤ -lam / Real.sqrt n} =
        {ω | lam * Real.sqrt n ≤ ∑ i : Fin n, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleMean_def, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_le_mul_iff_right₀ hn_pos]
    have h1 : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω - (2 * p - 1)) =
        (∑ i : Fin n, Z i ω) - (n : ℝ) * (2 * p - 1) := by field_simp [hn_pos.ne']
    have h2 : (n : ℝ) * (-lam / Real.sqrt n) = -(lam * Real.sqrt n) := by
      nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]; field_simp [hsqrt_pos.ne']
    rw [h1, h2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hrhs :
      Real.exp (-(lam * Real.sqrt n) ^ 2 / (2 * ↑(∑ _i : Fin n, (1 : ℝ≥0)))) =
        Real.exp (-lam ^ 2 / 2) := by
    congr 1
    have hsum : (↑(∑ _i : Fin n, (1 : ℝ≥0)) : ℝ) = (n : ℝ) := by simp
    rw [hsum, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  rw [hset]
  exact htail.trans_eq hrhs

/-- Product-measure specialization of Hoeffding's lower-tail inequality for `biasedSignMeasure p`
over `Fin n`. -/
theorem measureReal_sampleMean_sub_le_exp_pi
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    (Measure.pi fun _ ↦ biasedSignMeasure p).real
        {z : Fin n → ℝ | sampleMean z - (2 * p - 1) ≤ -lam / Real.sqrt n} ≤
      Real.exp (-lam ^ 2 / 2) := by
  have : IsProbabilityMeasure (biasedSignMeasure p) :=
    isProbabilityMeasure_biasedSignMeasure hp0 hp1
  have hlaw : ∀ i : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z i) (biasedSignMeasure p)
      (Measure.pi fun _ : Fin n ↦ biasedSignMeasure p) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ biasedSignMeasure p) i).hasLaw
  exact measureReal_sampleMean_sub_le_exp_of_iIndepFun hn hp0 hp1
    ((iIndepFun_iff_hasLaw_pi_pi hlaw).mpr HasLaw.id) hlaw hlam

end SampleMean

section FlipAndTests

/-- Adversarial partial sign-flip relation on `Fin n → ℝ`: every coordinate of `z'` is `z i` or
`-z i`, and strictly fewer than `s * n` coordinates satisfy `z' i = z i`. -/
def IsPartialCoinFlip {n : ℕ} (s : ℝ) (z z' : Fin n → ℝ) : Prop :=
  (∀ i, z' i = z i ∨ z' i = -z i) ∧
    ((Finset.univ.filter fun i : Fin n ↦ z' i = z i).card : ℝ) < s * (n : ℝ)

/-- Unfolding lemma for `Papers.«arxiv-2408.06166».IsPartialCoinFlip`. -/
lemma isPartialCoinFlip_def {n : ℕ} (s : ℝ) (z z' : Fin n → ℝ) :
    IsPartialCoinFlip s z z' =
      ((∀ i, z' i = z i ∨ z' i = -z i) ∧
        ((Finset.univ.filter fun i : Fin n ↦ z' i = z i).card : ℝ) < s * (n : ℝ)) := rfl

@[simp, grind =]
lemma isPartialCoinFlip_iff {n : ℕ} {s : ℝ} {z z' : Fin n → ℝ} :
    IsPartialCoinFlip s z z' ↔
      (∀ i, z' i = z i ∨ z' i = -z i) ∧
        ((Finset.univ.filter fun i : Fin n ↦ z' i = z i).card : ℝ) < s * (n : ℝ) := Iff.rfl

/-- Full negation `-z` satisfies `IsPartialCoinFlip s z (-z)` whenever `n > 0`, `s > 0`, and every
coordinate of `z` is nonzero. -/
lemma isPartialCoinFlip_neg_of_ne_zero
    {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) {z : Fin n → ℝ} (hz : ∀ i, z i ≠ 0) :
    IsPartialCoinFlip s z (-z) := by
  refine ⟨fun i ↦ Or.inr rfl, ?_⟩
  have hempty : (Finset.univ.filter fun i : Fin n ↦ (-z) i = z i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun i _ h ↦ hz i (by simp only [Pi.neg_apply] at h; linarith)
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  exact mul_pos hs (Nat.cast_pos.mpr hn)

/-- Deterministic upper bound on the sample mean after a partial sign flip: if `n > 0`,
`∀ i, z i ≤ 1`, and `IsPartialCoinFlip s z z'`, then `sampleMean z' < -sampleMean z + 2 * s`. -/
lemma sampleMean_lt_neg_add_two_mul_of_isPartialCoinFlip
    {n : ℕ} (hn : 0 < n) {s : ℝ} {z z' : Fin n → ℝ}
    (hz : ∀ i, z i ≤ 1) (hflip : IsPartialCoinFlip s z z') :
    sampleMean z' < -sampleMean z + 2 * s := by
  rcases hflip with ⟨hor, hcard⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ z' i = z i
  have hpt : ∀ i : Fin n, z' i + z i = if i ∈ S then 2 * z i else 0 := by
    intro i
    by_cases hi : z' i = z i
    · simp only [S, Finset.mem_filter, Finset.mem_univ, hi, and_self, ↓reduceIte]; ring
    · have hm : i ∉ S := fun hm ↦ hi (Finset.mem_filter.mp hm).2
      rcases hor i with h | h
      · exact False.elim (hi h)
      · simp [hm, h]
  have hsum_eq : ∑ i : Fin n, (z' i + z i) = 2 * ∑ i ∈ S, z i := by
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]; simp [S, Finset.sum_filter, Finset.mul_sum]
  have hsum_le : ∑ i ∈ S, z i ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hz i).trans_eq (by simp)
  have hsum_lt : (∑ i : Fin n, z' i) + ∑ i : Fin n, z i < 2 * (s * (n : ℝ)) := by
    rw [← Finset.sum_add_distrib, hsum_eq]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
  have hrhs : (n : ℝ)⁻¹ * (2 * (s * (n : ℝ))) = 2 * s := by field_simp [hn_pos.ne']
  rw [mul_add, ← sampleMean_def, ← sampleMean_def, hrhs] at hdiv
  linarith

/-- Threshold acceptance region `{z | -lam < √n * (sampleMean z - (2 * p - 1))}` for testing a
biased coin against partial sign-flip attacks. -/
def coinThresholdTest (n : ℕ) (p lam : ℝ) : Set (Fin n → ℝ) :=
  {z | -lam < Real.sqrt n * (sampleMean z - (2 * p - 1))}

/-- Unfolding lemma for `Papers.«arxiv-2408.06166».coinThresholdTest`. -/
lemma coinThresholdTest_def (n : ℕ) (p lam : ℝ) :
    coinThresholdTest n p lam = {z | -lam < Real.sqrt n * (sampleMean z - (2 * p - 1))} := rfl

@[simp, grind =]
lemma mem_coinThresholdTest_iff {n : ℕ} {p lam : ℝ} {z : Fin n → ℝ} :
    z ∈ coinThresholdTest n p lam ↔ -lam < Real.sqrt n * (sampleMean z - (2 * p - 1)) := Iff.rfl

/-- Borel measurability of `Papers.«arxiv-2408.06166».coinThresholdTest`. -/
lemma measurableSet_coinThresholdTest (n : ℕ) (p lam : ℝ) :
    MeasurableSet (coinThresholdTest n p lam) :=
  measurableSet_lt measurable_const
    (measurable_const.mul (measurable_sampleMean.sub measurable_const))

/-- Mutual exclusivity of `coinThresholdTest n p lam` before and after a partial sign flip when
`lam ≤ ε * √n`: if `z' ∈ coinThresholdTest n p lam`, then `z ∉ coinThresholdTest n p lam`. -/
lemma notMem_coinThresholdTest_of_isPartialCoinFlip
    {n : ℕ} (hn : 0 < n) {p ε lam : ℝ} (hlam_le : lam ≤ ε * Real.sqrt n)
    {z z' : Fin n → ℝ} (hz : ∀ i, z i ≤ 1)
    (hflip : IsPartialCoinFlip ((2 * p - 1) - ε) z z')
    (hz' : z' ∈ coinThresholdTest n p lam) :
    z ∉ coinThresholdTest n p lam := by
  intro hz_mem
  rw [mem_coinThresholdTest_iff] at hz_mem hz'
  have hmean := sampleMean_lt_neg_add_two_mul_of_isPartialCoinFlip hn hz hflip
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hmul :
      Real.sqrt n * ((sampleMean z' - (2 * p - 1)) + (sampleMean z - (2 * p - 1)) + 2 * ε) < 0 :=
    mul_neg_of_pos_of_neg hsqrt_pos (by linarith)
  have hexpand :
      Real.sqrt n * ((sampleMean z' - (2 * p - 1)) + (sampleMean z - (2 * p - 1)) + 2 * ε) =
        Real.sqrt n * (sampleMean z' - (2 * p - 1)) +
          Real.sqrt n * (sampleMean z - (2 * p - 1)) + 2 * (ε * Real.sqrt n) := by ring
  linarith

/-- Positivity acceptance region `{z | 0 < sampleMean z}` for testing against full sign flips. -/
def coinPositivityTest (n : ℕ) : Set (Fin n → ℝ) := {z | 0 < sampleMean z}

/-- Unfolding lemma for `Papers.«arxiv-2408.06166».coinPositivityTest`. -/
lemma coinPositivityTest_def (n : ℕ) : coinPositivityTest n = {z | 0 < sampleMean z} := rfl

@[simp, grind =]
lemma mem_coinPositivityTest_iff {n : ℕ} {z : Fin n → ℝ} :
    z ∈ coinPositivityTest n ↔ 0 < sampleMean z := Iff.rfl

/-- Borel measurability of `Papers.«arxiv-2408.06166».coinPositivityTest`. -/
lemma measurableSet_coinPositivityTest (n : ℕ) : MeasurableSet (coinPositivityTest n) :=
  measurableSet_lt measurable_const measurable_sampleMean

end FlipAndTests

section ConsistentTesting

private lemma exists_pos_exp_neg_sq_div_two_le {α : ℝ} (hα : 0 < α) :
    ∃ lam : ℝ, 0 < lam ∧ Real.exp (-lam ^ 2 / 2) ≤ α := by
  let lam : ℝ := Real.sqrt (2 * α⁻¹) + 1
  refine ⟨lam, by positivity, ?_⟩
  have hsq : 2 * α⁻¹ ≤ lam ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hexp : α⁻¹ ≤ Real.exp (lam ^ 2 / 2) :=
    (by linarith : α⁻¹ ≤ lam ^ 2 / 2).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [neg_div, Real.exp_neg]
  exact (inv_anti₀ (inv_pos.mpr hα) hexp).trans_eq (inv_inv α)

private lemma le_mul_sqrt_of_div_sq_le
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) {n : ℕ} (hsq : (lam / ε) ^ 2 ≤ (n : ℝ)) :
    lam ≤ ε * Real.sqrt n := by
  have hdiv_pos : 0 ≤ lam / ε := by positivity
  have hle : lam / ε ≤ Real.sqrt n :=
    (Real.sqrt_sq hdiv_pos).symm.trans_le (Real.sqrt_le_sqrt hsq)
  rwa [div_le_iff₀ hε, mul_comm] at hle

private lemma measureReal_coinThresholdTest_compl_le
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    (Measure.pi fun _ ↦ biasedSignMeasure p).real (coinThresholdTest n p lam)ᶜ ≤
      Real.exp (-lam ^ 2 / 2) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hset :
      (coinThresholdTest n p lam)ᶜ =
        {z | sampleMean z - (2 * p - 1) ≤ -lam / Real.sqrt n} := by
    ext z
    simp only [Set.mem_compl_iff, mem_coinThresholdTest_iff, not_lt, Set.mem_ofPred_eq,
      le_div_iff₀ hsqrt_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset]
  exact measureReal_sampleMean_sub_le_exp_pi hn hp0 hp1 hlam

/-- Existence of Borel acceptance regions `Ω n ⊆ Fin n → ℝ` consistently detecting adversarial
partial sign-flip attacks whenever `p ≤ 1`, `0 < ε`, and `0 < (2 * p - 1) - ε` (hence `1 / 2 < p`):
for every `α > 0` and all sufficiently large `n`, both false alarm and worst-case false negative
probabilities are at most `α`. -/
theorem exists_coin_test_of_partial_flip
    {p ε α : ℝ} (hp1 : p ≤ 1) (hε : 0 < ε) (hgap : 0 < (2 * p - 1) - ε) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (Fin n → ℝ),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (Measure.pi fun _ ↦ biasedSignMeasure p).real (Ω n)ᶜ ≤ α ∧
        (Measure.pi fun _ ↦ biasedSignMeasure p).real
          {z | (∀ i, z i ∈ ({-1, 1} : Set ℝ)) ∧
            ∃ z', IsPartialCoinFlip ((2 * p - 1) - ε) z z' ∧ z' ∈ Ω n} ≤ α := by
  have hp0 : 0 ≤ p := by linarith
  have : IsProbabilityMeasure (biasedSignMeasure p) :=
    isProbabilityMeasure_biasedSignMeasure hp0 hp1
  obtain ⟨lam, hlam, hexp⟩ := exists_pos_exp_neg_sq_div_two_le hα
  refine ⟨fun n ↦ coinThresholdTest n p lam, fun n ↦ measurableSet_coinThresholdTest n p lam, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam / ε) ^ 2)] with n hn hsq
  have hlam_le := le_mul_sqrt_of_div_sq_le hlam hε hsq
  have hfalse_alarm :
      (Measure.pi fun _ : Fin n ↦ biasedSignMeasure p).real (coinThresholdTest n p lam)ᶜ ≤ α :=
    (measureReal_coinThresholdTest_compl_le hn hp0 hp1 hlam).trans hexp
  refine ⟨hfalse_alarm, (measureReal_mono ?_).trans hfalse_alarm⟩
  rintro z ⟨hz_pair, z', hflip, hz'⟩
  have hz_le : ∀ i, z i ≤ 1 := fun i ↦ by
    have hi := hz_pair i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h <;> linarith
  exact notMem_coinThresholdTest_of_isPartialCoinFlip hn hlam_le hz_le hflip hz'

/-- Random-variable formulation of consistent partial-flip coin testing: for `p ≤ 1`, `0 < ε`,
`0 < (2 * p - 1) - ε`, and `0 < α`, there exist Borel sets `Ω n ⊆ Fin n → ℝ` (uniform in the
probability space and adversary) such that eventually in `n`, for any independent coordinates
`Z · i` of law `biasedSignMeasure p` and almost-sure partial sign flip `Z'`, both error
probabilities `P.real {ω | Z ω ∉ Ω n}` and `P.real {ω | Z' ω ∈ Ω n}` are at most `α`. -/
theorem exists_coin_test_rv_of_partial_flip.{u}
    {p ε α : ℝ} (hp1 : p ≤ 1) (hε : 0 < ε) (hgap : 0 < (2 * p - 1) - ε) (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (Fin n → ℝ),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ {W : Type u} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
          {Z Z' : W → Fin n → ℝ},
          iIndepFun (fun i ω ↦ Z ω i) P →
          (∀ i, HasLaw (fun ω ↦ Z ω i) (biasedSignMeasure p) P) →
          (∀ᵐ ω ∂P, IsPartialCoinFlip ((2 * p - 1) - ε) (Z ω) (Z' ω)) →
          P.real {ω | Z ω ∉ Ω n} ≤ α ∧ P.real {ω | Z' ω ∈ Ω n} ≤ α := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨lam, hlam, hexp⟩ := exists_pos_exp_neg_sq_div_two_le hα
  refine ⟨fun n ↦ coinThresholdTest n p lam, fun n ↦ measurableSet_coinThresholdTest n p lam, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam / ε) ^ 2)] with
    n hn hsq W _ P _ Z Z' hindep hlaw hflip
  have hlam_le := le_mul_sqrt_of_div_sq_le hlam hε hsq
  have hfalse_alarm : P.real {ω | Z ω ∉ coinThresholdTest n p lam} ≤ α := by
    rw [(hindep.hasLaw_pi hlaw).measureReal_eq (p := fun z ↦ z ∉ coinThresholdTest n p lam)
      (measurableSet_coinThresholdTest n p lam).compl]
    exact (measureReal_coinThresholdTest_compl_le hn hp0 hp1 hlam).trans hexp
  refine ⟨hfalse_alarm, ?_⟩
  have hae_le : ∀ᵐ ω ∂P, ∀ i : Fin n, Z ω i ≤ 1 := by
    rw [ae_all_iff]; intro i
    filter_upwards [((hlaw i).ae_iff (measurableSet_setOfPred.mp measurableSet_Icc)).mpr
      (ae_mem_Icc_biasedSignMeasure p)] with ω hω using hω.2
  have hae_sub :
      {ω | Z' ω ∈ coinThresholdTest n p lam} ≤ᵐ[P] {ω | Z ω ∉ coinThresholdTest n p lam} := by
    filter_upwards [hae_le, hflip] with ω hle hfl hz'
    exact notMem_coinThresholdTest_of_isPartialCoinFlip hn hlam_le hle hfl hz'
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)).trans hfalse_alarm

private lemma measureReal_coinPositivityTest_compl_le
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hsqrt : lam < Real.sqrt n * (2 * p - 1)) :
    (Measure.pi fun _ ↦ biasedSignMeasure p).real (coinPositivityTest n)ᶜ ≤
      Real.exp (-lam ^ 2 / 2) := by
  have : IsProbabilityMeasure (biasedSignMeasure p) :=
    isProbabilityMeasure_biasedSignMeasure hp0 hp1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hdiv : lam / Real.sqrt n < 2 * p - 1 := (div_lt_iff₀ hsqrt_pos).mpr (by linarith)
  have hsub :
      (coinPositivityTest n)ᶜ ⊆ {z | sampleMean z - (2 * p - 1) ≤ -lam / Real.sqrt n} := by
    intro z hz
    simp only [Set.mem_compl_iff, mem_coinPositivityTest_iff, not_lt] at hz
    simp only [Set.mem_ofPred_eq, neg_div]
    linarith
  exact (measureReal_mono hsub).trans (measureReal_sampleMean_sub_le_exp_pi hn hp0 hp1 hlam)

/-- Existence of Borel acceptance regions `Ω n ⊆ Fin n → ℝ` consistently detecting full sign-flip
attacks (`z' = -z`) on `Fin n` biased sign trials with bias `p n ∈ [0, 1]` whenever
`√n * (2 * p n - 1) → ∞` as `n → ∞`. -/
theorem exists_coin_test_of_full_flip
    {p : ℕ → ℝ} (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (htend : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * p n - 1)) Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (Fin n → ℝ),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (Measure.pi fun _ ↦ biasedSignMeasure (p n)).real (Ω n)ᶜ ≤ α ∧
        (Measure.pi fun _ ↦ biasedSignMeasure (p n)).real {z | -z ∈ Ω n} ≤ α := by
  obtain ⟨lam, hlam, hexp⟩ := exists_pos_exp_neg_sq_div_two_le hα
  refine ⟨coinPositivityTest, measurableSet_coinPositivityTest, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0, htend.eventually_gt_atTop lam] with n hn hsqrt
  have : IsProbabilityMeasure (biasedSignMeasure (p n)) :=
    isProbabilityMeasure_biasedSignMeasure (hp0 n) (hp1 n)
  have hfalse_alarm :
      (Measure.pi fun _ : Fin n ↦ biasedSignMeasure (p n)).real (coinPositivityTest n)ᶜ ≤ α :=
    (measureReal_coinPositivityTest_compl_le hn (hp0 n) (hp1 n) hlam hsqrt).trans hexp
  refine ⟨hfalse_alarm, (measureReal_mono fun z hz ↦ ?_).trans hfalse_alarm⟩
  simp only [Set.mem_ofPred_eq, mem_coinPositivityTest_iff, sampleMean_neg] at hz
  simp only [Set.mem_compl_iff, mem_coinPositivityTest_iff, not_lt]
  linarith

/-- Random-variable formulation of consistent full-flip coin testing: when `p n ∈ [0, 1]` and
`√n * (2 * p n - 1) → ∞`, for every `α > 0` there exist Borel acceptance regions
`Ω n ⊆ Fin n → ℝ` (uniform in the probability space) such that eventually in `n`, for any
independent coordinates `Z · i` of law `biasedSignMeasure (p n)` and `Z' =ᵐ[P] -Z`, both
`P.real {ω | Z ω ∉ Ω n} ≤ α` and `P.real {ω | Z' ω ∈ Ω n} ≤ α`. -/
theorem exists_coin_test_rv_of_full_flip.{u}
    {p : ℕ → ℝ} (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (htend : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * p n - 1)) Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (Fin n → ℝ),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ {W : Type u} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
          {Z Z' : W → Fin n → ℝ},
          iIndepFun (fun i ω ↦ Z ω i) P →
          (∀ i, HasLaw (fun ω ↦ Z ω i) (biasedSignMeasure (p n)) P) →
          (∀ᵐ ω ∂P, Z' ω = -Z ω) →
          P.real {ω | Z ω ∉ Ω n} ≤ α ∧ P.real {ω | Z' ω ∈ Ω n} ≤ α := by
  obtain ⟨lam, hlam, hexp⟩ := exists_pos_exp_neg_sq_div_two_le hα
  refine ⟨coinPositivityTest, measurableSet_coinPositivityTest, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0, htend.eventually_gt_atTop lam] with
    n hn hsqrt W _ P _ Z Z' hindep hlaw hneg
  have hfalse_alarm : P.real {ω | Z ω ∉ coinPositivityTest n} ≤ α := by
    rw [(hindep.hasLaw_pi hlaw).measureReal_eq (p := fun z ↦ z ∉ coinPositivityTest n)
      (measurableSet_coinPositivityTest n).compl]
    exact (measureReal_coinPositivityTest_compl_le hn (hp0 n) (hp1 n) hlam hsqrt).trans hexp
  refine ⟨hfalse_alarm, ?_⟩
  have hae_sub :
      {ω | Z' ω ∈ coinPositivityTest n} ≤ᵐ[P] {ω | Z ω ∉ coinPositivityTest n} := by
    filter_upwards [hneg] with ω hω hz'
    rw [hω, mem_coinPositivityTest_iff, sampleMean_neg] at hz'
    simp only [mem_coinPositivityTest_iff, not_lt]
    linarith
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)).trans hfalse_alarm

end ConsistentTesting

end Papers.arxiv_2408_06166
