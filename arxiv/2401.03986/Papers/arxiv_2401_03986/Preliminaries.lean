module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   derangement numbers and polynomials", arXiv:2401.03986, https://arxiv.org/abs/2401.03986v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Preliminaries and Probabilistic Derangement Polynomials

This module formalizes Section 1 and Theorems 2.1--2.2 of Taekyun Kim and Dae San Kim,
*Probabilistic derangement numbers and polynomials* (`arXiv:2401.03986v1`), in Lean with standard
axioms:

1. **Classical combinatorial sequences and EGFs**: Defining $D_n^{(r)}$ (`rDerangementNum`),
   $D_n(x)$ (`derangementPoly`), and $d_n(x)$ (`derangementPolyType2`) by exact exponential
   generating function Taylor derivatives at $0$, we prove convergent EGFs, closed formulas,
   boundary evaluations, $\lim_{m \to \infty} D_m(x) / m! = e^{x - 1}$, and bridge identities for
   `fubiniPoly`, `Nat.stirlingSecond`, `Nat.signedStirlingFirst`, and `Nat.stirlingFirst`.
2. **MGF analyticity, partial sums, and probabilistic Stirling/Bell theory**: We prove the
   equivalence of `0 ∈ interior (integrableExpSet Y P)` with the convergent moment series of
   `mgf Y P`, construct partial sums $S_k$ (`partialSum`) and canonical i.i.d. copies
   (`iidMeasure`, `iidSeq`), and establish EGF, partial-sum expectation, binomial inversion, and
   constant-specialization identities for ${n \brace k}_Y$ (`probStirlingSecond`) and
   $\phi_n^Y(x)$ (`probBellPoly`).
3. **Gamma laws and $\Gamma(1, 1)$ moments**: We match `gammaPDFReal α β` with the paper's density
   for $\alpha, \beta > 0$, transfer MGF and raw moment formulas along `HasLaw`, and prove
   $E[(X - 1 + p)^n] = D_n(p)$ for $X \sim \Gamma(1, 1)$.
4. **Probabilistic derangement polynomials and numbers**: Defining $D_n^Y(x)$
   (`probDerangementPoly`) and $D_n^Y = D_n^Y(0)$ (`probDerangementNum`) via
   $\frac{e^{xt}}{1 - t} E[e^{-tY}]$, we prove their EGF expansions, explicit sum and binomial
   convolution formulas, and first-order recurrences.

## Main declarations

- `rDerangementNum`, `derangementPoly`, `derangementPolyType2`, `hasSum_numDerangements_egf`,
  `hasSum_rDerangementNum_egf`, `hasSum_derangementPoly_egf`,
  `derangementPoly_eq_factorial_mul_sum`, `derangementPoly_eq_sum_choose_mul`,
  `tendsto_derangementPoly_div_factorial`, `hasSum_derangementPolyType2_egf`,
  `derangementPolyType2_eq_factorial_mul_sum`.
- `mem_interior_integrableExpSet_zero_iff_exists_hasSum`, `partialSum`, `iidMeasure`, `iidSeq`,
  `probStirlingSecond`, `probStirlingSecond_eq_sum_partialSum`,
  `integral_partialSum_pow_eq_sum_probStirlingSecond`, `probBellPoly`, `hasSum_probBellPoly_egf`.
- `gammaPDFReal_eq_paper_density`, `mgf_sub_one_add_of_hasLaw_gammaMeasure_one_one`,
  `hasSum_derangementPoly_of_hasLaw_gammaMeasure_one_one`,
  `expect_sub_one_add_pow_eq_derangementPoly`.
- `probDerangementPoly`, `probDerangementNum`, `hasSum_probDerangementPoly_egf`,
  `probDerangementPoly_eq_factorial_mul_sum`, `probDerangementPoly_eq_sum_choose_mul`,
  `probDerangementNum_eq_factorial_mul_sum`, `probDerangementPoly_sub_mul_pred`,
  `probDerangementNum_sub_mul_pred`.

## Source correspondence

Source file: `main.tex` (`arXiv:2401.03986v1`, lines 61--199):
- Eqs. (1)--(5) (lines 70--91): `numDerangements_eq_factorial_mul_sum`,
  `numDerangements_eq_sum_choose_mul_factorial`, `hasSum_numDerangements_egf`,
  `iteratedDeriv_numDerangements_egf_zero`, `rDerangementNum`, `hasSum_rDerangementNum_egf`,
  `hasSum_rDerangementNum_egf_nat_add`, `rDerangementNum_eq_zero_of_lt`,
  `rDerangementNum_zero_left`, `derangementPoly`, `hasSum_derangementPoly_egf`,
  `derangementPoly_eq_factorial_mul_sum`, `derangementPoly_eq_sum_choose_mul`,
  `derangementPoly_zero_right`, `derangementPoly_one_right`, `derangementPoly_zero_left`,
  `tendsto_derangementPoly_div_factorial`, `derangementPolyType2`,
  `hasSum_derangementPolyType2_egf`, `derangementPolyType2_eq_factorial_mul_sum`,
  `derangementPolyType2_one_right`, `derangementPolyType2_zero_left`.
- Eqs. (6)--(10) (lines 94--111): `fubiniPoly_eq_sum_stirlingSecond`,
  `hasSum_stirlingSecond_egf`, `hasSum_stirlingSecond_egf_nat_add`,
  `iteratedDeriv_exp_sub_one_pow_div_factorial_zero`, `hasSum_fubiniPoly_egf`,
  `iteratedDeriv_fubini_egf_zero`, `hasSum_signedStirlingFirst_egf`,
  `hasSum_signedStirlingFirst_egf_nat_add`, `iteratedDeriv_log_one_add_pow_div_factorial_zero`,
  `stirlingFirst_eq_neg_one_pow_mul_signedStirlingFirst`, `hasSum_stirlingFirst_neg_egf`.
- Eqs. (11)--(14) & lines 112--148: `mem_interior_integrableExpSet_zero_iff_exists_hasSum`,
  `mem_interior_integrableExpSet_neg`, `mem_interior_integrableExpSet_const_sub`,
  `analyticAt_mgf_neg`, `iteratedDeriv_mgf_neg_zero`, `mgf_const_sub_eq`,
  `analyticAt_exp_mul_mgf_neg`, `iteratedDeriv_exp_mul_mgf_neg_zero`, `partialSum`,
  `mgf_partialSum`, `mem_interior_integrableExpSet_partialSum`,
  `integral_partialSum_pow_eq_iteratedDeriv`, `iidMeasure`, `iidSeq`, `iIndepFun_iidSeq`,
  `identDistrib_iidSeq`, `exists_iid_of_mem_interior_integrableExpSet`, `probStirlingSecond`,
  `probStirlingSecond_eq_zero_of_lt`, `hasSum_probStirlingSecond_egf`,
  `hasSum_probStirlingSecond_egf_nat_add`, `probStirlingSecond_eq_sum_partialSum`,
  `integral_partialSum_pow_eq_sum_probStirlingSecond`, `probStirlingSecond_const_one`,
  `probBellPoly`, `iteratedDeriv_exp_mul_mgf_sub_one_zero`, `hasSum_probBellPoly_egf`,
  `gammaPDFReal_eq_paper_density`, `isProbabilityMeasure_of_hasLaw_gammaMeasure`,
  `integrableExpSet_of_hasLaw_gammaMeasure`,
  `mem_interior_integrableExpSet_of_hasLaw_gammaMeasure`, `mgf_of_hasLaw_gammaMeasure`,
  `expect_pow_of_hasLaw_gammaMeasure`, `mgf_sub_one_add_of_hasLaw_gammaMeasure_one_one`,
  `hasSum_derangementPoly_of_hasLaw_gammaMeasure_one_one`,
  `expect_sub_one_add_pow_eq_derangementPoly`.
- Eq. (15) & Theorems 2.1--2.2 (lines 150--199): `probDerangementPoly`, `probDerangementNum`,
  `hasSum_probDerangementPoly_egf`, `hasSum_probDerangementNum_egf`,
  `probDerangementPoly_eq_factorial_mul_sum`, `probDerangementPoly_eq_sum_choose_mul`,
  `probDerangementNum_eq_factorial_mul_sum`, `probDerangementPoly_sub_mul_pred`,
  `probDerangementNum_sub_mul_pred`.

## Formalization Notes

None (in Section 1, eq. (7), line 98, the printed exponent $t$ in $\frac{1}{k!}(e^t - 1)^t$ is a
benign typographical misprint for $\frac{1}{k!}(e^t - 1)^k$).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_03986

/-! ### Private analytic and exponential generating function helpers -/

private lemma choose_mul_factorial_div_eq {n k : ℕ} (hle : k ≤ n) :
    (n.choose k : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) / (k.factorial : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  exact_mod_cast (mul_right_comm _ _ _).trans (Nat.choose_mul_factorial_mul_factorial hle)

private lemma hasFPowerSeriesOnBall_of_hasSum_egf {f : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t)) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ a n / (n.factorial : ℝ))) 0
      (ENNReal.ofReal R) where
  r_le := ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
    have hsr := (hsum (r : ℝ)
      (by rw [abs_of_nonneg r.coe_nonneg]; exact ENNReal.coe_lt_ofReal.mp hr)).summable
    have h0 := hsr.tendsto_atTop_zero.norm; rw [norm_zero] at h0
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (h0.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_div, abs_div, abs_pow, abs_of_nonneg r.coe_nonneg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]; ring
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum {y} hy := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hR] at hy
    rw [zero_add]; refine (hsum y hy).congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    ring

private lemma iteratedDeriv_zero_eq_of_hasSum_egf {f : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    (n : ℕ) : iteratedDeriv n f 0 = a n := by
  have hp := (hasFPowerSeriesOnBall_of_hasSum_egf hR hsum).hasFPowerSeriesAt
  have heq := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff n)
    (hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at heq
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp heq.symm

private lemma summable_norm_of_hasSum_egf {f : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    {t : ℝ} (ht : |t| < R) : Summable (fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖) := by
  have hball := hasFPowerSeriesOnBall_of_hasSum_egf hR hsum
  have hmem : t ∈ Metric.eball (0 : ℝ)
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ a n / (n.factorial : ℝ))).radius :=
    Metric.eball_subset_eball hball.r_le <| by
      rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff hR]
  refine (FormalMultilinearSeries.summable_norm_apply _ hmem).congr fun n ↦ congrArg norm ?_
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]; ring

private lemma hasSum_egf_mul_at {a b : ℕ → ℝ} {A B t : ℝ}
    (ha : HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) A)
    (hb : HasSum (fun n : ℕ ↦ b n * (t ^ n / (n.factorial : ℝ))) B)
    (hna : Summable (fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖))
    (hnb : Summable (fun n : ℕ ↦ ‖b n * (t ^ n / (n.factorial : ℝ))‖)) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k)) *
        (t ^ n / (n.factorial : ℝ))) (A * B) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hna hnb
  rw [ha.tsum_eq, hb.tsum_eq] at hcauchy; refine hcauchy.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  calc (n.choose k : ℝ) * a k * b (n - k) * (t ^ n / (n.factorial : ℝ))
      = ((n.choose k : ℝ) * a k * b (n - k) * t ^ n) / (n.factorial : ℝ) := by ring
    _ = (a k * b (n - k) * (t ^ k * t ^ (n - k))) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        rw [div_eq_div_iff hn0 hden, hpow, ← hchoose]; ring
    _ = a k * (t ^ k / (k.factorial : ℝ)) *
          (b (n - k) * (t ^ (n - k) / ((n - k).factorial : ℝ))) := by ring

private lemma hasSum_egf_mul {f g : ℝ → ℝ} {a b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    (hg : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ b n * (t ^ n / (n.factorial : ℝ))) (g t))
    {t : ℝ} (ht : |t| < R) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k)) *
        (t ^ n / (n.factorial : ℝ))) (f t * g t) :=
  hasSum_egf_mul_at (hf t ht) (hg t ht)
    (summable_norm_of_hasSum_egf hR hf ht) (summable_norm_of_hasSum_egf hR hg ht)

private lemma exists_hasSum_iteratedDeriv_of_analyticAt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ iteratedDeriv n f 0 * (t ^ n / (n.factorial : ℝ))) (f t) := by
  obtain ⟨R, hR⟩ := hf.hasFPowerSeriesAt
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0)
  refine ⟨(r : ℝ), hr_pos, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.eball (0 : ℝ) R := lt_trans (by
    rw [edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr ht) hrR
  refine (hR.hasSum_sub hmem).congr_fun fun n ↦ ?_
  simp only [sub_zero, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]; ring

private lemma hasSum_exp_mul_egf (c t : ℝ) :
    HasSum (fun n : ℕ ↦ c ^ n * (t ^ n / (n.factorial : ℝ))) (Real.exp (c * t)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (c * t)).congr_fun fun n ↦ by rw [mul_pow]; ring

private lemma iteratedDeriv_exp_mul_zero (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (c * t)) 0 = c ^ n :=
  iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun t _ ↦ hasSum_exp_mul_egf c t) n

private lemma hasSum_inv_one_sub_egf {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ) * (t ^ n / (n.factorial : ℝ))) (1 / (1 - t)) :=
  one_div (1 - t) ▸ (hasSum_geometric_of_abs_lt_one ht).congr_fun fun n ↦
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

private lemma iteratedDeriv_inv_one_sub_zero (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (1 - t)⁻¹) 0 = (n.factorial : ℝ) := by
  simpa [one_div] using
    iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun _ ht ↦ hasSum_inv_one_sub_egf ht) n

private lemma iteratedDeriv_pow_eq_zero_of_lt {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) :
    ∀ {k n : ℕ}, n < k → iteratedDeriv n (g ^ k) 0 = 0
  | 0, _, hnk => absurd hnk (Nat.not_lt_zero _)
  | k + 1, n, hnk => by
    rw [pow_succ' g k, iteratedDeriv_mul hg.contDiffAt (hg.pow k).contDiffAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [hg0]
    · rw [iteratedDeriv_pow_eq_zero_of_lt hg hg0
        (by have := Finset.mem_range_succ_iff.mp hi; omega), mul_zero]

/-- Iterated derivative of $F \circ g$ at $0$ when $F, g$ are real-analytic at $0$ and
$g(0) = 0$. -/
theorem iteratedDeriv_comp_zero_of_map_zero {F g : ℝ → ℝ} (hF : AnalyticAt ℝ F 0)
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ F (g t)) 0 =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k F 0 * iteratedDeriv n (fun t : ℝ ↦ g t ^ k / (k.factorial : ℝ)) 0 := by
  let q : ℝ → ℝ := (Function.swap dslope 0)^[n + 1] F
  have hq : AnalyticAt ℝ q (g 0) := by rw [hg0]; exact hF.iterate_dslope (n + 1)
  have hqg : AnalyticAt ℝ (fun t : ℝ ↦ q (g t)) 0 := AnalyticAt.comp (g := q) (f := g) hq hg
  have hcoeff : ∀ k : ℕ, (Function.swap dslope 0)^[k] F 0 =
      iteratedDeriv k F 0 / (k.factorial : ℝ) := fun k ↦ by
    simpa [FormalMultilinearSeries.coeff_ofScalars] using
      hF.hasFPowerSeriesAt.iterate_dslope_apply_eq_coeff k
  have hdecomp : (fun t : ℝ ↦ F (g t)) =
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k F 0 * (g t ^ k / (k.factorial : ℝ))) +
      (g ^ (n + 1) * fun t ↦ q (g t)) := funext fun t ↦ by
    have hd := TauCeti.sum_add_pow_sub_smul_iterate_dslope F 0 (g t) (n + 1)
    simp only [sub_zero, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hd ⊢
    rw [← hd]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]; ring
  have hterm_cd : ∀ k : ℕ, ContDiffAt ℝ n
      (fun t ↦ iteratedDeriv k F 0 * (g t ^ k / (k.factorial : ℝ))) 0 :=
    fun k ↦ contDiffAt_const.mul ((hg.contDiffAt.pow k).div_const _)
  have hsum_cd : ContDiffAt ℝ n (fun t ↦ ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k F 0 * (g t ^ k / (k.factorial : ℝ))) 0 :=
    ContDiffAt.sum fun k _ ↦ hterm_cd k
  have hrem_cd : ContDiffAt ℝ n (g ^ (n + 1) * fun t ↦ q (g t)) 0 :=
    (hg.pow (n + 1)).contDiffAt.mul hqg.contDiffAt
  rw [hdecomp, iteratedDeriv_add hsum_cd hrem_cd]
  have hrem_zero : iteratedDeriv n (g ^ (n + 1) * fun t ↦ q (g t)) 0 = 0 := by
    rw [iteratedDeriv_mul (hg.pow (n + 1)).contDiffAt hqg.contDiffAt]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [iteratedDeriv_pow_eq_zero_of_lt hg hg0 (Finset.mem_range.mp hi), mul_zero, zero_mul]
  rw [hrem_zero, add_zero, iteratedDeriv_fun_sum fun k _ ↦ hterm_cd k]
  exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_const_mul_field _ _

/-! ### 1. Classical derangement numbers, polynomials, Stirling numbers, and Fubini polynomials -/

/-- The classical $r$-derangement number $D_n^{(r)}$, defined via the $n$-th derivative at $0$ of
$\frac{t^r}{(1 - t)^{r + 1}} e^{-t}$. -/
noncomputable def rDerangementNum (r n : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * Real.exp (-t)) 0

/-- Definitional unfolding of `rDerangementNum`. -/
theorem rDerangementNum_def (r n : ℕ) : rDerangementNum r n =
    iteratedDeriv n (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * Real.exp (-t)) 0 := rfl

/-- The classical derangement polynomial $D_n(x)$, defined via the $n$-th derivative at $0$ of
$\frac{e^{xt}}{1 - t} e^{-t}$. -/
noncomputable def derangementPoly (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * Real.exp (-t)) 0

/-- Definitional unfolding of `derangementPoly`. -/
theorem derangementPoly_def (n : ℕ) (x : ℝ) : derangementPoly n x =
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * Real.exp (-t)) 0 := rfl

/-- The classical type 2 derangement polynomial $d_n(x)$, defined via the $n$-th derivative at $0$
of $\frac{1}{1 - xt} e^{-t}$. -/
noncomputable def derangementPolyType2 (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - x * t) * Real.exp (-t)) 0

/-- Definitional unfolding of `derangementPolyType2`. -/
theorem derangementPolyType2_def (n : ℕ) (x : ℝ) : derangementPolyType2 n x =
    iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - x * t) * Real.exp (-t)) 0 := rfl

/-- Alternating factorial-sum formula $D_n = n! \sum_{k=0}^n \frac{(-1)^k}{k!}$. -/
theorem numDerangements_eq_factorial_mul_sum (n : ℕ) :
    (numDerangements n : ℝ) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) :=
  Nat.numDerangements_eq_factorial_mul_altSum_real n

/-- Binomial-factorial alternating sum $D_n = \sum_{k=0}^n \binom{n}{k} (n - k)! (-1)^k$. -/
theorem numDerangements_eq_sum_choose_mul_factorial (n : ℕ) :
    (numDerangements n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (-1 : ℝ) ^ k := by
  rw [numDerangements_eq_factorial_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [choose_mul_factorial_div_eq (Finset.mem_range_succ_iff.mp hk)]; ring

/-- Convergent EGF $\sum_{n=0}^{\infty} D_n \frac{t^n}{n!} = \frac{1}{1 - t} e^{-t}$ for
$|t| < 1$. -/
theorem hasSum_numDerangements_egf {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * (t ^ n / (n.factorial : ℝ)))
      (1 / (1 - t) * Real.exp (-t)) := by
  refine (hasSum_egf_mul zero_lt_one (fun _ hs ↦ hasSum_inv_one_sub_egf hs)
    (fun s _ ↦ by simpa using hasSum_exp_mul_egf (-1) s) ht).congr_fun fun n ↦ ?_
  congr 1; rw [numDerangements_eq_sum_choose_mul_factorial, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle, Nat.choose_symm hle]

/-- The $n$-th derivative at $0$ of $\frac{1}{1 - t} e^{-t}$ equals `numDerangements n`. -/
theorem iteratedDeriv_numDerangements_egf_zero (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - t) * Real.exp (-t)) 0 = (numDerangements n : ℝ) :=
  iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun _ ht ↦ hasSum_numDerangements_egf ht) n

private lemma hasSum_pow_div_one_sub_pow_egf (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (if r ≤ n then (n.choose r : ℝ) * (n.factorial : ℝ) else 0) * (t ^ n / (n.factorial : ℝ)))
      (t ^ r / (1 - t) ^ (r + 1)) := by
  let f : ℕ → ℝ := fun n ↦
    (if r ≤ n then (n.choose r : ℝ) * (n.factorial : ℝ) else 0) * (t ^ n / (n.factorial : ℝ))
  have hshift : HasSum (fun k : ℕ ↦ f (k + r)) (t ^ r / (1 - t) ^ (r + 1)) := by
    rw [show t ^ r / (1 - t) ^ (r + 1) = t ^ r * (1 - t)⁻¹ ^ (r + 1) by
      rw [inv_pow, div_eq_mul_inv]]
    refine ((Real.hasSum_choose_add_mul_pow r ht).mul_left (t ^ r)).congr_fun fun k ↦ ?_
    dsimp only [f]; rw [ite_eq_left (Nat.le_add_left r k), Nat.choose_symm_add, pow_add]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))]
  have hinit : ∑ j ∈ Finset.range r, f j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    dsimp only [f]; rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
  have h := (hasSum_nat_add_iff r).mp hshift; rwa [hinit, add_zero] at h

private lemma hasSum_rDerangementNum_aux (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (if r ≤ k then (k.choose r : ℝ) * (k.factorial : ℝ) else 0) * (-1 : ℝ) ^ (n - k)) *
        (t ^ n / (n.factorial : ℝ))) (t ^ r / (1 - t) ^ (r + 1) * Real.exp (-t)) :=
  hasSum_egf_mul zero_lt_one (fun _ hu ↦ hasSum_pow_div_one_sub_pow_egf r hu)
    (fun s _ ↦ by simpa using hasSum_exp_mul_egf (-1) s) ht

/-- Convergent EGF $\sum_{n=0}^{\infty} D_n^{(r)} \frac{t^n}{n!} =
\frac{t^r}{(1 - t)^{r + 1}} e^{-t}$ for $|t| < 1$. -/
theorem hasSum_rDerangementNum_egf (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ rDerangementNum r n * (t ^ n / (n.factorial : ℝ)))
      (t ^ r / (1 - t) ^ (r + 1) * Real.exp (-t)) :=
  (hasSum_rDerangementNum_aux r ht).congr_fun fun n ↦ by
    rw [rDerangementNum_def,
      iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun _ hs ↦ hasSum_rDerangementNum_aux r hs)]

/-- Below index $r$, the classical $r$-derangement numbers vanish: $D_n^{(r)} = 0$ for $n < r$. -/
theorem rDerangementNum_eq_zero_of_lt {r n : ℕ} (hnr : n < r) : rDerangementNum r n = 0 := by
  rw [rDerangementNum_def,
    iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun _ hs ↦ hasSum_rDerangementNum_aux r hs) n]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [ite_eq_right (by have := Finset.mem_range_succ_iff.mp hk; omega)]; ring

/-- Shifted EGF $\sum_{n=0}^{\infty} D_{n + r}^{(r)} \frac{t^{n + r}}{(n + r)!} =
\frac{t^r}{(1 - t)^{r + 1}} e^{-t}$ for $|t| < 1$. -/
theorem hasSum_rDerangementNum_egf_nat_add (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ rDerangementNum r (n + r) * (t ^ (n + r) / ((n + r).factorial : ℝ)))
      (t ^ r / (1 - t) ^ (r + 1) * Real.exp (-t)) := by
  refine (hasSum_nat_add_iff
    (f := fun n ↦ rDerangementNum r n * (t ^ n / (n.factorial : ℝ))) r).mpr ?_
  rw [Finset.sum_eq_zero fun i hi ↦ by
    rw [rDerangementNum_eq_zero_of_lt (Finset.mem_range.mp hi), zero_mul], add_zero]
  exact hasSum_rDerangementNum_egf r ht

/-- At $r = 0$, $D_n^{(0)}$ coincides with `numDerangements n`. -/
@[simp]
theorem rDerangementNum_zero_left (n : ℕ) : rDerangementNum 0 n = (numDerangements n : ℝ) := by
  simpa [rDerangementNum_def] using iteratedDeriv_numDerangements_egf_zero n

private lemma hasSum_derangementPoly_aux (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        ((n.factorial : ℝ) * ∑ m ∈ Finset.range (n + 1), (x - 1) ^ m / (m.factorial : ℝ)) *
          (t ^ n / (n.factorial : ℝ))) (Real.exp (x * t) / (1 - t) * Real.exp (-t)) := by
  have heq : Real.exp (x * t) / (1 - t) * Real.exp (-t) = 1 / (1 - t) * Real.exp ((x - 1) * t) := by
    calc Real.exp (x * t) / (1 - t) * Real.exp (-t)
        = 1 / (1 - t) * (Real.exp (x * t) * Real.exp (-t)) := by ring
      _ = 1 / (1 - t) * Real.exp ((x - 1) * t) := by rw [← Real.exp_add]; congr 2; ring
  rw [heq]
  refine (hasSum_egf_mul zero_lt_one (fun _ hs ↦ hasSum_inv_one_sub_egf hs)
    (fun s _ ↦ hasSum_exp_mul_egf (x - 1) s) ht).congr_fun fun n ↦ ?_
  congr 1; rw [← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Finset.mem_range_succ_iff.mp hm
  simp only [Nat.add_sub_cancel]
  have h := choose_mul_factorial_div_eq (Nat.sub_le n m)
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle] at h
  rw [h]; ring

/-- Explicit formula $D_n(x) = n! \sum_{m=0}^n \frac{(x - 1)^m}{m!}$ for classical derangement
polynomials. -/
theorem derangementPoly_eq_factorial_mul_sum (n : ℕ) (x : ℝ) :
    derangementPoly n x =
      (n.factorial : ℝ) * ∑ m ∈ Finset.range (n + 1), (x - 1) ^ m / (m.factorial : ℝ) :=
  iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun _ ht ↦ hasSum_derangementPoly_aux x ht) n

/-- Convergent EGF $\sum_{n=0}^{\infty} D_n(x) \frac{t^n}{n!} = \frac{e^{xt}}{1 - t} e^{-t}$ for
$|t| < 1$. -/
theorem hasSum_derangementPoly_egf (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ derangementPoly n x * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * t) / (1 - t) * Real.exp (-t)) :=
  (hasSum_derangementPoly_aux x ht).congr_fun fun n ↦ by rw [derangementPoly_eq_factorial_mul_sum]

/-- Binomial expansion $D_n(x) = \sum_{l=0}^n \binom{n}{l} D_l x^{n - l}$ for classical
derangement polynomials. -/
theorem derangementPoly_eq_sum_choose_mul (n : ℕ) (x : ℝ) :
    derangementPoly n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (numDerangements l : ℝ) * x ^ (n - l) := by
  have hfun : (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * Real.exp (-t)) =
      fun t : ℝ ↦ (1 / (1 - t) * Real.exp (-t)) * Real.exp (x * t) := funext fun _ ↦ by ring
  rw [derangementPoly_def, hfun]
  exact iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one
    (fun _ ht ↦ hasSum_egf_mul zero_lt_one (fun _ hs ↦ hasSum_numDerangements_egf hs)
      (fun s _ ↦ hasSum_exp_mul_egf x s) ht) n

/-- Evaluating `derangementPoly n` at $x = 0$ recovers `numDerangements n`. -/
@[simp]
theorem derangementPoly_zero_right (n : ℕ) : derangementPoly n 0 = (numDerangements n : ℝ) := by
  simp [derangementPoly_eq_factorial_mul_sum, numDerangements_eq_factorial_mul_sum]

/-- Evaluating `derangementPoly n` at $x = 1$ yields $n!$. -/
@[simp]
theorem derangementPoly_one_right (n : ℕ) : derangementPoly n 1 = (n.factorial : ℝ) := by
  rw [derangementPoly_eq_factorial_mul_sum, sub_self, Finset.sum_range_succ']; simp

/-- Degree-zero classical derangement polynomial $D_0(x) = 1$. -/
@[simp]
theorem derangementPoly_zero_left (x : ℝ) : derangementPoly 0 x = 1 := by
  simp [derangementPoly_eq_factorial_mul_sum]

/-- Asymptotic ratio limit $\lim_{m \to \infty} \frac{D_m(x)}{m!} = e^{x - 1}$. -/
theorem tendsto_derangementPoly_div_factorial (x : ℝ) :
    Tendsto (fun m : ℕ ↦ derangementPoly m x / (m.factorial : ℝ))
      atTop (𝓝 (Real.exp (x - 1))) := by
  have hexp : HasSum (fun k : ℕ ↦ (x - 1) ^ k / (k.factorial : ℝ)) (Real.exp (x - 1)) := by
    have h := hasSum_exp_mul_egf (x - 1) 1; rw [mul_one] at h; exact h.congr_fun fun _ ↦ by ring
  refine (hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [derangementPoly_eq_factorial_mul_sum,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

private lemma hasSum_derangementPolyType2_aux (x : ℝ) {t : ℝ} (hxt : |x * t| < 1) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) * x ^ (n - k)) *
        (t ^ n / (n.factorial : ℝ))) (1 / (1 - x * t) * Real.exp (-t)) := by
  have hgeom : HasSum (fun n : ℕ ↦ (x ^ n * (n.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ)))
      (1 / (1 - x * t)) := one_div (1 - x * t) ▸
    (hasSum_geometric_of_abs_lt_one hxt).congr_fun fun n ↦ by
      rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hngeom : Summable
      (fun n : ℕ ↦ ‖(x ^ n * (n.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ))‖) :=
    (summable_geometric_of_lt_one (abs_nonneg (x * t)) hxt).congr fun n ↦ by
      rw [Real.norm_eq_abs, ← abs_pow, mul_pow, mul_assoc,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hexp : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (t ^ n / (n.factorial : ℝ))) (Real.exp (-t)) := by
    simpa using hasSum_exp_mul_egf (-1) t
  have hnexp := summable_norm_of_hasSum_egf (R := |t| + 1) (by positivity)
    (fun s _ ↦ by simpa using hasSum_exp_mul_egf (-1) s) (by linarith)
  have hprod := hasSum_egf_mul_at hexp hgeom hnexp hngeom
  rw [mul_comm (Real.exp (-t))] at hprod; refine hprod.congr_fun fun n ↦ ?_
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h := choose_mul_factorial_div_eq (Finset.mem_range_succ_iff.mp hk)
  calc (n.factorial : ℝ) * ((-1 : ℝ) ^ k / (k.factorial : ℝ) * x ^ (n - k))
      = ((n.factorial : ℝ) / (k.factorial : ℝ)) * (-1 : ℝ) ^ k * x ^ (n - k) := by ring
    _ = (n.choose k : ℝ) * (-1 : ℝ) ^ k * (x ^ (n - k) * ((n - k).factorial : ℝ)) := by
        rw [← h]; ring

/-- Explicit formula $d_n(x) = n! \sum_{k=0}^n \frac{(-1)^k}{k!} x^{n - k}$ for classical type 2
derangement polynomials. -/
theorem derangementPolyType2_eq_factorial_mul_sum (n : ℕ) (x : ℝ) :
    derangementPolyType2 n x =
      (n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) * x ^ (n - k) := by
  let R : ℝ := if x = 0 then 1 else |x|⁻¹
  have hR : 0 < R := by dsimp only [R]; split_ifs with hx; exacts [zero_lt_one, by positivity]
  refine iteratedDeriv_zero_eq_of_hasSum_egf hR (fun t ht ↦
    hasSum_derangementPolyType2_aux x ?_) n
  by_cases hx : x = 0
  · simp [hx]
  · simp only [R, hx, ↓reduceIte] at ht
    calc |x * t| = |x| * |t| := abs_mul x t
      _ < |x| * |x|⁻¹ := mul_lt_mul_of_pos_left ht (abs_pos.mpr hx)
      _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hx)

/-- Convergent EGF $\sum_{n=0}^{\infty} d_n(x) \frac{t^n}{n!} = \frac{1}{1 - xt} e^{-t}$ whenever
$|xt| < 1$. -/
theorem hasSum_derangementPolyType2_egf (x : ℝ) {t : ℝ} (hxt : |x * t| < 1) :
    HasSum (fun n : ℕ ↦ derangementPolyType2 n x * (t ^ n / (n.factorial : ℝ)))
      (1 / (1 - x * t) * Real.exp (-t)) :=
  (hasSum_derangementPolyType2_aux x hxt).congr_fun fun n ↦ by
    rw [derangementPolyType2_eq_factorial_mul_sum]

/-- Evaluating `derangementPolyType2 n` at $x = 1$ recovers `numDerangements n`. -/
@[simp]
theorem derangementPolyType2_one_right (n : ℕ) :
    derangementPolyType2 n 1 = (numDerangements n : ℝ) := by
  simp [derangementPolyType2_eq_factorial_mul_sum, numDerangements_eq_factorial_mul_sum]

/-- Degree-zero classical type 2 derangement polynomial $d_0(x) = 1$. -/
@[simp]
theorem derangementPolyType2_zero_left (x : ℝ) : derangementPolyType2 0 x = 1 := by
  simp [derangementPolyType2_eq_factorial_mul_sum]

/-- Stirling expansion $F_n(x) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} k! x^k$ of classical
Fubini polynomials over $\mathbb{R}$. -/
theorem fubiniPoly_eq_sum_stirlingSecond (n : ℕ) (x : ℝ) :
    fubiniPoly x n =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * (k.factorial : ℝ) * x ^ k := by
  rw [fubiniPoly_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convergent EGF $\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k} \frac{t^n}{n!} =
\frac{(e^t - 1)^k}{k!}$. -/
theorem hasSum_stirlingSecond_egf (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n.stirlingSecond k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) :=
  (Real.hasSum_stirlingSecond_div_factorial k t).congr_fun fun _ ↦ (mul_div_assoc _ _ _).symm

/-- Shifted EGF $\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n + k}{k} \frac{t^{n + k}}{(n + k)!} =
\frac{(e^t - 1)^k}{k!}$. -/
theorem hasSum_stirlingSecond_egf_nat_add (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((n + k).stirlingSecond k : ℝ) * (t ^ (n + k) / ((n + k).factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  refine (hasSum_nat_add_iff
    (f := fun n ↦ (n.stirlingSecond k : ℝ) * (t ^ n / (n.factorial : ℝ))) k).mpr ?_
  rw [Finset.sum_eq_zero fun i hi ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hi)], add_zero]
  exact hasSum_stirlingSecond_egf k t

/-- The $n$-th derivative at $0$ of $\frac{(e^t - 1)^k}{k!}$ equals
$\genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem iteratedDeriv_exp_sub_one_pow_div_factorial_zero (n k : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (Real.exp t - 1) ^ k / (k.factorial : ℝ)) 0 =
      (n.stirlingSecond k : ℝ) :=
  iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun t _ ↦ hasSum_stirlingSecond_egf k t) n

/-- Convergent EGF $\sum_{n=0}^{\infty} F_n(x) \frac{t^n}{n!} = \frac{1}{1 - x(e^t - 1)}$ when
$|x|(e^{|t|} - 1) < 1$. -/
theorem hasSum_fubiniPoly_egf {x t : ℝ} (hxt : |x| * (Real.exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ fubiniPoly x n * (t ^ n / (n.factorial : ℝ)))
      (1 / (1 - x * (Real.exp t - 1))) := by simpa [one_div] using Real.hasSum_fubiniPoly hxt

/-- The $n$-th derivative at $0$ of $\frac{1}{1 - x(e^t - 1)}$ equals $F_n(x)$. -/
theorem iteratedDeriv_fubini_egf_zero (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - x * (Real.exp t - 1))) 0 = fubiniPoly x n := by
  let R : ℝ := if x = 0 then 1 else Real.log (1 + |x|⁻¹)
  have hR : 0 < R := by
    dsimp only [R]; split_ifs with hx
    · exact zero_lt_one
    · exact Real.log_pos (by linarith [inv_pos.mpr (abs_pos.mpr hx)])
  refine iteratedDeriv_zero_eq_of_hasSum_egf hR (fun t ht ↦ hasSum_fubiniPoly_egf ?_) n
  by_cases hx : x = 0
  · simp [hx]
  · simp only [R, hx, ↓reduceIte] at ht
    have hpos : 0 < 1 + |x|⁻¹ := by linarith [inv_pos.mpr (abs_pos.mpr hx)]
    have hexp : Real.exp |t| < 1 + |x|⁻¹ := by
      simpa [Real.exp_log hpos] using Real.exp_lt_exp.mpr ht
    calc |x| * (Real.exp |t| - 1) < |x| * |x|⁻¹ :=
          mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr hx)
      _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hx)

/-- Convergent EGF $\sum_{n=0}^{\infty} s(n, k) \frac{t^n}{n!} = \frac{(\log(1 + t))^k}{k!}$ for
$|t| < 1$. -/
theorem hasSum_signedStirlingFirst_egf (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.signedStirlingFirst n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      (Real.log (1 + t) ^ k / (k.factorial : ℝ)) :=
  (Real.hasSum_signedStirlingFirst_div_factorial k ht).congr_fun fun _ ↦ (mul_div_assoc _ _ _).symm

/-- Shifted EGF $\sum_{n=0}^{\infty} s(n + k, k) \frac{t^{n + k}}{(n + k)!} =
\frac{(\log(1 + t))^k}{k!}$ for $|t| < 1$. -/
theorem hasSum_signedStirlingFirst_egf_nat_add (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (Nat.signedStirlingFirst (n + k) k : ℝ) * (t ^ (n + k) / ((n + k).factorial : ℝ)))
      (Real.log (1 + t) ^ k / (k.factorial : ℝ)) := by
  refine (hasSum_nat_add_iff
    (f := fun n ↦ (Nat.signedStirlingFirst n k : ℝ) * (t ^ n / (n.factorial : ℝ))) k).mpr ?_
  rw [Finset.sum_eq_zero fun i hi ↦ by
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hi)], add_zero]
  exact hasSum_signedStirlingFirst_egf k ht

/-- The $n$-th derivative at $0$ of $\frac{(\log(1 + t))^k}{k!}$ equals
`Nat.signedStirlingFirst n k`. -/
theorem iteratedDeriv_log_one_add_pow_div_factorial_zero (n k : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.log (1 + t) ^ k / (k.factorial : ℝ)) 0 =
      (Nat.signedStirlingFirst n k : ℝ) :=
  iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one (fun _ ht ↦ hasSum_signedStirlingFirst_egf k ht) n

/-- Sign relation $\genfrac{[}{]}{0pt}{}{n}{k} = (-1)^{n - k} s(n, k)$ over $\mathbb{R}$. -/
theorem stirlingFirst_eq_neg_one_pow_mul_signedStirlingFirst (n k : ℕ) :
    (n.stirlingFirst k : ℝ) = (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) := by
  rw [Nat.signedStirlingFirst_def]; push_cast; rw [← mul_assoc, ← mul_pow]; simp

/-- Convergent EGF $\sum_{n=0}^{\infty} \genfrac{[}{]}{0pt}{}{n}{k} \frac{t^n}{n!} =
\frac{(-1)^k}{k!} (\log(1 - t))^k$ for $|t| < 1$. -/
theorem hasSum_stirlingFirst_neg_egf (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (n.stirlingFirst k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) * Real.log (1 - t) ^ k) := by
  have hnt : |-t| < 1 := by simpa using ht
  rw [show (-1 : ℝ) ^ k / (k.factorial : ℝ) * Real.log (1 - t) ^ k =
      (-1 : ℝ) ^ k * (Real.log (1 + -t) ^ k / (k.factorial : ℝ)) by rw [sub_eq_add_neg]; ring]
  refine ((hasSum_signedStirlingFirst_egf k hnt).mul_left ((-1 : ℝ) ^ k)).congr_fun fun n ↦ ?_
  rcases lt_or_ge n k with hlt | hle
  · simp [Nat.stirlingFirst_eq_zero_of_lt hlt, Nat.signedStirlingFirst_eq_zero_of_lt hlt]
  · rw [stirlingFirst_eq_neg_one_pow_mul_signedStirlingFirst, neg_eq_neg_one_mul t, mul_pow]
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) := by
      rw [← Nat.sub_add_cancel hle, pow_add, mul_left_comm, ← mul_pow]; simp
    symm
    calc (-1 : ℝ) ^ k * ((Nat.signedStirlingFirst n k : ℝ) *
          (((-1 : ℝ) ^ n * t ^ n) / (n.factorial : ℝ)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n) * (Nat.signedStirlingFirst n k : ℝ) *
            (t ^ n / (n.factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ) *
            (t ^ n / (n.factorial : ℝ)) := by rw [hpow]

/-! ### 2. Moment-generating function condition, partial sums, and probabilistic Stirling/Bell -/

section MGFCondition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Equivalence between `0 ∈ interior (integrableExpSet Y P)` and the convergent moment series
$E[e^{tY}] = \sum_{n=0}^{\infty} E[Y^n] \frac{t^n}{n!}$ on a neighborhood $|t| < r$ of $0$. -/
theorem mem_interior_integrableExpSet_zero_iff_exists_hasSum (Y : Ω → ℝ) :
    0 ∈ interior (integrableExpSet Y P) ↔
      ∃ r > 0, ∀ t : ℝ, |t| < r →
        t ∈ integrableExpSet Y P ∧
          HasSum (fun n : ℕ ↦ (∫ ω, Y ω ^ n ∂P) * (t ^ n / (n.factorial : ℝ))) (mgf Y P t) := by
  constructor
  · intro hY
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hY)
    obtain ⟨r₂, hr₂_pos, hr₂_sum⟩ := exists_hasSum_iteratedDeriv_of_analyticAt (analyticAt_mgf hY)
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun t ht ↦ ⟨?_, ?_⟩⟩
    · exact interior_subset (hr₁_sub (by
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le ht (min_le_left _ _)))
    · exact (hr₂_sum t (lt_of_lt_of_le ht (min_le_right _ _))).congr_fun fun n ↦ by
        rw [iteratedDeriv_mgf_zero hY n]; rfl
  · rintro ⟨r, hr_pos, hr⟩
    exact mem_interior.mpr ⟨Metric.ball (0 : ℝ) r,
      fun t ht ↦ (hr t (by simpa [Metric.mem_ball, dist_zero_right] using ht)).1,
      Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩

private lemma mem_interior_integrableExpSet_affine {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ a * Y ω + b) P) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hY)
  refine mem_interior.mpr ⟨Metric.ball (0 : ℝ) r, fun t ht ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  have hta : t * a ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht ⊢
    exact lt_of_le_of_lt (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) ha) ht
  have hint : Integrable (fun ω ↦ Real.exp ((t * a) * Y ω)) P := interior_subset (hr_sub hta)
  change Integrable (fun ω ↦ Real.exp (t * (a * Y ω + b))) P
  refine (hint.const_mul (Real.exp (t * b))).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

/-- If `0 ∈ interior (integrableExpSet Y P)`, then `0 ∈ interior (integrableExpSet (-Y) P)`. -/
theorem mem_interior_integrableExpSet_neg {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) : 0 ∈ interior (integrableExpSet (-Y) P) := by
  rw [show (-Y : Ω → ℝ) = fun ω ↦ -1 * Y ω + 0 from funext fun ω ↦ by simp]
  exact mem_interior_integrableExpSet_affine hY (by norm_num) 0

/-- If `0 ∈ interior (integrableExpSet Y P)`, then
`0 ∈ interior (integrableExpSet (fun ω ↦ x - Y ω) P)` for every $x \in \mathbb{R}$. -/
theorem mem_interior_integrableExpSet_const_sub {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (x : ℝ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ x - Y ω) P) := by
  rw [show (fun ω ↦ x - Y ω) = fun ω ↦ -1 * Y ω + x from funext fun _ ↦ by ring]
  exact mem_interior_integrableExpSet_affine hY (by norm_num) x

/-- Analyticity of $t \mapsto E[e^{-tY}]$ at $0$ when `0 ∈ interior (integrableExpSet Y P)`. -/
theorem analyticAt_mgf_neg {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) :
    AnalyticAt ℝ (fun t : ℝ ↦ mgf Y P (-t)) 0 := by
  rw [show (fun t : ℝ ↦ mgf Y P (-t)) = mgf (-Y) P from funext fun _ ↦ mgf_neg.symm]
  exact analyticAt_mgf (mem_interior_integrableExpSet_neg hY)

/-- The $n$-th derivative at $0$ of $t \mapsto E[e^{-tY}]$ is $(-1)^n E[Y^n]$. -/
theorem iteratedDeriv_mgf_neg_zero {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P))
    (n : ℕ) : iteratedDeriv n (fun t : ℝ ↦ mgf Y P (-t)) 0 = (-1 : ℝ) ^ n * ∫ ω, Y ω ^ n ∂P := by
  rw [iteratedDeriv_comp_neg n (mgf Y P) 0, neg_zero, iteratedDeriv_mgf_zero hY n, smul_eq_mul]; rfl

/-- Shift identity $E[e^{t(x - Y)}] = e^{xt} E[e^{-tY}]$ for all $x, t \in \mathbb{R}$. -/
theorem mgf_const_sub_eq (Y : Ω → ℝ) (x t : ℝ) :
    mgf (fun ω ↦ x - Y ω) P t = Real.exp (x * t) * mgf Y P (-t) := by
  rw [show (fun ω ↦ x - Y ω) = fun ω ↦ x + (-Y) ω from funext fun ω ↦ sub_eq_add_neg x (Y ω),
    mgf_const_add, mul_comm t x, mgf_neg]

/-- Analyticity of $t \mapsto e^{xt} E[e^{-tY}]$ at $0$ when
`0 ∈ interior (integrableExpSet Y P)`. -/
theorem analyticAt_exp_mul_mgf_neg {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P))
    (x : ℝ) : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (x * t) * mgf Y P (-t)) 0 := by
  rw [show (fun t : ℝ ↦ Real.exp (x * t) * mgf Y P (-t)) = mgf (fun ω ↦ x - Y ω) P from
    funext fun t ↦ (mgf_const_sub_eq Y x t).symm]
  exact analyticAt_mgf (mem_interior_integrableExpSet_const_sub hY x)

/-- The $n$-th derivative at $0$ of $t \mapsto e^{xt} E[e^{-tY}]$ equals $E[(x - Y)^n]$. -/
theorem iteratedDeriv_exp_mul_mgf_neg_zero {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (x * t) * mgf Y P (-t)) 0 = ∫ ω, (x - Y ω) ^ n ∂P := by
  rw [show (fun t : ℝ ↦ Real.exp (x * t) * mgf Y P (-t)) = mgf (fun ω ↦ x - Y ω) P from
    funext fun t ↦ (mgf_const_sub_eq Y x t).symm,
    iteratedDeriv_mgf_zero (mem_interior_integrableExpSet_const_sub hY x) n]; rfl

end MGFCondition

/-! ### Partial sums of independent copies, probabilistic Stirling II, and Bell polynomials -/

/-- The partial sum $S_k(\omega) = \sum_{j=1}^k Y_j(\omega)$, with $S_0(\omega) = 0$. -/
def partialSum {Ω : Type*} (seqY : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, seqY j ω

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {Ω : Type*} (seqY : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum seqY k ω = ∑ j ∈ Finset.Icc 1 k, seqY j ω := rfl

/-- Empty partial sum $S_0 = 0$. -/
@[simp, grind =]
theorem partialSum_zero {Ω : Type*} (seqY : ℕ → Ω → ℝ) (ω : Ω) : partialSum seqY 0 ω = 0 := by
  simp [partialSum_def]

/-- Successor partial sum $S_{k + 1} = S_k + Y_{k + 1}$. -/
@[simp, grind =]
theorem partialSum_succ {Ω : Type*} (seqY : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum seqY (k + 1) ω = partialSum seqY k ω + seqY (k + 1) ω := by
  rw [partialSum_def, partialSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]

section PartialSumProperties

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- Moment-generating function $E[e^{t S_k}] = (E[e^{t Y}])^k$ of the partial sum $S_k$. -/
theorem mgf_partialSum {Y : Ω → ℝ} {seqY : ℕ → Ω' → ℝ} (hindep : iIndepFun seqY P')
    (hident : ∀ j : ℕ, 1 ≤ j → IdentDistrib (seqY j) Y P' P) (k : ℕ) (t : ℝ) :
    mgf (partialSum seqY k) P' t = (mgf Y P t) ^ k := by
  change mgf (fun ω ↦ ∑ j ∈ Finset.Icc 1 k, seqY j ω) P' t = (mgf Y P t) ^ k
  rw [hindep.mgf_sum_of_aemeasurable
    (fun j hj ↦ (hident j (Finset.mem_Icc.mp hj).1).aemeasurable_fst),
    Finset.prod_congr rfl fun j hj ↦
      congrFun (mgf_congr_identDistrib (hident j (Finset.mem_Icc.mp hj).1)) t,
    Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- If `0 ∈ interior (integrableExpSet Y P)`, then
`0 ∈ interior (integrableExpSet (partialSum seqY k) P')`. -/
theorem mem_interior_integrableExpSet_partialSum [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {seqY : ℕ → Ω' → ℝ} (hindep : iIndepFun seqY P')
    (hident : ∀ j : ℕ, 1 ≤ j → IdentDistrib (seqY j) Y P' P)
    (hY : 0 ∈ interior (integrableExpSet Y P)) (k : ℕ) :
    0 ∈ interior (integrableExpSet (partialSum seqY k) P') := by
  have _ : IsProbabilityMeasure P' := hindep.isProbabilityMeasure
  refine interior_mono (fun t ht ↦ ?_) hY
  refine hindep.integrable_exp_mul_sum_of_aemeasurable
    (fun j hj ↦ (hident j (Finset.mem_Icc.mp hj).1).aemeasurable_fst) fun j hj ↦ ?_
  rw [← mgf_pos_iff, mgf_congr_identDistrib (hident j (Finset.mem_Icc.mp hj).1)]; exact mgf_pos ht

/-- The $n$-th moment $E[S_k^n]$ equals the $n$-th derivative at $0$ of $(E[e^{tY}])^k$. -/
theorem integral_partialSum_pow_eq_iteratedDeriv [IsProbabilityMeasure P] {Y : Ω → ℝ}
    {seqY : ℕ → Ω' → ℝ} (hindep : iIndepFun seqY P')
    (hident : ∀ j : ℕ, 1 ≤ j → IdentDistrib (seqY j) Y P' P)
    (hY : 0 ∈ interior (integrableExpSet Y P)) (k n : ℕ) :
    ∫ ω, partialSum seqY k ω ^ n ∂P' = iteratedDeriv n (fun t : ℝ ↦ (mgf Y P t) ^ k) 0 := by
  rw [← show mgf (partialSum seqY k) P' = fun t : ℝ ↦ (mgf Y P t) ^ k from
    funext fun t ↦ mgf_partialSum hindep hident k t,
    iteratedDeriv_mgf_zero (mem_interior_integrableExpSet_partialSum hindep hident hY k) n]; rfl

end PartialSumProperties

/-- Canonical countable product probability measure $\bigotimes_{j \in \mathbb{N}} P$ on
$\mathbb{N} \to \Omega$. -/
noncomputable def iidMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Measure (ℕ → Ω) :=
  Measure.infinitePi (fun _ : ℕ ↦ P)

/-- Definitional unfolding of `iidMeasure`. -/
theorem iidMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    iidMeasure P = Measure.infinitePi (fun _ : ℕ ↦ P) := rfl

instance isProbabilityMeasure_iidMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (iidMeasure P) := by
  rw [iidMeasure_def]; infer_instance

/-- Canonical coordinate copy sequence $Y_j(\omega) = Y(\omega_j)$ on $\mathbb{N} \to \Omega$. -/
def iidSeq {Ω : Type*} (Y : Ω → ℝ) (j : ℕ) (ω : ℕ → Ω) : ℝ := Y (ω j)

/-- Definitional unfolding of `iidSeq`. -/
theorem iidSeq_def {Ω : Type*} (Y : Ω → ℝ) (j : ℕ) (ω : ℕ → Ω) : iidSeq Y j ω = Y (ω j) := rfl

/-- Pointwise evaluation of `iidSeq`. -/
@[simp, grind =]
theorem iidSeq_apply {Ω : Type*} (Y : Ω → ℝ) (j : ℕ) (ω : ℕ → Ω) : iidSeq Y j ω = Y (ω j) := rfl

/-- Under `iidMeasure P`, `iidSeq Y` is mutually independent whenever $Y$ is measurable. -/
theorem iIndepFun_iidSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) :
    iIndepFun (iidSeq Y) (iidMeasure P) := by
  rw [iidMeasure_def]; exact iIndepFun_infinitePi (fun _ : ℕ ↦ hY)

/-- Every coordinate `iidSeq Y j` under `iidMeasure P` is identically distributed with $Y$ under
$P$ whenever $Y$ is measurable. -/
theorem identDistrib_iidSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (j : ℕ) :
    IdentDistrib (iidSeq Y j) Y (iidMeasure P) P where
  aemeasurable_fst := (hY.comp (measurable_pi_apply j)).aemeasurable
  aemeasurable_snd := hY.aemeasurable
  map_eq := by
    change ((iidMeasure P).map (Y ∘ Function.eval j)) = P.map Y
    rw [← Measure.map_map hY (measurable_pi_apply j), iidMeasure_def, Measure.infinitePi_map_eval]

/-- Existence of an i.i.d. copy sequence on `iidMeasure P` from
`0 ∈ interior (integrableExpSet Y P)` alone. -/
theorem exists_iid_of_mem_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ seqY : ℕ → (ℕ → Ω) → ℝ,
      iIndepFun seqY (iidMeasure P) ∧ ∀ j : ℕ, IdentDistrib (seqY j) Y (iidMeasure P) P := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hY)
  have hr2 : Integrable (fun ω ↦ Real.exp ((r / 2) * Y ω)) P := interior_subset (hr_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    linarith))
  have hae := aemeasurable_of_integrable_exp_mul (half_pos hr_pos).ne' hr2 (interior_subset hY)
  exact ⟨iidSeq (hae.mk Y), iIndepFun_iidSeq hae.measurable_mk, fun j ↦
    (identDistrib_iidSeq hae.measurable_mk j).trans
      (IdentDistrib.of_ae_eq hae.measurable_mk.aemeasurable hae.ae_eq_mk.symm)⟩

/-- Probabilistic Stirling number of the second kind ${n \brace k}_Y$, defined as the $n$-th
derivative at $0$ of $\frac{1}{k!} (E[e^{tY}] - 1)^k$. -/
noncomputable def probStirlingSecond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n k : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ (mgf Y P t - 1) ^ k / (k.factorial : ℝ)) 0

/-- Definitional unfolding of `probStirlingSecond`. -/
theorem probStirlingSecond_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (n k : ℕ) : probStirlingSecond P Y n k =
      iteratedDeriv n (fun t : ℝ ↦ (mgf Y P t - 1) ^ k / (k.factorial : ℝ)) 0 := rfl

/-- Base value ${0 \brace 0}_Y = 1$. -/
@[simp, grind =]
theorem probStirlingSecond_zero_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) :
    probStirlingSecond P Y 0 0 = 1 := by simp [probStirlingSecond_def]

/-- Boundary vanishing ${n + 1 \brace 0}_Y = 0$. -/
@[simp, grind =]
theorem probStirlingSecond_succ_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n : ℕ) : probStirlingSecond P Y (n + 1) 0 = 0 := by
  simp [probStirlingSecond_def, iteratedDeriv_const]

/-- Above the main diagonal ($n < k$), ${n \brace k}_Y = 0$. -/
theorem probStirlingSecond_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) {n k : ℕ}
    (hnk : n < k) : probStirlingSecond P Y n k = 0 := by
  have hg : AnalyticAt ℝ (fun t : ℝ ↦ mgf Y P t - 1) 0 :=
    (analyticAt_mgf hY).sub analyticAt_const
  rw [probStirlingSecond_def, iteratedDeriv_div_const]
  change iteratedDeriv n ((fun t : ℝ ↦ mgf Y P t - 1) ^ k) 0 / (k.factorial : ℝ) = 0
  rw [iteratedDeriv_pow_eq_zero_of_lt hg (by simp) hnk, zero_div]

/-- Convergent EGF $\sum_{n=0}^{\infty} {n \brace k}_Y \frac{t^n}{n!} =
\frac{1}{k!} (E[e^{tY}] - 1)^k$ on a uniform neighborhood $|t| < r$ independent of $k$. -/
theorem hasSum_probStirlingSecond_egf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ r > 0, ∀ (k : ℕ) {t : ℝ}, |t| < r →
      HasSum (fun n : ℕ ↦ probStirlingSecond P Y n k * (t ^ n / (n.factorial : ℝ)))
        ((mgf Y P t - 1) ^ k / (k.factorial : ℝ)) := by
  obtain ⟨r, hr_pos, hr⟩ := (mem_interior_integrableExpSet_zero_iff_exists_hasSum Y).mp hY
  have hsub : ∀ {t : ℝ}, |t| < r →
      HasSum (fun n : ℕ ↦ (if n = 0 then 0 else ∫ ω, Y ω ^ n ∂P) * (t ^ n / (n.factorial : ℝ)))
        (mgf Y P t - 1) := fun {t} ht ↦ by
    have h1 : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) * (t ^ n / (n.factorial : ℝ)))
        1 := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
    exact ((hr t ht).2.sub h1).congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  have hpow : ∀ k : ℕ, ∃ c : ℕ → ℝ, ∀ {t : ℝ}, |t| < r →
      HasSum (fun n : ℕ ↦ c n * (t ^ n / (n.factorial : ℝ))) ((mgf Y P t - 1) ^ k) := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨fun n ↦ if n = 0 then 1 else 0, fun {_} _ ↦ by
        simpa [pow_zero] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by
          by_cases hn : n = 0 <;> simp [hn]⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨fun n ↦ ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * c j * (if n - j = 0 then 0 else ∫ ω, Y ω ^ (n - j) ∂P),
        fun {t} ht ↦ pow_succ (mgf Y P t - 1) k ▸
          hasSum_egf_mul hr_pos (fun _ hs ↦ hc hs) (fun _ hs ↦ hsub hs) ht⟩
  refine ⟨r, hr_pos, fun k {t} ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := hpow k
  have hdiv : ∀ s : ℝ, |s| < r →
      HasSum (fun n : ℕ ↦ (c n / (k.factorial : ℝ)) * (s ^ n / (n.factorial : ℝ)))
        ((mgf Y P s - 1) ^ k / (k.factorial : ℝ)) := fun s hs ↦ by
    simpa [div_mul_eq_mul_div, mul_div_assoc] using (hc hs).div_const (k.factorial : ℝ)
  exact (hdiv t ht).congr_fun fun n ↦ by
    rw [probStirlingSecond_def, iteratedDeriv_zero_eq_of_hasSum_egf hr_pos hdiv n]

/-- Shifted EGF $\sum_{n=0}^{\infty} {n + k \brace k}_Y \frac{t^{n + k}}{(n + k)!} =
\frac{1}{k!} (E[e^{tY}] - 1)^k$ on a uniform neighborhood $|t| < r$. -/
theorem hasSum_probStirlingSecond_egf_nat_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ r > 0, ∀ (k : ℕ) {t : ℝ}, |t| < r →
      HasSum (fun n : ℕ ↦
        probStirlingSecond P Y (n + k) k * (t ^ (n + k) / ((n + k).factorial : ℝ)))
        ((mgf Y P t - 1) ^ k / (k.factorial : ℝ)) := by
  obtain ⟨r, hr_pos, hr⟩ := hasSum_probStirlingSecond_egf hY
  refine ⟨r, hr_pos, fun k {t} ht ↦ (hasSum_nat_add_iff
    (f := fun n ↦ probStirlingSecond P Y n k * (t ^ n / (n.factorial : ℝ))) k).mpr ?_⟩
  rw [Finset.sum_eq_zero fun i hi ↦ by
    rw [probStirlingSecond_eq_zero_of_lt hY (Finset.mem_range.mp hi), zero_mul], add_zero]
  exact hr k ht

/-- Partial-sum expectation formula
${n \brace k}_Y = \frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} E[S_j^n]$. -/
theorem probStirlingSecond_eq_sum_partialSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {Y : Ω → ℝ} {seqY : ℕ → Ω' → ℝ} (hindep : iIndepFun seqY P')
    (hident : ∀ j : ℕ, 1 ≤ j → IdentDistrib (seqY j) Y P' P)
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n k : ℕ) :
    probStirlingSecond P Y n k =
      1 / (k.factorial : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * ∫ ω, partialSum seqY j ω ^ n ∂P' := by
  have hbinom : (fun t : ℝ ↦ (mgf Y P t - 1) ^ k) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * (mgf Y P t) ^ j := by
    ext t; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [probStirlingSecond_def, iteratedDeriv_div_const, div_eq_inv_mul, one_div, hbinom,
    iteratedDeriv_fun_sum fun j _ ↦ contDiffAt_const.mul ((analyticAt_mgf hY).contDiffAt.pow j)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedDeriv_const_mul_field, integral_partialSum_pow_eq_iteratedDeriv hindep hident hY]

/-- Binomial-Stirling expansion $E[S_m^n] = \sum_{k=0}^n \binom{m}{k} k!\, {n \brace k}_Y$. -/
theorem integral_partialSum_pow_eq_sum_probStirlingSecond {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {Y : Ω → ℝ} {seqY : ℕ → Ω' → ℝ} (hindep : iIndepFun seqY P')
    (hident : ∀ j : ℕ, 1 ≤ j → IdentDistrib (seqY j) Y P' P)
    (hY : 0 ∈ interior (integrableExpSet Y P)) (m n : ℕ) :
    ∫ ω, partialSum seqY m ω ^ n ∂P' =
      ∑ k ∈ Finset.range (n + 1),
        (m.choose k : ℝ) * (k.factorial : ℝ) * probStirlingSecond P Y n k := by
  have hbinom : (fun t : ℝ ↦ (mgf Y P t) ^ m) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * (k.factorial : ℝ)) * ((mgf Y P t - 1) ^ k / (k.factorial : ℝ)) := by
    ext t; conv_lhs => rw [show mgf Y P t = (mgf Y P t - 1) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm ((mgf Y P t - 1) ^ k)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hg_cd : ContDiffAt ℝ n (fun t : ℝ ↦ mgf Y P t - 1) 0 :=
    ((analyticAt_mgf hY).sub analyticAt_const).contDiffAt
  rw [integral_partialSum_pow_eq_iteratedDeriv hindep hident hY, hbinom,
    iteratedDeriv_fun_sum fun k _ ↦ contDiffAt_const.mul ((hg_cd.pow k).div_const _),
    Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_const_mul_field, ← probStirlingSecond_def]]
  let term := fun k ↦ (m.choose k : ℝ) * (k.factorial : ℝ) * probStirlingSecond P Y n k
  have hmax1 := Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range (max m n + 1))
    (f := term) (Finset.range_mono (by omega)) fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [term, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
  have hmax2 := Finset.sum_subset (s₁ := Finset.range (n + 1)) (s₂ := Finset.range (max m n + 1))
    (f := term) (Finset.range_mono (by omega)) fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [term, probStirlingSecond_eq_zero_of_lt hY (Nat.lt_of_succ_le hk)]
  exact hmax1.trans hmax2.symm

/-- For $Y = 1$, `probStirlingSecond` specializes to `Nat.stirlingSecond`. -/
@[simp]
theorem probStirlingSecond_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n k : ℕ) :
    probStirlingSecond P (fun _ : Ω ↦ (1 : ℝ)) n k = (n.stirlingSecond k : ℝ) := by
  rw [probStirlingSecond_def,
    show (fun t : ℝ ↦ (mgf (fun _ : Ω ↦ (1 : ℝ)) P t - 1) ^ k / (k.factorial : ℝ)) =
      fun t : ℝ ↦ (Real.exp t - 1) ^ k / (k.factorial : ℝ) from funext fun _ ↦ by simp,
    iteratedDeriv_exp_sub_one_pow_div_factorial_zero]

/-- The probabilistic Bell polynomial $\phi_n^Y(x) = \sum_{k=0}^n {n \brace k}_Y x^k$. -/
noncomputable def probBellPoly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probStirlingSecond P Y n k * x ^ k

/-- Definitional unfolding of `probBellPoly`. -/
theorem probBellPoly_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (n : ℕ) (x : ℝ) :
    probBellPoly P Y n x = ∑ k ∈ Finset.range (n + 1), probStirlingSecond P Y n k * x ^ k := rfl

/-- Degree-zero probabilistic Bell polynomial $\phi_0^Y(x) = 1$. -/
@[simp, grind =]
theorem probBellPoly_zero_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (x : ℝ) : probBellPoly P Y 0 x = 1 := by simp [probBellPoly_def]

/-- Specialization of `probBellPoly` at $Y = 1$ to
$\sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
@[simp]
theorem probBellPoly_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (x : ℝ) :
    probBellPoly P (fun _ : Ω ↦ (1 : ℝ)) n x =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * x ^ k := by simp [probBellPoly_def]

/-- The $n$-th derivative at $0$ of $t \mapsto e^{x(E[e^{tY}] - 1)}$ equals $\phi_n^Y(x)$. -/
theorem iteratedDeriv_exp_mul_mgf_sub_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P))
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (x * (mgf Y P t - 1))) 0 = probBellPoly P Y n x := by
  have hF : AnalyticAt ℝ (fun u : ℝ ↦ Real.exp (x * u)) 0 := by fun_prop
  have hg : AnalyticAt ℝ (fun t : ℝ ↦ mgf Y P t - 1) 0 :=
    (analyticAt_mgf hY).sub analyticAt_const
  rw [iteratedDeriv_comp_zero_of_map_zero hF hg (by simp) n, probBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iteratedDeriv_exp_mul_zero x k, ← probStirlingSecond_def, mul_comm]

/-- Convergent EGF $\sum_{n=0}^{\infty} \phi_n^Y(x) \frac{t^n}{n!} = e^{x(E[e^{tY}] - 1)}$ near
$0$. -/
theorem hasSum_probBellPoly_egf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) (x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ probBellPoly P Y n x * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (x * (mgf Y P t - 1))) := by
  have hF : AnalyticAt ℝ (fun u : ℝ ↦ Real.exp (x * u)) (mgf Y P 0 - 1) := by fun_prop
  have han : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (x * (mgf Y P t - 1))) 0 :=
    AnalyticAt.comp (g := fun u : ℝ ↦ Real.exp (x * u)) (f := fun t : ℝ ↦ mgf Y P t - 1)
      hF ((analyticAt_mgf hY).sub analyticAt_const)
  obtain ⟨r, hr_pos, hr⟩ := exists_hasSum_iteratedDeriv_of_analyticAt han
  exact ⟨r, hr_pos, fun t ht ↦ (hr t ht).congr_fun fun n ↦ by
    rw [iteratedDeriv_exp_mul_mgf_sub_one_zero hY n x]⟩

/-! ### 3. Gamma distribution density, moment-generating function, and derangement moments -/

/-- Equivalence of `ProbabilityTheory.gammaPDFReal α β` for $\alpha, \beta > 0$ with
$\frac{\beta}{\Gamma(\alpha)} e^{-\beta x} (\beta x)^{\alpha - 1}$ on $[0, \infty)$ and $0$ on
$(-\infty, 0)$. -/
theorem gammaPDFReal_eq_paper_density {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    gammaPDFReal α β x =
      if 0 ≤ x then β / Real.Gamma α * Real.exp (-β * x) * (β * x) ^ (α - 1) else 0 := by
  unfold gammaPDFReal; split_ifs with hx
  · rcases hx.eq_or_lt with rfl | hx_pos
    · by_cases hα1 : α = 1
      · subst hα1; simp
      · simp [Real.zero_rpow (sub_ne_zero.mpr hα1)]
    · have hb : β * β ^ (α - 1) = β ^ α := by
        nth_rw 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
      rw [Real.mul_rpow hβ.le hx_pos.le, neg_mul, ← hb]; ring
  · rfl

section GammaLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Any measure space carrying $X \sim \Gamma(\alpha, \beta)$ ($\alpha, \beta > 0$) is a
probability space. -/
theorem isProbabilityMeasure_of_hasLaw_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (gammaMeasure α β) P) : IsProbabilityMeasure P := by
  have := isProbabilityMeasure_gammaMeasure hα hβ; exact hX.isProbabilityMeasure

/-- For $X \sim \Gamma(\alpha, \beta)$ ($\alpha, \beta > 0$), `integrableExpSet X P = Set.Iio β`. -/
theorem integrableExpSet_of_hasLaw_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (gammaMeasure α β) P) : integrableExpSet X P = Set.Iio β := by
  have _ := isProbabilityMeasure_gammaMeasure hα hβ
  have _ := isProbabilityMeasure_of_hasLaw_gammaMeasure hα hβ hX
  have hmgf : mgf X P = mgf id (gammaMeasure α β) := by rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
  rw [integrableExpSet_eq_of_mgf' hmgf ⟨fun h0 ↦ absurd h0 (IsProbabilityMeasure.ne_zero P),
    fun h0 ↦ absurd h0 (IsProbabilityMeasure.ne_zero (gammaMeasure α β))⟩,
    TauCeti.Probability.integrableExpSet_id_gammaMeasure hα hβ]

/-- For $X \sim \Gamma(\alpha, \beta)$ ($\alpha, \beta > 0$),
`0 ∈ interior (integrableExpSet X P)`. -/
theorem mem_interior_integrableExpSet_of_hasLaw_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (gammaMeasure α β) P) : 0 ∈ interior (integrableExpSet X P) := by
  rw [integrableExpSet_of_hasLaw_gammaMeasure hα hβ hX, isOpen_Iio.interior_eq]; exact hβ

/-- MGF $E[e^{tX}] = (1 - t / \beta)^{-\alpha}$ for $X \sim \Gamma(\alpha, \beta)$
($\alpha, \beta > 0$) and $t < \beta$. -/
theorem mgf_of_hasLaw_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (gammaMeasure α β) P) {t : ℝ} (ht : t < β) :
    mgf X P t = (1 - t / β) ^ (-α) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq, TauCeti.Probability.mgf_id_gammaMeasure hα hβ ht]

/-- Raw moments $E[X^n] = \frac{\Gamma(\alpha + n)}{\Gamma(\alpha) \beta^n}$ for
$X \sim \Gamma(\alpha, \beta)$ ($\alpha, \beta > 0$). -/
theorem expect_pow_of_hasLaw_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (gammaMeasure α β) P) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P = Real.Gamma (α + n) / (Real.Gamma α * β ^ n) := by
  simpa using (hX.integral_comp (f := fun x : ℝ ↦ x ^ n) (by fun_prop)).trans
    (TauCeti.Probability.integral_pow_gammaMeasure hα hβ n)

/-- For $X \sim \Gamma(1, 1)$ and $t < 1$,
$E[e^{(X - 1 + p)t}] = \frac{e^{-t}}{1 - t} e^{pt}$. -/
theorem mgf_sub_one_add_of_hasLaw_gammaMeasure_one_one
    (hX : HasLaw X (gammaMeasure 1 1) P) (p : ℝ) {t : ℝ} (ht : t < 1) :
    ∫ ω, Real.exp ((X ω - 1 + p) * t) ∂P = Real.exp (-t) / (1 - t) * Real.exp (p * t) := by
  have heq : (fun ω ↦ Real.exp ((X ω - 1 + p) * t)) =
      fun ω ↦ (Real.exp (-t) * Real.exp (p * t)) * Real.exp (t * X ω) := by
    ext ω; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, ← mgf,
    mgf_of_hasLaw_gammaMeasure zero_lt_one zero_lt_one hX ht, div_one, Real.rpow_neg_one]; ring

/-- For $X \sim \Gamma(1, 1)$ and $|t| < 1$,
$\sum_{n=0}^{\infty} D_n(p) \frac{t^n}{n!} = E[e^{(X - 1 + p)t}]$. -/
theorem hasSum_derangementPoly_of_hasLaw_gammaMeasure_one_one
    (hX : HasLaw X (gammaMeasure 1 1) P) (p : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ derangementPoly n p * (t ^ n / (n.factorial : ℝ)))
      (∫ ω, Real.exp ((X ω - 1 + p) * t) ∂P) := by
  rw [mgf_sub_one_add_of_hasLaw_gammaMeasure_one_one hX p (abs_lt.mp ht).2,
    show Real.exp (-t) / (1 - t) * Real.exp (p * t) =
      Real.exp (p * t) / (1 - t) * Real.exp (-t) by ring]
  exact hasSum_derangementPoly_egf p ht

/-- Shifted Gamma moment identity $E[(X - 1 + p)^n] = D_n(p)$ for $X \sim \Gamma(1, 1)$. -/
theorem expect_sub_one_add_pow_eq_derangementPoly
    (hX : HasLaw X (gammaMeasure 1 1) P) (n : ℕ) (p : ℝ) :
    ∫ ω, (X ω - 1 + p) ^ n ∂P = derangementPoly n p := by
  let Z : Ω → ℝ := fun ω ↦ X ω - 1 + p
  have hZ_int : 0 ∈ interior (integrableExpSet Z P) := by
    rw [show Z = fun ω ↦ 1 * X ω + (p - 1) from funext fun _ ↦ by dsimp only [Z]; ring]
    exact mem_interior_integrableExpSet_affine
      (mem_interior_integrableExpSet_of_hasLaw_gammaMeasure zero_lt_one zero_lt_one hX)
      (by norm_num) (p - 1)
  have hev : mgf Z P =ᶠ[𝓝 0] fun t : ℝ ↦ Real.exp (p * t) / (1 - t) * Real.exp (-t) := by
    filter_upwards [isOpen_Iio.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    change ∫ ω, Real.exp (t * (X ω - 1 + p)) ∂P = _
    rw [show (fun ω ↦ Real.exp (t * (X ω - 1 + p))) = fun ω ↦ Real.exp ((X ω - 1 + p) * t) from
      funext fun _ ↦ by rw [mul_comm],
      mgf_sub_one_add_of_hasLaw_gammaMeasure_one_one hX p ht]; ring
  change (∫ ω, (Z ^ n) ω ∂P) = _
  rw [← iteratedDeriv_mgf_zero hZ_int n, hev.iteratedDeriv_eq n, ← derangementPoly_def]

end GammaLaw

/-! ### 4. Probabilistic derangement polynomials and numbers, explicit formulas, and recurrences -/

/-- The probabilistic derangement polynomial $D_n^Y(x)$, defined as the $n$-th derivative at $0$ of
$\frac{e^{xt}}{1 - t} E[e^{-tY}]$. -/
noncomputable def probDerangementPoly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)) 0

/-- Definitional unfolding of `probDerangementPoly`. -/
theorem probDerangementPoly_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (n : ℕ) (x : ℝ) : probDerangementPoly P Y n x =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)) 0 := rfl

/-- The probabilistic derangement number $D_n^Y = D_n^Y(0)$ associated with $Y$ under $P$. -/
noncomputable def probDerangementNum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n : ℕ) : ℝ := probDerangementPoly P Y n 0

/-- Definitional unfolding of `probDerangementNum`. -/
theorem probDerangementNum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (n : ℕ) : probDerangementNum P Y n = probDerangementPoly P Y n 0 := rfl

/-- Iterated-derivative characterization of `probDerangementNum`. -/
theorem probDerangementNum_eq_iteratedDeriv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n : ℕ) :
    probDerangementNum P Y n = iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - t) * mgf Y P (-t)) 0 := by
  simp [probDerangementNum_def, probDerangementPoly_def]

section ProbDerangement

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Convergent EGF $\sum_{n=0}^{\infty} D_n^Y(x) \frac{t^n}{n!} = \frac{e^{xt}}{1 - t} E[e^{-tY}]$
near $0$. -/
theorem hasSum_probDerangementPoly_egf {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ probDerangementPoly P Y n x * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (x * t) / (1 - t) * mgf Y P (-t)) := by
  have hinv : AnalyticAt ℝ (fun t : ℝ ↦ (1 - t)⁻¹) 0 :=
    (analyticAt_const.sub analyticAt_id).inv (by norm_num)
  have han : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)) 0 := by
    rw [show (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)) =
      (fun t : ℝ ↦ Real.exp (x * t) * mgf Y P (-t)) * fun t ↦ (1 - t)⁻¹ from
      funext fun _ ↦ by dsimp only [Pi.mul_apply]; ring]
    exact (analyticAt_exp_mul_mgf_neg hY x).mul hinv
  exact exists_hasSum_iteratedDeriv_of_analyticAt han

/-- Convergent EGF $\sum_{n=0}^{\infty} D_n^Y \frac{t^n}{n!} = \frac{1}{1 - t} E[e^{-tY}]$ near
$0$. -/
theorem hasSum_probDerangementNum_egf {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ probDerangementNum P Y n * (t ^ n / (n.factorial : ℝ)))
        (1 / (1 - t) * mgf Y P (-t)) := by
  obtain ⟨r, hr_pos, hr⟩ := hasSum_probDerangementPoly_egf hY 0
  exact ⟨r, hr_pos, fun t ht ↦ by simpa [probDerangementNum_def] using hr t ht⟩

/-- Degree-zero probabilistic derangement polynomial $D_0^Y(x) = 1$. -/
@[simp, grind =]
theorem probDerangementPoly_zero_left [IsProbabilityMeasure P] (Y : Ω → ℝ) (x : ℝ) :
    probDerangementPoly P Y 0 x = 1 := by simp [probDerangementPoly_def]

/-- Degree-zero probabilistic derangement number $D_0^Y = 1$. -/
@[simp, grind =]
theorem probDerangementNum_zero [IsProbabilityMeasure P] (Y : Ω → ℝ) :
    probDerangementNum P Y 0 = 1 := by simp [probDerangementNum_def]

/-- For $Y = 1$, `probDerangementPoly` specializes to `derangementPoly`. -/
@[simp]
theorem probDerangementPoly_const_one [IsProbabilityMeasure P] (n : ℕ) (x : ℝ) :
    probDerangementPoly P (fun _ : Ω ↦ (1 : ℝ)) n x = derangementPoly n x := by
  simp [probDerangementPoly_def, derangementPoly_def]

/-- For $Y = 1$, `probDerangementNum` specializes to `numDerangements n`. -/
@[simp]
theorem probDerangementNum_const_one [IsProbabilityMeasure P] (n : ℕ) :
    probDerangementNum P (fun _ : Ω ↦ (1 : ℝ)) n = (numDerangements n : ℝ) := by
  rw [probDerangementNum_def, probDerangementPoly_const_one, derangementPoly_zero_right]

/-- First explicit formula $D_n^Y(x) = n! \sum_{m=0}^n \frac{E[(x - Y)^m]}{m!}$. -/
theorem probDerangementPoly_eq_factorial_mul_sum {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) (x : ℝ) :
    probDerangementPoly P Y n x =
      (n.factorial : ℝ) *
        ∑ m ∈ Finset.range (n + 1), (∫ ω, (x - Y ω) ^ m ∂P) / (m.factorial : ℝ) := by
  have hinv : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t)⁻¹) 0 := by fun_prop (disch := norm_num)
  rw [probDerangementPoly_def, show (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)) =
      fun t : ℝ ↦ (1 - t)⁻¹ * (Real.exp (x * t) * mgf Y P (-t)) from funext fun _ ↦ by ring,
    iteratedDeriv_fun_mul hinv (analyticAt_exp_mul_mgf_neg hY x).contDiffAt,
    ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Finset.mem_range_succ_iff.mp hm
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle]
  rw [iteratedDeriv_inv_one_sub_zero, iteratedDeriv_exp_mul_mgf_neg_zero hY m x,
    Nat.choose_symm hle, choose_mul_factorial_div_eq hle]; ring

/-- Binomial-convolution formula $D_n^Y(x) = \sum_{l=0}^n \binom{n}{l} D_l^Y x^{n - l}$. -/
theorem probDerangementPoly_eq_sum_choose_mul {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) (x : ℝ) :
    probDerangementPoly P Y n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * probDerangementNum P Y l * x ^ (n - l) := by
  have hinv : ContDiffAt ℝ n (fun t : ℝ ↦ 1 / (1 - t)) 0 := by fun_prop (disch := norm_num)
  have hexp_cd : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp (x * t)) 0 := by fun_prop
  rw [probDerangementPoly_def, show (fun t : ℝ ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)) =
      fun t : ℝ ↦ (1 / (1 - t) * mgf Y P (-t)) * Real.exp (x * t) from funext fun _ ↦ by ring,
    iteratedDeriv_fun_mul (hinv.mul (analyticAt_mgf_neg hY).contDiffAt) hexp_cd]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← probDerangementNum_eq_iteratedDeriv, iteratedDeriv_exp_mul_zero x (n - l)]

/-- Explicit factorial-sum formula $D_n^Y = n! \sum_{m=0}^n \frac{(-1)^m E[Y^m]}{m!}$. -/
theorem probDerangementNum_eq_factorial_mul_sum {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) :
    probDerangementNum P Y n =
      (n.factorial : ℝ) *
        ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (∫ ω, Y ω ^ m ∂P) / (m.factorial : ℝ) := by
  rw [probDerangementNum_def, probDerangementPoly_eq_factorial_mul_sum hY n 0]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [show (fun ω ↦ (0 - Y ω) ^ m) = fun ω ↦ (-1 : ℝ) ^ m * Y ω ^ m from
      funext fun ω ↦ by rw [zero_sub, neg_eq_neg_one_mul, mul_pow], integral_const_mul]

/-- First-order recurrence $D_n^Y(x) - n D_{n - 1}^Y(x) = E[(x - Y)^n]$ for $n \ge 1$. -/
theorem probDerangementPoly_sub_mul_pred {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    probDerangementPoly P Y n x - (n : ℝ) * probDerangementPoly P Y (n - 1) x =
      ∫ ω, (x - Y ω) ^ n ∂P := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (x * t) / (1 - t) * mgf Y P (-t)
  have hg_cd : ContDiffAt ℝ n g 0 := by
    have hinv : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t)⁻¹) 0 := by fun_prop (disch := norm_num)
    rw [show g = fun t : ℝ ↦ (Real.exp (x * t) * mgf Y P (-t)) * (1 - t)⁻¹ from
      funext fun _ ↦ by dsimp only [g]; ring]
    exact (analyticAt_exp_mul_mgf_neg hY x).contDiffAt.mul hinv
  have hev : (fun t : ℝ ↦ (1 - t) * g t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ Real.exp (x * t) * mgf Y P (-t) := by
    filter_upwards [isOpen_Iio.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    dsimp only [g]; field_simp [sub_ne_zero.mpr (ne_of_gt ht)]
  have h1t_cd : ContDiffAt ℝ n (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
  have hlhs := hev.iteratedDeriv_eq n
  rw [iteratedDeriv_exp_mul_mgf_neg_zero hY n x, iteratedDeriv_fun_mul h1t_cd hg_cd] at hlhs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ'] at hlhs
  have htail : ∑ i ∈ Finset.range k,
      ((k + 1).choose (i + 2) : ℝ) * iteratedDeriv (i + 2) (fun t : ℝ ↦ 1 - t) 0 *
        iteratedDeriv (k + 1 - (i + 2)) g 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [iteratedDeriv_const_sub (by omega : 0 < i + 2), iteratedDeriv_neg,
      iteratedDeriv_fun_id_zero]; simp
  have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ 1 - t) 0 = -1 := by
    rw [iteratedDeriv_one, deriv_const_sub, deriv_id'']
  rw [htail, zero_add, hd1, Nat.choose_one_right, Nat.choose_zero_right, iteratedDeriv_zero,
    sub_zero, Nat.sub_zero, Nat.add_sub_cancel_right] at hlhs
  push_cast at hlhs ⊢; rw [← probDerangementPoly_def, ← probDerangementPoly_def] at hlhs; linarith

/-- First-order recurrence $D_n^Y - n D_{n - 1}^Y = (-1)^n E[Y^n]$ for $n \ge 1$. -/
theorem probDerangementNum_sub_mul_pred {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {n : ℕ} (hn : 1 ≤ n) :
    probDerangementNum P Y n - (n : ℝ) * probDerangementNum P Y (n - 1) =
      (-1 : ℝ) ^ n * ∫ ω, Y ω ^ n ∂P := by
  rw [probDerangementNum_def, probDerangementNum_def, probDerangementPoly_sub_mul_pred hY hn 0,
    show (fun ω ↦ (0 - Y ω) ^ n) = fun ω ↦ (-1 : ℝ) ^ n * Y ω ^ n from
      funext fun ω ↦ by rw [zero_sub, neg_eq_neg_one_mul, mul_pow], integral_const_mul]

end ProbDerangement

end Papers.arxiv_2401_03986
