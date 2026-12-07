module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v2),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14738.InnovationsCovariance
public import Papers.arxiv_2406_14738.StandardSGDBias

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Diffusion Constant Estimator Unbiasedness, Consistency, and Wiener Witness

This module formalizes unbiasedness and $L^2$ consistency of the quadratic-variation diffusion
constant estimator $\sigma_N$, its $d$-dimensional Euclidean decomposition and trace expectation,
its bridge from the multi-dimensional second-order reference SDE, and the canonical Wiener-space
witness for the zero-drift linear Ornstein–Uhlenbeck motivating example of Jan Albrecht and
Sebastian Reich, *Parameter estimation for partially observed second-order diffusion processes*
(`arXiv:2406.14738v2`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_14738.diffusionEstimator_eq_sum_xiTilde_sq`: decomposition of the 1D
  estimator $\sigma_N$ into the rescaled second-order innovations $\tilde\Xi_n^2$.
* `Papers.arxiv_2406_14738.IsLinearOU.integral_diffusionEstimator`,
  `Papers.arxiv_2406_14738.IsLinearOU.mse_diffusionEstimator_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_diffusionEstimator_L2`: exact unbiasedness
  $\mathbb{E}[\sigma_N] = \sigma$, $O(1/N)$ mean-squared error bound $6\sigma^2/N$, and $L^2$
  consistency as $N \to \infty$ for zero-drift linear Ornstein–Uhlenbeck processes.
* `Papers.arxiv_2406_14738.diffusionEstimator_euclidean_eq_sum`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_diffusionEstimator_euclidean`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_diffusionEstimator_euclidean_div`,
  `Papers.arxiv_2406_14738.IsLinearOU.mse_diffusionEstimator_euclidean_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_diffusionEstimator_euclidean_L2`,
  `Papers.arxiv_2406_14738.isLinearOU_of_isSecondOrderRefProcess_zero`: $d$-dimensional
  coordinate decomposition, trace expectation $d\sigma$, normalized unbiasedness and $L^2$
  consistency of $\sigma_N / d$, and reduction from zero-drift `IsSecondOrderRefProcess`.
* `Papers.arxiv_2406_14738.exists_wiener_motivatingExample_witness`,
  `Papers.arxiv_2406_14738.exists_wiener_secondOrderSDE_witness`: canonical Wiener-space
  witnesses on `stdWienerInfinitePi` driven by `gluedWienerProcess` for `IsLinearOU`,
  `IsSecondOrderSDE`, and `IsSecondOrderRefProcess`.

## Source correspondence

* `draft_v1.tex`, Section 2:
  * Eq. (33) (lines 278–281): `diffusionEstimator_eq_sum_xiTilde_sq`,
    `IsLinearOU.integral_diffusionEstimator`, `IsLinearOU.mse_diffusionEstimator_le`,
    `IsLinearOU.tendsto_diffusionEstimator_L2`, `diffusionEstimator_euclidean_eq_sum`,
    `IsLinearOU.integral_diffusionEstimator_euclidean`,
    `IsLinearOU.integral_diffusionEstimator_euclidean_div`,
    `IsLinearOU.mse_diffusionEstimator_euclidean_le`,
    `IsLinearOU.tendsto_diffusionEstimator_euclidean_L2`.
  * Canonical Section 2 witness realizing Eqs. (9)–(33): `exists_wiener_motivatingExample_witness`.
  * Canonical Section 1 second-order SDE / reference process witness realizing Eqs. (1)–(2):
    `exists_wiener_secondOrderSDE_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators Real

namespace Papers.arxiv_2406_14738

/-! ### Part 1: One-dimensional diffusion estimator unbiasedness and $L^2$ consistency -/

section DiffusionEstimator1D

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Decomposition of the one-dimensional diffusion constant estimator $\sigma_N$ in terms of the
squared rescaled innovations $\tilde\Xi_n^2$:
$\sigma_N = \frac{3\sigma}{2N}\sum_{n=1}^N \tilde\Xi_n^2$. -/
theorem diffusionEstimator_eq_sum_xiTilde_sq (X : ℝ → ℝ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (N : ℕ) :
    diffusionEstimator X τ N =
      (3 / (2 * (N : ℝ))) * σ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (xiTilde X σ τ n) ^ 2 := by
  rw [diffusionEstimator_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [xiTilde_def, Real.norm_eq_abs, sq_abs, mul_pow, one_div_pow,
    Real.sq_sqrt (mul_nonneg hσ.le hτ.le)]
  have := hσ.ne'
  have := hτ.ne'
  field_simp

private lemma memLp_xiTilde_sq_zeroDrift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {n : ℤ} (hn : 1 ≤ n) :
    MemLp (fun ω ↦ (xiTilde (X · ω) σ τ n) ^ 2) 2 P := by
  let μG := gaussianReal 0 ⟨2 / 3, by norm_num⟩
  have hG4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) μG := by
    have h4 := (memLp_id_gaussianReal' (μ := 0) (v := ⟨2 / 3, by norm_num⟩)
      4 ENNReal.ofNat_ne_top).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    refine h4.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat, id_eq]
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
  have hlaw := hOU.hasLaw_xiTilde hB hσ hτ hW hn
  exact (memLp_two_iff_integrable_sq ((by fun_prop : Measurable fun x : ℝ ↦
    x ^ 2).comp_aemeasurable hlaw.aemeasurable).aestronglyMeasurable).mpr
    (hlaw.integrable_comp hG4)

private lemma memLp_diffusionEstimator_zeroDrift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (N : ℕ) :
    MemLp (fun ω ↦ diffusionEstimator (X · ω) τ N) 2 P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [show (fun ω ↦ diffusionEstimator (X · ω) τ N) =
      fun ω ↦ (3 / (2 * (N : ℝ))) * σ *
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (xiTilde (X · ω) σ τ n) ^ 2 from
      funext fun ω ↦ diffusionEstimator_eq_sum_xiTilde_sq (X · ω) hσ hτ N]
  exact (memLp_finsetSum (Finset.Icc (1 : ℤ) (N : ℤ)) fun n hn ↦
    memLp_xiTilde_sq_zeroDrift hB hσ hτ hW hOU (Finset.mem_Icc.mp hn).1).const_mul _

/-- Exact unbiasedness of the diffusion constant estimator $\sigma_N$: for $N \ge 1$ and a
zero-drift linear Ornstein–Uhlenbeck process driven by Brownian motion `B`,
$\mathbb{E}[\sigma_N] = \sigma$. -/
theorem IsLinearOU.integral_diffusionEstimator {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {N : ℕ} (hN : 1 ≤ N) :
    P[fun ω ↦ diffusionEstimator (X · ω) τ N] = σ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  simp_rw [diffusionEstimator_eq_sum_xiTilde_sq _ hσ hτ N]
  rw [integral_const_mul, integral_finsetSum _ fun n hn ↦
    (memLp_xiTilde_zeroDrift hB hσ hτ hW hOU (Finset.mem_Icc.mp hn).1).integrable_sq]
  have hs : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (∫ ω, (xiTilde (X · ω) σ τ n) ^ 2 ∂P) =
      ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (2 / 3 : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hv := hOU.variance_xiTilde hB hσ hτ hW hn1
      rw [variance_eq_integral (memLp_xiTilde_zeroDrift hB hσ hτ hW hOU hn1).aemeasurable,
        hOU.integral_xiTilde hB hσ hτ hW hn1] at hv
      simpa using hv
  rw [hs, Finset.sum_const, Int.card_Icc, show (N : ℤ) + 1 - 1 = (N : ℤ) by ring,
    Int.toNat_natCast, nsmul_eq_mul]
  have hNn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Mean-squared error bound for the diffusion constant estimator $\sigma_N$: for $N \ge 1$ and
a zero-drift linear Ornstein–Uhlenbeck process driven by Brownian motion `B`,
$\mathbb{E}[(\sigma_N - \sigma)^2] \le \frac{6\sigma^2}{N}$. -/
theorem IsLinearOU.mse_diffusionEstimator_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (diffusionEstimator (X · ω) τ N - σ) ^ 2 ∂P ≤ 6 * σ ^ 2 / (N : ℝ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let I : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  let μG := gaussianReal 0 ⟨2 / 3, by norm_num⟩
  let Y (n : ℤ) (ω : Ω) : ℝ := (xiTilde (X · ω) σ τ n) ^ 2 - 2 / 3
  have hYm (n : ℤ) (hn : 1 ≤ n) : MemLp (Y n) 2 P :=
    (memLp_xiTilde_sq_zeroDrift hB hσ hτ hW hOU hn).sub (memLp_const (2 / 3 : ℝ))
  have hY0 (n : ℤ) (hn : 1 ≤ n) : P[Y n] = 0 := by
    have hm := memLp_xiTilde_zeroDrift hB hσ hτ hW hOU hn
    have hv := hOU.variance_xiTilde hB hσ hτ hW hn
    rw [variance_eq_integral hm.aemeasurable, hOU.integral_xiTilde hB hσ hτ hW hn] at hv
    simp only [sub_zero] at hv
    dsimp only [Y]
    rw [MeasureTheory.integral_sub hm.integrable_sq (integrable_const _), hv,
      integral_const, probReal_univ, one_smul, sub_self]
  have hYsq (n : ℤ) (hn : 1 ≤ n) : ∫ ω, (Y n ω) ^ 2 ∂P = 8 / 9 := by
    have hlaw := hOU.hasLaw_xiTilde hB hσ hτ hW hn
    have h4 : ∫ ω, (xiTilde (X · ω) σ τ n) ^ 4 ∂P = 4 / 3 := by
      have h4e : ∫ x : ℝ, (x - 0) ^ 4 ∂μG = 4 / 3 := by
        rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 ⟨2 / 3, by norm_num⟩]
        change 3 * ((2 / 3 : ℝ)) ^ 2 = 4 / 3
        norm_num
      simp only [sub_zero] at h4e
      exact (hlaw.integral_comp
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 4).aestronglyMeasurable).trans h4e
    have hm2 := memLp_xiTilde_sq_zeroDrift hB hσ hτ hW hOU hn
    have h2 : ∫ ω, (xiTilde (X · ω) σ τ n) ^ 2 ∂P = 2 / 3 := by
      have h := hY0 n hn
      dsimp only [Y] at h
      rw [MeasureTheory.integral_sub (hm2.integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul] at h
      linarith
    dsimp only [Y]
    rw [integral_sub_const_sq hm2 (2 / 3 : ℝ),
      show (fun ω ↦ ((xiTilde (X · ω) σ τ n) ^ 2) ^ 2) =
        fun ω ↦ (xiTilde (X · ω) σ τ n) ^ 4 by ext ω; ring,
      h4, h2]
    ring
  have hYc {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : 1 < |m - n|) :
      ∫ ω, Y n ω * Y m ω ∂P = 0 := by
    have hind := (hOU.indepFun_xiTilde_of_one_lt_dist hB hσ hτ hW hn hm hd).comp
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 - 2 / 3)
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 - 2 / 3)
    simpa [Function.comp_def, Y, hY0 n hn] using
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
        hind (hYm n hn).aestronglyMeasurable (hYm m hm).aestronglyMeasurable
  have hYa {n m : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m) : ∫ ω, Y n ω * Y m ω ∂P ≤ 8 / 9 := by
    have hle := integral_mono ((hYm n hn).integrable_mul (hYm m hm))
      (((hYm n hn).integrable_sq.add (hYm m hm).integrable_sq).const_mul (1 / 2 : ℝ))
      fun ω ↦ show Y n ω * Y m ω ≤ (1 / 2 : ℝ) * ((Y n ω) ^ 2 + (Y m ω) ^ 2) by
        nlinarith [sq_nonneg (Y n ω - Y m ω)]
    simp only [Pi.mul_apply, Pi.add_apply] at hle
    rw [integral_const_mul, MeasureTheory.integral_add (hYm n hn).integrable_sq
      (hYm m hm).integrable_sq, hYsq n hn, hYsq m hm] at hle
    linarith
  have hcard : (I.card : ℝ) = (N : ℝ) := by
    dsimp only [I]
    rw [Int.card_Icc, show (N : ℤ) + 1 - 1 = (N : ℤ) by ring, Int.toNat_natCast]
  have hNn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hde (ω : Ω) : (diffusionEstimator (X · ω) τ N - σ) ^ 2 =
      (9 * σ ^ 2 / (4 * (N : ℝ) ^ 2)) * ∑ n ∈ I, ∑ m ∈ I, Y n ω * Y m ω := by
    rw [diffusionEstimator_eq_sum_xiTilde_sq _ hσ hτ N]
    have h1 : ∑ n ∈ I, Y n ω =
        (∑ n ∈ I, (xiTilde (X · ω) σ τ n) ^ 2) - (N : ℝ) * (2 / 3 : ℝ) := by
      dsimp only [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have hsh : (3 / (2 * (N : ℝ))) * σ * ∑ n ∈ I, (xiTilde (X · ω) σ τ n) ^ 2 - σ =
        (3 * σ / (2 * (N : ℝ))) * ∑ n ∈ I, Y n ω := by
      rw [h1]
      field_simp
    have hss : (∑ n ∈ I, Y n ω) ^ 2 = ∑ n ∈ I, ∑ m ∈ I, Y n ω * Y m ω := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hsh, mul_pow, hss]
    field_simp
    ring
  simp_rw [hde]
  rw [integral_const_mul, integral_finsetSum (f := fun n ω ↦ ∑ m ∈ I, Y n ω * Y m ω) I
    fun n hn ↦ integrable_finsetSum I fun m hm ↦
      (hYm n (Finset.mem_Icc.mp hn).1).integrable_mul (hYm m (Finset.mem_Icc.mp hm).1)]
  have hib (n : ℤ) (hn : n ∈ I) : (∫ ω, ∑ m ∈ I, Y n ω * Y m ω ∂P) ≤ (8 / 3 : ℝ) := by
    rw [integral_finsetSum (f := fun m ω ↦ Y n ω * Y m ω) I fun m hm ↦
        (hYm n (Finset.mem_Icc.mp hn).1).integrable_mul (hYm m (Finset.mem_Icc.mp hm).1),
      ← Finset.sum_filter_add_sum_filter_not I (fun m ↦ |m - n| ≤ 1)]
    have hfar : ∑ m ∈ I.filter (fun m ↦ ¬ |m - n| ≤ 1), ∫ ω, Y n ω * Y m ω ∂P = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_filter] at hm
        exact hYc (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm.1).1 (not_le.mp hm.2)
    have hnear : ∑ m ∈ I.filter (fun m ↦ |m - n| ≤ 1), ∫ ω, Y n ω * Y m ω ∂P ≤ (8 / 3 : ℝ) := by
      have ht : ∑ m ∈ I.filter (fun m ↦ |m - n| ≤ 1), ∫ ω, Y n ω * Y m ω ∂P ≤
          ∑ _m ∈ I.filter (fun m ↦ |m - n| ≤ 1), (8 / 9 : ℝ) :=
        Finset.sum_le_sum fun m hm ↦
          hYa (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hsub : I.filter (fun m ↦ |m - n| ≤ 1) ⊆ ({n - 1, n, n + 1} : Finset ℤ) := by
        intro m hm
        have hd := (Finset.mem_filter.mp hm).2
        rw [abs_le] at hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcl : ((I.filter (fun m ↦ |m - n| ≤ 1)).card : ℝ) ≤ 3 := by
        have h2 : ({n - 1, n, n + 1} : Finset ℤ).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        exact_mod_cast (Finset.card_le_card hsub).trans h2
      rw [Finset.sum_const, nsmul_eq_mul] at ht
      nlinarith
    linarith
  have hsl : ∑ n ∈ I, ∫ ω, ∑ m ∈ I, Y n ω * Y m ω ∂P ≤ (N : ℝ) * (8 / 3 : ℝ) :=
    (Finset.sum_le_sum hib).trans (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  calc (9 * σ ^ 2 / (4 * (N : ℝ) ^ 2)) * ∑ n ∈ I, ∫ ω, ∑ m ∈ I, Y n ω * Y m ω ∂P
      ≤ (9 * σ ^ 2 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) * (8 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsl (by positivity)
    _ = 6 * σ ^ 2 / (N : ℝ) := by field_simp; ring

/-- $L^2$ consistency of the diffusion constant estimator $\sigma_N$: as $N \to \infty$,
$\mathbb{E}[(\sigma_N - \sigma)^2] \to 0$. -/
theorem IsLinearOU.tendsto_diffusionEstimator_L2 {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (diffusionEstimator (X · ω) τ N - σ) ^ 2 ∂P) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := 6 * σ ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hOU.mse_diffusionEstimator_le hB hσ hτ hW hN

end DiffusionEstimator1D

/-! ### Part 2: Multi-dimensional Euclidean decomposition and trace expectation -/

section DiffusionEstimatorEuclidean

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Coordinate decomposition of the $d$-dimensional Euclidean diffusion estimator:
$\sigma_N(X) = \sum_{i=1}^d \sigma_N(X_i)$. -/
theorem diffusionEstimator_euclidean_eq_sum {d : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (N : ℕ) :
    diffusionEstimator X τ N = ∑ i : Fin d, diffusionEstimator (fun t ↦ X t i) τ N := by
  have hcomp (n : ℤ) (i : Fin d) :
      (velHalfApprox X τ n - velHalfApprox X τ (n - 1)) i =
        velHalfApprox (fun t ↦ X t i) τ n - velHalfApprox (fun t ↦ X t i) τ (n - 1) := by
    simp only [velHalfApprox_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [diffusionEstimator_def, EuclideanSpace.norm_sq_eq]
  simp_rw [hcomp]
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Trace expectation of the $d$-dimensional diffusion estimator: given coordinate-wise zero-drift
linear OU components `(W i, X · · i, U i)` driven by Brownian motions `B : Fin d → ℝ≥0 → Ω → ℝ`,
$\mathbb{E}[\sigma_N(X)] = d\sigma$. -/
theorem IsLinearOU.integral_diffusionEstimator_euclidean {P : Measure Ω} {d : ℕ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W U : Fin d → ℝ → Ω → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i r ω, W i r ω = B i r.toNNReal ω)
    (hOU : ∀ i, IsLinearOU 0 σ (W i) (fun t ω ↦ X t ω i) (U i))
    {N : ℕ} (hN : 1 ≤ N) :
    P[fun ω ↦ diffusionEstimator (X · ω) τ N] = (d : ℝ) * σ := by
  simp_rw [diffusionEstimator_euclidean_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    have := ((hB i).hasLaw_eval 0).isProbabilityMeasure
    exact (memLp_diffusionEstimator_zeroDrift (hB i) hσ hτ (hW i) (hOU i) N).integrable
      one_le_two]
  have hterm (i : Fin d) :
      P[fun ω ↦ diffusionEstimator (fun t ↦ X t ω i) τ N] = σ :=
    (hOU i).integral_diffusionEstimator (hB i) hσ hτ (hW i) hN
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Dividing the $d$-dimensional diffusion estimator by $d \ge 1$ yields an unbiased estimator of
$\sigma$: $\mathbb{E}[\sigma_N(X) / d] = \sigma$. -/
theorem IsLinearOU.integral_diffusionEstimator_euclidean_div {P : Measure Ω} {d : ℕ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W U : Fin d → ℝ → Ω → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i r ω, W i r ω = B i r.toNNReal ω)
    (hOU : ∀ i, IsLinearOU 0 σ (W i) (fun t ω ↦ X t ω i) (U i))
    {N : ℕ} (hN : 1 ≤ N) (hd : 0 < d) :
    P[fun ω ↦ diffusionEstimator (X · ω) τ N / (d : ℝ)] = σ := by
  rw [integral_div, IsLinearOU.integral_diffusionEstimator_euclidean hB hσ hτ hW hOU hN,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Mean-squared error bound for the dimension-normalized estimator $\sigma_N(X) / d$ in
$\mathbb{R}^d$ ($d \ge 1$): $\mathbb{E}[(\sigma_N(X)/d - \sigma)^2] \le \frac{6\sigma^2}{N}$. -/
theorem IsLinearOU.mse_diffusionEstimator_euclidean_le {P : Measure Ω} {d : ℕ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W U : Fin d → ℝ → Ω → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i r ω, W i r ω = B i r.toNNReal ω)
    (hOU : ∀ i, IsLinearOU 0 σ (W i) (fun t ω ↦ X t ω i) (U i))
    {N : ℕ} (hN : 1 ≤ N) (hd : 0 < d) :
    ∫ ω, (diffusionEstimator (X · ω) τ N / (d : ℝ) - σ) ^ 2 ∂P ≤ 6 * σ ^ 2 / (N : ℝ) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have := ((hB i₀).hasLaw_eval 0).isProbabilityMeasure
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let Z (i : Fin d) (ω : Ω) : ℝ := diffusionEstimator (fun t ↦ X t ω i) τ N - σ
  have hZm (i : Fin d) : MemLp (Z i) 2 P :=
    (memLp_diffusionEstimator_zeroDrift (hB i) hσ hτ (hW i) (hOU i) N).sub (memLp_const σ)
  have hL_mem : MemLp (fun ω ↦ diffusionEstimator (X · ω) τ N / (d : ℝ) - σ) 2 P := by
    have hdecomp : (fun ω ↦ diffusionEstimator (X · ω) τ N / (d : ℝ) - σ) =
        fun ω ↦ (1 / (d : ℝ)) * ∑ i : Fin d, Z i ω := by
      ext ω
      rw [diffusionEstimator_euclidean_eq_sum]
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    rw [hdecomp]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hZm i).const_mul _
  have hpt (ω : Ω) :
      (diffusionEstimator (X · ω) τ N / (d : ℝ) - σ) ^ 2 ≤
        (1 / (d : ℝ)) * ∑ i : Fin d, (Z i ω) ^ 2 := by
    have heq : diffusionEstimator (X · ω) τ N / (d : ℝ) - σ =
        (∑ i : Fin d, Z i ω) / (d : ℝ) := by
      rw [diffusionEstimator_euclidean_eq_sum]
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ Z i ω)
    rw [Finset.card_fin] at hcs
    rw [heq, div_pow]
    calc (∑ i : Fin d, Z i ω) ^ 2 / (d : ℝ) ^ 2
        ≤ ((d : ℝ) * ∑ i : Fin d, (Z i ω) ^ 2) / (d : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = (1 / (d : ℝ)) * ∑ i : Fin d, (Z i ω) ^ 2 := by field_simp
  have hR_int : Integrable (fun ω ↦ (1 / (d : ℝ)) * ∑ i : Fin d, (Z i ω) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hZm i).integrable_sq).const_mul _
  refine (integral_mono hL_mem.integrable_sq hR_int hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hZm i).integrable_sq]
  have hterm (i : Fin d) : ∫ ω, (Z i ω) ^ 2 ∂P ≤ 6 * σ ^ 2 / (N : ℝ) :=
    (hOU i).mse_diffusionEstimator_le (hB i) hσ hτ (hW i) hN
  calc (1 / (d : ℝ)) * ∑ i : Fin d, ∫ ω, (Z i ω) ^ 2 ∂P
      ≤ (1 / (d : ℝ)) * ∑ _i : Fin d, (6 * σ ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = 6 * σ ^ 2 / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp

/-- $L^2$ consistency of the dimension-normalized diffusion estimator $\sigma_N(X) / d$ in
$\mathbb{R}^d$ ($d \ge 1$): $\mathbb{E}[(\sigma_N(X)/d - \sigma)^2] \to 0$ as $N \to \infty$. -/
theorem IsLinearOU.tendsto_diffusionEstimator_euclidean_L2 {P : Measure Ω} {d : ℕ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W U : Fin d → ℝ → Ω → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i r ω, W i r ω = B i r.toNNReal ω)
    (hOU : ∀ i, IsLinearOU 0 σ (W i) (fun t ω ↦ X t ω i) (U i)) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (diffusionEstimator (X · ω) τ N / (d : ℝ) - σ) ^ 2 ∂P)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := 6 * σ ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact IsLinearOU.mse_diffusionEstimator_euclidean_le hB hσ hτ hW hOU hN hd

/-- Coordinate-wise reduction from a zero-drift multi-dimensional reference process
`IsSecondOrderRefProcess (fun _ _ ↦ 0) σ W X U` with continuous velocity paths to `IsLinearOU 0`
along every coordinate `i : Fin d`. -/
theorem isLinearOU_of_isSecondOrderRefProcess_zero {d : ℕ} {σ : ℝ}
    {W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hRef : IsSecondOrderRefProcess (fun _ _ ↦ 0) σ W X U)
    (hUc : ∀ ω, Continuous (U · ω)) (i : Fin d) :
    IsLinearOU 0 σ (fun r ω ↦ W r ω i) (fun t ω ↦ X t ω i) (fun t ω ↦ U t ω i) := by
  rw [isLinearOU_def]
  rw [isSecondOrderRefProcess_def] at hRef
  intro ω s t hs hst
  obtain ⟨hX, hU⟩ := hRef ω s t hs hst
  refine ⟨?_, ?_⟩
  · have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hX
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      ((hUc ω).intervalIntegrable (μ := volume) s t)
    simpa [map_sub] using hproj.trans hcomm.symm
  · have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hU
    simp only [intervalIntegral.integral_zero, zero_add, map_sub, map_smul, smul_eq_mul]
      at hproj
    simpa [neg_zero, zero_mul] using hproj

end DiffusionEstimatorEuclidean

/-! ### Part 3: Canonical Wiener-space witness for the motivating OU example -/

section WienerWitness

/-- Canonical Wiener-space witness on `stdWienerInfinitePi` driven by `gluedWienerProcess`:
the explicit zero-drift linear Ornstein–Uhlenbeck process `(W, X, U)` solves `IsLinearOU 0 σ`
and simultaneously realizes $\tilde\Xi_1 \sim \mathcal{N}(0, 2/3)$, the systematic bias
$\tau\sigma / 2$ of standard SGD, zero expected `discreteInnovSum` at $\theta \equiv 0$, zero
bias of `shiftedSGDStepOU`, and unbiasedness and $O(1/N)$ MSE of $\sigma_N$. -/
theorem exists_wiener_motivatingExample_witness {σ τ c₁ c₂ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (W X U : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ),
        IsLinearOU 0 σ W X U ∧
        HasLaw (fun ω ↦ xiTilde (X · ω) σ τ 1) (gaussianReal 0 ⟨2 / 3, by norm_num⟩)
          stdWienerInfinitePi ∧
        (1 / 2 : ℝ) *
            ∫ ω, (velHalfApprox (X · ω) τ 1 + velHalfApprox (X · ω) τ 0) *
              (velHalfApprox (X · ω) τ 1 - velHalfApprox (X · ω) τ 0) ∂stdWienerInfinitePi =
          τ * σ / 2 ∧
        stdWienerInfinitePi[fun ω ↦ discreteInnovSum (X · ω) (fun _ ↦ 0) τ N] = 0 ∧
        stdWienerInfinitePi[fun ω ↦ shiftedSGDStepOU (X · ω) τ c₁ c₂ 1 0] = 0 ∧
        stdWienerInfinitePi[fun ω ↦ diffusionEstimator (X · ω) τ N] = σ ∧
        ∫ ω, (diffusionEstimator (X · ω) τ N - σ) ^ 2 ∂stdWienerInfinitePi ≤
          6 * σ ^ 2 / (N : ℝ) := by
  let B := gluedWienerProcess
  let P := stdWienerInfinitePi
  have hB : IsBrownianReal B P := isBrownianReal_gluedWienerProcess
  let W : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ B r.toNNReal ω
  let X := zeroDriftPos (fun _ ↦ 0) (fun _ ↦ 0) σ W
  let U := zeroDriftVel (fun _ ↦ 0) σ W
  have hOU : IsLinearOU 0 σ W X U := isLinearOU_zeroDrift (fun _ ↦ 0) (fun _ ↦ 0) σ fun ω ↦
    (continuous_gluedWienerProcess ω).comp continuous_real_toNNReal
  have hU0_eq : U 0 = (0 : (ℕ → C(unitInterval, ℝ)) → ℝ) := by
    ext ω
    simp [U, zeroDriftVel_def, W]
  have hU0_mem : MemLp (U 0) 2 P := by
    rw [hU0_eq]
    exact memLp_const (0 : ℝ)
  have hU0_ind : IndepFun (U 0) (fun ω t ↦ B t ω) P := by
    rw [hU0_eq]
    exact ProbabilityTheory.indepFun_const_left (0 : ℝ) (fun ω (t : ℝ≥0) ↦ B t ω)
  have hU0_ind_sub : IndepFun (U 0) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω) P := by
    rw [hU0_eq]
    exact ProbabilityTheory.indepFun_const_left (0 : ℝ) (fun ω (t : ℝ≥0) ↦ B t ω - B 0 ω)
  refine ⟨inferInstance, W, X, U, hOU,
    hOU.hasLaw_xiTilde hB hσ hτ (fun _ _ ↦ rfl) le_rfl,
    hOU.velHalfApprox_sq_sub_expectation hB hσ.le hτ (fun _ _ ↦ rfl) hU0_mem hU0_ind_sub le_rfl,
    hOU.discreteInnovSum_zero_integral hB hτ (fun _ _ ↦ rfl) hN,
    hOU.integral_shiftedSGDStepOU_at_zero hB hσ hτ (fun _ _ ↦ rfl) hU0_mem hU0_ind c₁ c₂ le_rfl,
    hOU.integral_diffusionEstimator hB hσ hτ (fun _ _ ↦ rfl) hN,
    hOU.mse_diffusionEstimator_le hB hσ hτ (fun _ _ ↦ rfl) hN⟩

/-- Canonical Wiener-space witness on `stdWienerInfinitePi` driven by `gluedWienerProcess`:
lifting the 1D Ornstein–Uhlenbeck process `(W1, X1, U1)` to `EuclideanSpace ℝ (Fin 1)`
simultaneously inhabits both `IsSecondOrderSDE` and `IsSecondOrderRefProcess` for any
parameters $\theta_\ast, \sigma \in \mathbb{R}$. -/
theorem exists_wiener_secondOrderSDE_witness {θ_star σ : ℝ} :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (W X U : ℝ → (ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 1)),
        IsSecondOrderSDE (d := 1) (d_θ := 1) (fun _ _ ↦ 0)
          (fun _ u ↦ Matrix.of fun _ _ ↦ -(u.ofLp 0)) (WithLp.toLp 2 ![θ_star]) σ W X U ∧
        IsSecondOrderRefProcess (d := 1)
          (fun _ u ↦ WithLp.toLp 2 ![-θ_star * u.ofLp 0]) σ W X U := by
  let B := gluedWienerProcess
  let W1 : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ B r.toNNReal ω
  let U1 := ouVel θ_star σ 0 B
  let X1 := ouPos θ_star σ 0 0 B
  have hBc : ∀ ω, Continuous (B · ω) := continuous_gluedWienerProcess
  have hOU : IsLinearOU θ_star σ W1 X1 U1 :=
    isLinearOU_ouProcess θ_star σ 0 0 hBc
  have hU1c : ∀ ω, Continuous (U1 · ω) := fun ω ↦ continuous_ouVel θ_star σ 0 (hBc ω)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (WithLp.toLp 2 ![(1 : ℝ)])
  have he_apply : ∀ c : ℝ, e c = WithLp.toLp 2 ![c] := fun c ↦ by
    ext i
    fin_cases i
    simp [e]
  have hSDE : IsSecondOrderSDE (d := 1) (d_θ := 1) (fun _ _ ↦ 0)
      (fun _ u ↦ Matrix.of fun _ _ ↦ -(u.ofLp 0))
      (WithLp.toLp 2 ![θ_star]) σ (fun r ω ↦ WithLp.toLp 2 ![W1 r ω])
      (fun r ω ↦ WithLp.toLp 2 ![X1 r ω]) (fun r ω ↦ WithLp.toLp 2 ![U1 r ω]) := by
    rw [isSecondOrderSDE_def]
    intro ω s t hs hst
    obtain ⟨hX, hU⟩ := (isLinearOU_def _ _ _ _ _).mp hOU ω s t hs hst
    have hintU1 : IntervalIntegrable (U1 · ω) volume s t :=
      (hU1c ω).intervalIntegrable s t
    have hint_neg : IntervalIntegrable (fun r ↦ -θ_star * U1 r ω) volume s t :=
      (continuous_const.mul (hU1c ω)).intervalIntegrable s t
    have hX_vec : WithLp.toLp 2 ![X1 t ω] - WithLp.toLp 2 ![X1 s ω] =
        ∫ r in s..t, WithLp.toLp 2 ![U1 r ω] := by
      have h1 : e (X1 t ω - X1 s ω) = e (∫ r in s..t, U1 r ω) := congrArg e hX
      rw [map_sub, ← e.intervalIntegral_comp_comm hintU1] at h1
      simpa [he_apply] using h1
    have hU_vec : WithLp.toLp 2 ![U1 t ω] - WithLp.toLp 2 ![U1 s ω] =
        (∫ r in s..t, (0 : EuclideanSpace ℝ (Fin 1))) +
          (∫ r in s..t, Matrix.toEuclideanLin
            (Matrix.of fun (_ _ : Fin 1) ↦
              -((WithLp.toLp 2 ![U1 r ω] : EuclideanSpace ℝ (Fin 1)).ofLp 0))
            (WithLp.toLp 2 ![θ_star])) +
          Real.sqrt σ • (WithLp.toLp 2 ![W1 t ω] - WithLp.toLp 2 ![W1 s ω]) := by
      rw [← intervalIntegral.integral_const_mul, ← smul_eq_mul (a := Real.sqrt σ)] at hU
      have h1 : e (U1 t ω - U1 s ω) =
          e ((∫ r in s..t, -θ_star * U1 r ω) + Real.sqrt σ • (W1 t ω - W1 s ω)) :=
        congrArg e hU
      rw [map_sub, map_add, map_smul, map_sub, ← e.intervalIntegral_comp_comm hint_neg] at h1
      have hintF_eq : (∫ r in s..t, e (-θ_star * U1 r ω)) =
          ∫ r in s..t, Matrix.toEuclideanLin
            (Matrix.of fun (_ _ : Fin 1) ↦
              -((WithLp.toLp 2 ![U1 r ω] : EuclideanSpace ℝ (Fin 1)).ofLp 0))
            (WithLp.toLp 2 ![θ_star]) := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [he_apply]
        ext i
        fin_cases i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hintF_eq] at h1
      simpa [he_apply, intervalIntegral.integral_zero, zero_add] using h1
    exact ⟨hX_vec, hU_vec⟩
  refine ⟨inferInstance, fun r ω ↦ WithLp.toLp 2 ![W1 r ω],
    fun r ω ↦ WithLp.toLp 2 ![X1 r ω], fun r ω ↦ WithLp.toLp 2 ![U1 r ω], hSDE, ?_⟩
  rw [isSecondOrderRefProcess_def]
  intro ω s t hs hst
  obtain ⟨hX, hU⟩ := (isSecondOrderSDE_def _ _ _ _ _ _ _).mp hSDE ω s t hs hst
  refine ⟨hX, ?_⟩
  have heq : (∫ r in s..t, (WithLp.toLp 2 ![-θ_star * (WithLp.toLp 2 ![U1 r ω] :
      EuclideanSpace ℝ (Fin 1)).ofLp 0] : EuclideanSpace ℝ (Fin 1))) =
      ∫ r in s..t, Matrix.toEuclideanLin
        (Matrix.of fun (_ _ : Fin 1) ↦
          -((WithLp.toLp 2 ![U1 r ω] : EuclideanSpace ℝ (Fin 1)).ofLp 0))
        (WithLp.toLp 2 ![θ_star]) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    ext i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [intervalIntegral.integral_zero, zero_add] at hU
  rw [hU, heq]

end WienerWitness

end Papers.arxiv_2406_14738
