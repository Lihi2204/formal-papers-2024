module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2406_19510.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Weighted Sampling Asymptotics and Weighted Dirichlet Form on ℝ

Formalization of the weighted averaging Laplacian asymptotic and the weighted Dirichlet form
integration-by-parts identity from Section 5 ("Gaussian and exponential sampling on ℝ") of
Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`).

## Main declarations

- **Weighted averaging asymptotic**: `tendsto_weighted_intervalAverage_div_sq`,
  `isLittleO_weighted_intervalAverage`, `tendsto_weighted_intervalAverage_div_sq_at`,
  `isLittleO_weighted_intervalAverage_at`, `averagingLaplacianSet_withDensity_ball_zero_eq`,
  `tendsto_averagingLaplacianSet_withDensity_div_sq`, `tendsto_weighted_intervalAverage_exp_id`.
- **Weighted Dirichlet form**: `weightedDirichletEnergy`, `weightedDirichletEnergy_def`,
  `weightedDirichletEnergy_apply`, `weightedDirichletEnergy_const`,
  `weightedDirichletEnergy_nonneg`, `weightedDirichletEnergy_eq_neg_integral`,
  `weightedDirichletEnergy_eq_neg_integral_of_integrable`,
  `weightedDirichletEnergy_eq_neg_integral_of_hasCompactSupport`,
  `exists_weightedDirichletEnergy_pos_eq_neg_integral`.

## Source correspondence

- `\label{eq-aver-Lp}` (L857–860): `isLittleO_weighted_intervalAverage`,
  `tendsto_weighted_intervalAverage_div_sq`, `tendsto_averagingLaplacianSet_withDensity_div_sq`.
- `\label{eq-weak-Lp}` (L874–877): `weightedDirichletEnergy`,
  `weightedDirichletEnergy_eq_neg_integral`,
  `weightedDirichletEnergy_eq_neg_integral_of_integrable`,
  `weightedDirichletEnergy_eq_neg_integral_of_hasCompactSupport`.

## Formalization Notes

- Displayed identities `\eqref{eq-aver-Lp}` and `\eqref{eq-weak-Lp}` hold as stated. Note that
  L873 states that `\eqref{eq-Delta-g}` (`-2 (g'/g) f' - f''`) is associated to
  `\eqref{eq-weak-Lp}`, whereas the integrand in `\eqref{eq-weak-Lp}` omits the factor `2` on the
  drift term (`-((g'/g) f' + f'')`), which is symmetric in `L²(g dx)` rather than `L²(g² dx)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Weighted Averaging Asymptotic (5.1) -/

section WeightedAveraging

open Asymptotics Filter MeasureTheory Set Topology

private lemma sub_zero_isLittleO_one {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ)) :
    (fun x ↦ g x - g 0) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
  have hnhds : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hcont : ContinuousAt g 0 := hg.continuousOn.continuousAt hnhds
  exact (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hcont)

private lemma taylor_order1_isLittleO {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ)) :
    (fun x ↦ g x - (g 0 + deriv g 0 * x)) =o[𝓝 0] (fun x ↦ x) := by
  have hmem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hnhds : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hnw : 𝓝[Icc (-δ) δ] (0 : ℝ) = 𝓝 0 := nhdsWithin_eq_nhds.mpr hnhds
  have htay := taylor_isLittleO (convex_Icc (-δ) δ) hmem hg
  rw [hnw] at htay
  refine htay.congr (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, sub_zero, pow_one, one_mul,
      iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
    ring
  · simp

private lemma taylor_order2_isLittleO {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    (fun x ↦ f x - (f 0 + deriv f 0 * x + (1 / 2 : ℝ) * deriv (deriv f) 0 * x ^ 2)) =o[𝓝 0]
      (fun x ↦ x ^ 2) := by
  have hmem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hnhds : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have huniq : UniqueDiffOn ℝ (Icc (-δ) δ) := uniqueDiffOn_Icc (by linarith)
  have hnw : 𝓝[Icc (-δ) δ] (0 : ℝ) = 𝓝 0 := nhdsWithin_eq_nhds.mpr hnhds
  have hf_at : ContDiffAt ℝ 2 f 0 := hf.contDiffAt hnhds
  have hd2 : iteratedDerivWithin 2 f (Icc (-δ) δ) 0 = deriv (deriv f) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hf_at hmem, iteratedDeriv_succ,
      iteratedDeriv_one]
  have htay := taylor_isLittleO (convex_Icc (-δ) δ) hmem hf
  rw [hnw] at htay
  refine htay.congr (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, sub_zero, pow_one, one_mul,
      iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds, hd2]
    norm_num [Nat.factorial_two]; ring
  · simp

private lemma weighted_product_remainder_isLittleO {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ)) (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    (fun x ↦ (f x - f 0) * g x - (deriv f 0 * g 0) * x -
      ((1 / 2 : ℝ) * deriv (deriv f) 0 * g 0 + deriv g 0 * deriv f 0) * x ^ 2) =o[𝓝 0]
      (fun x ↦ x ^ 2) := by
  have hnhds : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hrf := taylor_order2_isLittleO hδ hf
  have hrg := taylor_order1_isLittleO hδ hg
  have hrg0 := sub_zero_isLittleO_one hδ hg
  have hg_cont : ContinuousAt g 0 := hg.continuousOn.continuousAt hnhds
  have h1 : (fun x ↦ deriv f 0 * (x * (g x - (g 0 + deriv g 0 * x)))) =o[𝓝 0] (fun x ↦ x ^ 2) := by
    have hmul := (isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).mul_isLittleO hrg
    simpa [sq] using hmul.const_mul_left (deriv f 0)
  have h2 : (fun x ↦ ((1 / 2 : ℝ) * deriv (deriv f) 0) * (x ^ 2 * (g x - g 0))) =o[𝓝 0]
      (fun x ↦ x ^ 2) := by
    have hmul := (isBigO_refl (fun x : ℝ ↦ x ^ 2) (𝓝 0)).mul_isLittleO hrg0
    simpa using hmul.const_mul_left ((1 / 2 : ℝ) * deriv (deriv f) 0)
  have h3 : (fun x ↦
      (f x - (f 0 + deriv f 0 * x + (1 / 2 : ℝ) * deriv (deriv f) 0 * x ^ 2)) * g x) =o[𝓝 0]
      (fun x ↦ x ^ 2) := by
    simpa using hrf.mul_isBigO (hg_cont.tendsto.isBigO_one ℝ)
  refine ((h1.add h2).add h3).congr_left fun x ↦ ?_
  ring

private lemma intervalIntegral_isLittleO_pow_succ {R : ℝ → ℝ} {k : ℕ}
    (hR : R =o[𝓝 0] (fun x ↦ x ^ k)) :
    (fun ε ↦ ∫ x in -ε..ε, R x) =o[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ (k + 1)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (isLittleO_iff.mp hR (half_pos hc))
  have hmem : Ioo (0 : ℝ) r ∈ nhdsWithin 0 (Ioi 0) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hr0)
  filter_upwards [hmem] with ε hε
  rcases hε with ⟨hε0, hεr⟩
  have hbound : ∀ x ∈ uIoc (-ε) ε, ‖R x‖ ≤ (c / 2) * ε ^ k := fun x hx ↦ by
    rw [uIoc_of_le (by linarith)] at hx
    have habs : |x| ≤ ε := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact lt_of_le_of_lt habs hεr
    have hrx : ‖R x‖ ≤ (c / 2) * ‖x ^ k‖ := hr hx_ball
    rw [norm_pow, Real.norm_eq_abs] at hrx
    exact hrx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) habs k)
      (by positivity))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs_diff : |ε - -ε| = 2 * ε := by rw [abs_of_nonneg (by linarith)]; ring
  rw [habs_diff] at hint
  rw [norm_pow, Real.norm_of_nonneg hε0.le]
  calc ‖∫ x in -ε..ε, R x‖
      ≤ (c / 2) * ε ^ k * (2 * ε) := hint
    _ = c * ε ^ (k + 1) := by rw [pow_succ]; ring

private lemma tendsto_weighted_num_div_cube {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ)) (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    Tendsto (fun ε ↦ ε⁻¹ ^ 3 * ∫ x in -ε..ε, (f x - f 0) * g x)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 / 3 : ℝ) * (deriv (deriv f) 0 * g 0 + 2 * deriv g 0 * deriv f 0))) := by
  let c₁ : ℝ := deriv f 0 * g 0
  let c₂ : ℝ := (1 / 2 : ℝ) * deriv (deriv f) 0 * g 0 + deriv g 0 * deriv f 0
  let R : ℝ → ℝ := fun x ↦ (f x - f 0) * g x - c₁ * x - c₂ * x ^ 2
  have hRo : (fun ε ↦ ∫ x in -ε..ε, R x) =o[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 3) :=
    intervalIntegral_isLittleO_pow_succ (k := 2) (weighted_product_remainder_isLittleO hδ hg hf)
  have hR_lim : Tendsto (fun ε ↦ (∫ x in -ε..ε, R x) / ε ^ 3)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    hRo.tendsto_div_nhds_zero
  have hlim : Tendsto (fun ε ↦
      (1 / 3 : ℝ) * (deriv (deriv f) 0 * g 0 + 2 * deriv g 0 * deriv f 0) +
        (∫ x in -ε..ε, R x) / ε ^ 3)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 / 3 : ℝ) * (deriv (deriv f) 0 * g 0 + 2 * deriv g 0 * deriv f 0) + 0)) :=
    tendsto_const_nhds.add hR_lim
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
  filter_upwards [hmem] with ε hε
  rcases hε with ⟨hε0, hεδ⟩
  have hsub : uIcc (-ε) ε ⊆ Icc (-δ) δ := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) hεδ.le
  have hcont_fg : ContinuousOn (fun x ↦ (f x - f 0) * g x) (uIcc (-ε) ε) :=
    ((hf.continuousOn.sub continuousOn_const).mul hg.continuousOn).mono hsub
  have hint_fg : IntervalIntegrable (fun x ↦ (f x - f 0) * g x) volume (-ε) ε :=
    hcont_fg.intervalIntegrable
  have hint_1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume (-ε) ε :=
    ((continuous_const.mul continuous_id).continuousOn).intervalIntegrable
  have hint_2 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume (-ε) ε :=
    ((continuous_const.mul (continuous_pow 2)).continuousOn).intervalIntegrable
  have hint_R : IntervalIntegrable R volume (-ε) ε := (hint_fg.sub hint_1).sub hint_2
  have hsplit : ∫ x in -ε..ε, (f x - f 0) * g x =
      (∫ x in -ε..ε, c₁ * x) + (∫ x in -ε..ε, c₂ * x ^ 2) + ∫ x in -ε..ε, R x := by
    have hfun : (fun x ↦ (f x - f 0) * g x) = fun x ↦ c₁ * x + c₂ * x ^ 2 + R x := by
      funext x; simp only [R]; ring
    rw [hfun, intervalIntegral.integral_add (hint_1.add hint_2) hint_R,
      intervalIntegral.integral_add hint_1 hint_2]
  have hid0 : ∫ x in -ε..ε, c₁ * x = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hsq : ∫ x in -ε..ε, c₂ * x ^ 2 = c₂ * (2 * ε ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  rw [hsplit, hid0, zero_add, hsq]
  have hε_ne : ε ≠ 0 := hε0.ne'
  simp only [c₂]
  field_simp [hε_ne]

private lemma tendsto_weighted_den_div {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ)) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ x in -ε..ε, g x) (nhdsWithin 0 (Ioi 0)) (𝓝 (2 * g 0)) := by
  let R : ℝ → ℝ := fun x ↦ g x - g 0
  have hRo : (fun ε ↦ ∫ x in -ε..ε, R x) =o[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 1) :=
    intervalIntegral_isLittleO_pow_succ (k := 0) (sub_zero_isLittleO_one hδ hg)
  have hR_lim : Tendsto (fun ε ↦ (∫ x in -ε..ε, R x) / ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa [pow_one] using hRo.tendsto_div_nhds_zero
  have hlim : Tendsto (fun ε ↦ 2 * g 0 + (∫ x in -ε..ε, R x) / ε)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (2 * g 0 + 0)) := tendsto_const_nhds.add hR_lim
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
  filter_upwards [hmem] with ε hε
  rcases hε with ⟨hε0, hεδ⟩
  have hsub : uIcc (-ε) ε ⊆ Icc (-δ) δ := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) hεδ.le
  have hint_g : IntervalIntegrable g volume (-ε) ε :=
    (hg.continuousOn.mono hsub).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ g 0) volume (-ε) ε := intervalIntegrable_const
  have hint_R : IntervalIntegrable R volume (-ε) ε := hint_g.sub hint_c
  have hsplit : ∫ x in -ε..ε, g x = (∫ _ in -ε..ε, g 0) + ∫ x in -ε..ε, R x := by
    have hfun : g = fun x ↦ g 0 + R x := by funext x; simp only [R]; ring
    nth_rw 1 [hfun]
    exact intervalIntegral.integral_add hint_c hint_R
  rw [hsplit, intervalIntegral.integral_const, smul_eq_mul]
  have hε_ne : ε ≠ 0 := hε0.ne'
  field_simp [hε_ne]
  ring

/-- Normalized weighted averaging asymptotic: for `g` of class `C¹` and `f` of class `C²` on
`[-δ, δ]` (`δ > 0`) with `g 0 ≠ 0`,
`ε⁻² * ((∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0)` tends to
`(1 / 6) * (f''(0) + 2 * (g'(0) / g(0)) * f'(0))` as `ε → 0⁺`. -/
theorem tendsto_weighted_intervalAverage_div_sq {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg₀ : g 0 ≠ 0) (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ))
    (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    Tendsto
      (fun ε ↦ ε⁻¹ ^ 2 * ((∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 / 6 : ℝ) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0))) := by
  have hnum := tendsto_weighted_num_div_cube hδ hg hf
  have hden := tendsto_weighted_den_div hδ hg
  have hden_ne : 2 * g 0 ≠ 0 := mul_ne_zero two_ne_zero hg₀
  have hdiv : Tendsto
      (fun ε ↦ (ε⁻¹ ^ 3 * ∫ x in -ε..ε, (f x - f 0) * g x) / (ε⁻¹ * ∫ x in -ε..ε, g x))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (((1 / 3 : ℝ) * (deriv (deriv f) 0 * g 0 + 2 * deriv g 0 * deriv f 0)) /
        (2 * g 0))) :=
    hnum.div hden hden_ne
  have hlim_eq : ((1 / 3 : ℝ) * (deriv (deriv f) 0 * g 0 + 2 * deriv g 0 * deriv f 0)) /
      (2 * g 0) =
      (1 / 6 : ℝ) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0) := by
    field_simp [hg₀]; ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  have hden_ev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ε⁻¹ * ∫ x in -ε..ε, g x ≠ 0 :=
    hden.eventually_ne hden_ne
  have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
  filter_upwards [hmem, hden_ev] with ε hε hD_inv_ne
  rcases hε with ⟨hε0, hεδ⟩
  have hε_ne : ε ≠ 0 := hε0.ne'
  have hD_ne : ∫ x in -ε..ε, g x ≠ 0 := right_ne_zero_of_mul hD_inv_ne
  have hsub : uIcc (-ε) ε ⊆ Icc (-δ) δ := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) hεδ.le
  have hint_fg : IntervalIntegrable (fun x ↦ f x * g x) volume (-ε) ε :=
    ((hf.continuousOn.mul hg.continuousOn).mono hsub).intervalIntegrable
  have hint_g : IntervalIntegrable g volume (-ε) ε :=
    (hg.continuousOn.mono hsub).intervalIntegrable
  have hint_cg : IntervalIntegrable (fun x ↦ f 0 * g x) volume (-ε) ε := hint_g.const_mul (f 0)
  have hdiff : ∫ x in -ε..ε, (f x - f 0) * g x =
      (∫ x in -ε..ε, f x * g x) - f 0 * ∫ x in -ε..ε, g x := by
    have hfun : (fun x ↦ (f x - f 0) * g x) = fun x ↦ f x * g x - f 0 * g x := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_sub hint_fg hint_cg, intervalIntegral.integral_const_mul]
  rw [hdiff]
  field_simp [hε_ne, hD_ne]

/-- Little-o weighted averaging asymptotic: for `g` of class `C¹` and `f` of class `C²` on
`[-δ, δ]` (`δ > 0`) with `g 0 ≠ 0`,
`(∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0 -
(ε² / 6) * (f''(0) + 2 * (g'(0) / g(0)) * f'(0)) = o(ε²)` as `ε → 0⁺`. -/
theorem isLittleO_weighted_intervalAverage {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg₀ : g 0 ≠ 0) (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ))
    (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    (fun ε ↦ (∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0 -
      (ε ^ 2 / 6) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0))
      =o[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2) := by
  have htend := tendsto_weighted_intervalAverage_div_sq hδ hg₀ hg hf
  have hzero : Tendsto
      (fun ε ↦ ((∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0 -
        (ε ^ 2 / 6) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0)) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hsub := htend.sub_const
      ((1 / 6 : ℝ) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  refine (isLittleO_iff_tendsto' ?_).mpr hzero
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) hsq
  exact False.elim (pow_ne_zero 2 hε.ne' hsq)

private lemma exists_common_Icc_contDiffOn {f g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 1 g 0) (hf : ContDiffAt ℝ 2 f 0) :
    ∃ δ > 0, ContDiffOn ℝ 1 g (Icc (-δ) δ) ∧ ContDiffOn ℝ 2 f (Icc (-δ) δ) := by
  obtain ⟨ug, hug_mem, hug⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨uf, huf_mem, huf⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨rg, hrg0, hrg⟩ := Metric.mem_nhds_iff.mp hug_mem
  obtain ⟨rf, hrf0, hrf⟩ := Metric.mem_nhds_iff.mp huf_mem
  let δ : ℝ := min rg rf / 2
  have hδ : 0 < δ := by positivity
  have hsub_g : Icc (-δ) δ ⊆ ug := fun x hx ↦ hrg <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have habs : |x| ≤ δ := abs_le.mpr hx
    dsimp only [δ] at habs
    linarith [min_le_left rg rf, hrg0]
  have hsub_f : Icc (-δ) δ ⊆ uf := fun x hx ↦ hrf <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have habs : |x| ≤ δ := abs_le.mpr hx
    dsimp only [δ] at habs
    linarith [min_le_right rg rf, hrf0]
  exact ⟨δ, hδ, hug.mono hsub_g, huf.mono hsub_f⟩

/-- Pointwise `ContDiffAt` version of `tendsto_weighted_intervalAverage_div_sq`. -/
theorem tendsto_weighted_intervalAverage_div_sq_at {f g : ℝ → ℝ}
    (hg₀ : g 0 ≠ 0) (hg : ContDiffAt ℝ 1 g 0) (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto
      (fun ε ↦ ε⁻¹ ^ 2 * ((∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 / 6 : ℝ) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0))) := by
  obtain ⟨δ, hδ, hg', hf'⟩ := exists_common_Icc_contDiffOn hg hf
  exact tendsto_weighted_intervalAverage_div_sq hδ hg₀ hg' hf'

/-- Pointwise `ContDiffAt` version of `isLittleO_weighted_intervalAverage`. -/
theorem isLittleO_weighted_intervalAverage_at {f g : ℝ → ℝ}
    (hg₀ : g 0 ≠ 0) (hg : ContDiffAt ℝ 1 g 0) (hf : ContDiffAt ℝ 2 f 0) :
    (fun ε ↦ (∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0 -
      (ε ^ 2 / 6) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0))
      =o[nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨δ, hδ, hg', hf'⟩ := exists_common_Icc_contDiffOn hg hf
  exact isLittleO_weighted_intervalAverage hδ hg₀ hg' hf'

/-- Bridge connecting `averagingLaplacianSet` for the weighted measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (g x))` on `Metric.ball 0 ε` to the weighted
interval average `(∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0` when `g` is continuous
and positive on `[-ε, ε]`. -/
theorem averagingLaplacianSet_withDensity_ball_zero_eq {f g : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg_cont : ContinuousOn g (Icc (-ε) ε)) (hf_cont : ContinuousOn f (Icc (-ε) ε))
    (hg_pos : ∀ x ∈ Icc (-ε) ε, 0 < g x) :
    averagingLaplacianSet (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
        (fun z ↦ Metric.ball z ε) f 0 =
      (∫ x in -ε..ε, f x * g x) / (∫ x in -ε..ε, g x) - f 0 := by
  let ρ : ℝ → ENNReal := fun x ↦ ENNReal.ofReal (g x)
  let μ : Measure ℝ := volume.withDensity ρ
  have hball : Metric.ball (0 : ℝ) ε = Ioo (-ε) ε := by rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hIoo_sub : Ioo (-ε) ε ⊆ Icc (-ε) ε := Ioo_subset_Icc_self
  have hg_int_Icc : IntegrableOn g (Icc (-ε) ε) volume := hg_cont.integrableOn_Icc
  have hg_int_Ioo : IntegrableOn g (Ioo (-ε) ε) volume := hg_int_Icc.mono_set hIoo_sub
  have hg_nn_ae : 0 ≤ᵐ[volume.restrict (Ioo (-ε) ε)] g :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hg_pos x (hIoo_sub hx)).le
  have hmeas_ρ : AEMeasurable ρ (volume.restrict (Ioo (-ε) ε)) :=
    (hg_int_Ioo.aemeasurable).ennreal_ofReal
  have hlt_top : ∀ᵐ x ∂volume.restrict (Ioo (-ε) ε), ρ x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hμ_ball : μ (Ioo (-ε) ε) = ENNReal.ofReal (∫ x in Ioo (-ε) ε, g x) := by
    rw [withDensity_apply ρ measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal hg_int_Ioo hg_nn_ae]
  have hIoo_eq_int : ∫ x in Ioo (-ε) ε, g x = ∫ x in -ε..ε, g x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hD_pos : 0 < ∫ x in Ioo (-ε) ε, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nn_ae hg_int_Ioo]
    have hsub_supp : Ioo (-ε) ε ⊆ Function.support g ∩ Ioo (-ε) ε := fun x hx ↦
      ⟨(hg_pos x (hIoo_sub hx)).ne', hx⟩
    have hvol_pos : 0 < volume (Ioo (-ε) ε) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub_supp)
  have hμ_real : μ.real (Metric.ball 0 ε) = ∫ x in -ε..ε, g x := by
    rw [hball, Measure.real, hμ_ball, ENNReal.toReal_ofReal hD_pos.le, hIoo_eq_int]
  have hμ_pos : μ (Metric.ball 0 ε) ≠ 0 := by
    rw [hball, hμ_ball, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hD_pos
  have hμ_top : μ (Metric.ball 0 ε) ≠ ⊤ := by
    rw [hball, hμ_ball]; exact ENNReal.ofReal_ne_top
  have hf_int_Ioo : IntegrableOn f (Ioo (-ε) ε) μ := by
    rw [IntegrableOn, restrict_withDensity measurableSet_Ioo]
    refine (integrable_withDensity_iff_integrable_smul₀' hmeas_ρ hlt_top).mpr ?_
    have hcont_prod : ContinuousOn (fun x ↦ (ρ x).toReal • f x) (Icc (-ε) ε) :=
      (hg_cont.mul hf_cont).congr fun x hx ↦ by
        simp only [ρ, ENNReal.toReal_ofReal (hg_pos x hx).le, smul_eq_mul, Pi.mul_apply]
    exact (hcont_prod.integrableOn_Icc.mono_set hIoo_sub).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Ioo
  rw [averagingLaplacianSet_eq_sub (μ := μ) (N := fun z ↦ Metric.ball z ε)
      hμ_pos hμ_top (hball ▸ hf_int_Ioo),
    hμ_real, hball,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas_ρ hlt_top f measurableSet_Ioo]
  have hnum_eq : ∫ x in Ioo (-ε) ε, (ρ x).toReal • f x = ∫ x in -ε..ε, f x * g x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [ρ, ENNReal.toReal_ofReal (hg_pos x (hIoo_sub hx)).le, smul_eq_mul, mul_comm]
  rw [hnum_eq, inv_mul_eq_div]

/-- Weighted averaging asymptotic expressed directly for `averagingLaplacianSet`
with density `g` near `0` when `0 < g 0`. -/
theorem tendsto_averagingLaplacianSet_withDensity_div_sq {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg₀ : 0 < g 0) (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ))
    (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    Tendsto
      (fun ε ↦ ε⁻¹ ^ 2 *
        averagingLaplacianSet (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
          (fun z ↦ Metric.ball z ε) f 0)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 / 6 : ℝ) * (deriv (deriv f) 0 + 2 * (deriv g 0 / g 0) * deriv f 0))) := by
  have hnhds : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hg_cont0 : ContinuousAt g 0 := hg.continuousOn.continuousAt hnhds
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hg_cont0.eventually (Ioi_mem_nhds hg₀))
  refine (tendsto_weighted_intervalAverage_div_sq hδ hg₀.ne' hg hf).congr' ?_
  have hmem : Ioo (0 : ℝ) (min r δ) ∈ nhdsWithin 0 (Ioi 0) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (lt_min hr0 hδ))
  filter_upwards [hmem] with ε hε
  rcases hε with ⟨hε0, hε_lt⟩
  have hεr : ε < r := lt_of_lt_of_le hε_lt (min_le_left r δ)
  have hεδ : ε < δ := lt_of_lt_of_le hε_lt (min_le_right r δ)
  have hsub : Icc (-ε) ε ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) hεδ.le
  have hg_pos : ∀ x ∈ Icc (-ε) ε, 0 < g x := fun x hx ↦ hr <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact lt_of_le_of_lt (abs_le.mpr hx) hεr
  rw [averagingLaplacianSet_withDensity_ball_zero_eq hε0 (hg.continuousOn.mono hsub)
    (hf.continuousOn.mono hsub) hg_pos]

/-- Non-vacuity witness for the weighted averaging asymptotic: for exponential density
`g(x) = exp(x)` and `f(x) = x`, the rescaled weighted average converges to `1 / 3` (isolating the
nonzero drift coefficient). -/
theorem tendsto_weighted_intervalAverage_exp_id :
    Tendsto
      (fun ε ↦ ε⁻¹ ^ 2 * ((∫ x in -ε..ε, x * Real.exp x) / (∫ x in -ε..ε, Real.exp x) - 0))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (1 / 3 : ℝ)) := by
  have hg : ContDiffOn ℝ 1 Real.exp (Icc (-1) 1) := Real.contDiff_exp.contDiffOn
  have hf : ContDiffOn ℝ 2 (fun x : ℝ ↦ x) (Icc (-1) 1) := contDiff_id.contDiffOn
  have ht := tendsto_weighted_intervalAverage_div_sq zero_lt_one (Real.exp_ne_zero 0) hg hf
  have hd_id : deriv (fun x : ℝ ↦ x) 0 = 1 := by simp
  have hd2_id : deriv (deriv (fun x : ℝ ↦ x)) 0 = 0 := by rw [deriv_id'']; simp
  have hd_exp : deriv Real.exp 0 = 1 := by simp
  rw [show (1 / 6 : ℝ) * (deriv (deriv fun x : ℝ ↦ x) 0 +
      2 * (deriv Real.exp 0 / Real.exp 0) * deriv (fun x : ℝ ↦ x) 0) = 1 / 3 by
    rw [hd_id, hd2_id, hd_exp, Real.exp_zero]; norm_num] at ht
  simpa using ht

end WeightedAveraging

/-! ### 2. Weighted Dirichlet Form Weak Identity (5.3) -/

section WeightedDirichlet

open Filter MeasureTheory Topology

/-- Weighted Dirichlet energy `𝓔_g(f) = ∫ x : ℝ, (deriv f x) ^ 2 * g x` on `ℝ`. -/
def weightedDirichletEnergy (g f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (deriv f x) ^ 2 * g x

/-- Definitional unfolding of `weightedDirichletEnergy`. -/
lemma weightedDirichletEnergy_def (g f : ℝ → ℝ) :
    weightedDirichletEnergy g f = ∫ x : ℝ, (deriv f x) ^ 2 * g x := rfl

/-- Evaluation lemma for `weightedDirichletEnergy`. -/
@[simp, grind =]
lemma weightedDirichletEnergy_apply (g f : ℝ → ℝ) :
    weightedDirichletEnergy g f = ∫ x : ℝ, (deriv f x) ^ 2 * g x := rfl

/-- Constant functions have zero `weightedDirichletEnergy`. -/
lemma weightedDirichletEnergy_const (g : ℝ → ℝ) (c : ℝ) :
    weightedDirichletEnergy g (fun _ ↦ c) = 0 := by simp

/-- Nonnegativity of `weightedDirichletEnergy` for a nonnegative weight `0 ≤ g`. -/
lemma weightedDirichletEnergy_nonneg {g : ℝ → ℝ} (hg : ∀ x : ℝ, 0 ≤ g x) (f : ℝ → ℝ) :
    0 ≤ weightedDirichletEnergy g f := by
  rw [weightedDirichletEnergy_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hg x)

private lemma hasDerivAt_deriv_mul_weight {f g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (fun t ↦ deriv f t * g t) (deriv (deriv f) x * g x + deriv f x * deriv g x) x := by
  have hdf : DifferentiableAt ℝ (deriv f) x := by
    have hdiff := hf.differentiable_iteratedDeriv 1 (by norm_num) x
    rwa [iteratedDeriv_one] at hdiff
  have hdg : DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x
  exact hdf.hasDerivAt.mul hdg.hasDerivAt

/-- Weighted Dirichlet form integration-by-parts identity on `ℝ` under integrability and
vanishing boundary limits at `±∞`. -/
theorem weightedDirichletEnergy_eq_neg_integral {g f : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgne : ∀ x : ℝ, g x ≠ 0) (hf : ContDiff ℝ 2 f)
    (hE : Integrable (fun x ↦ (deriv f x) ^ 2 * g x))
    (hR : Integrable (fun x ↦ f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x))
    (hbot : Tendsto (fun x ↦ f x * (deriv f x * g x)) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ f x * (deriv f x * g x)) atTop (𝓝 0)) :
    weightedDirichletEnergy g f =
      -∫ x : ℝ, f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x := by
  let u : ℝ → ℝ := f
  let u' : ℝ → ℝ := deriv f
  let v : ℝ → ℝ := fun x ↦ deriv f x * g x
  let v' : ℝ → ℝ := fun x ↦ deriv (deriv f) x * g x + deriv f x * deriv g x
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ ↦
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦
    hasDerivAt_deriv_mul_weight hg hf x
  have huv'_congr :
      ∀ x, u x * v' x = f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x :=
    fun x ↦ by dsimp only [u, v']; field_simp [hgne x]; ring
  have hu'v_congr : ∀ x, u' x * v x = (deriv f x) ^ 2 * g x := fun x ↦ by
    dsimp only [u', v]; ring
  have hibp := integral_mul_deriv_eq_deriv_mul hu hv
    (hR.congr (ae_of_all _ fun x ↦ (huv'_congr x).symm))
    (hE.congr (ae_of_all _ fun x ↦ (hu'v_congr x).symm)) hbot htop
  rw [sub_zero, zero_sub] at hibp
  simp_rw [huv'_congr, hu'v_congr] at hibp
  rw [weightedDirichletEnergy_apply, hibp, neg_neg]

/-- Weighted Dirichlet form integration-by-parts identity on `ℝ` assuming integrability of the
boundary product `x ↦ f x * (deriv f x * g x)`. -/
theorem weightedDirichletEnergy_eq_neg_integral_of_integrable {g f : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgne : ∀ x : ℝ, g x ≠ 0) (hf : ContDiff ℝ 2 f)
    (hE : Integrable (fun x ↦ (deriv f x) ^ 2 * g x))
    (hR : Integrable (fun x ↦ f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x))
    (huv : Integrable (fun x ↦ f x * (deriv f x * g x))) :
    weightedDirichletEnergy g f =
      -∫ x : ℝ, f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x := by
  let u : ℝ → ℝ := f
  let u' : ℝ → ℝ := deriv f
  let v : ℝ → ℝ := fun x ↦ deriv f x * g x
  let v' : ℝ → ℝ := fun x ↦ deriv (deriv f) x * g x + deriv f x * deriv g x
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ ↦
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦
    hasDerivAt_deriv_mul_weight hg hf x
  have huv'_congr :
      ∀ x, u x * v' x = f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x :=
    fun x ↦ by dsimp only [u, v']; field_simp [hgne x]; ring
  have hu'v_congr : ∀ x, u' x * v x = (deriv f x) ^ 2 * g x := fun x ↦ by
    dsimp only [u', v]; ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (hR.congr (ae_of_all _ fun x ↦ (huv'_congr x).symm))
    (hE.congr (ae_of_all _ fun x ↦ (hu'v_congr x).symm)) huv
  simp_rw [huv'_congr, hu'v_congr] at hibp
  rw [weightedDirichletEnergy_apply, hibp, neg_neg]

/-- Compactly supported corollary of the weighted Dirichlet form integration-by-parts identity:
when `f ∈ C²(ℝ)` has compact support and `g ∈ C¹(ℝ)` is nowhere vanishing, all integrability and
decay conditions follow automatically. -/
theorem weightedDirichletEnergy_eq_neg_integral_of_hasCompactSupport {g f : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgne : ∀ x : ℝ, g x ≠ 0) (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) :
    weightedDirichletEnergy g f =
      -∫ x : ℝ, f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x := by
  have hcont_g : Continuous g := hg.continuous
  have hcont_dg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hcont_ddf : Continuous (deriv (deriv f)) := by
    have hcont2 := hf.continuous_iteratedDeriv 2 le_rfl
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hcont2
  have hsupp_df : HasCompactSupport (deriv f) := hsupp.deriv
  have hE : Integrable (fun x ↦ (deriv f x) ^ 2 * g x) := by
    have hcont : Continuous (fun x ↦ (deriv f x) ^ 2 * g x) := (hcont_df.pow 2).mul hcont_g
    have hcs : HasCompactSupport (fun x ↦ (deriv f x) ^ 2 * g x) := by
      have hsq : HasCompactSupport (fun x ↦ (deriv f x) ^ 2) :=
        hsupp_df.comp_left (zero_pow two_ne_zero)
      exact hsq.mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hR :
      Integrable (fun x ↦ f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x) := by
    have hcont : Continuous
        (fun x ↦ f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x) :=
      (hcont_f.mul (((hcont_dg.div hcont_g hgne).mul hcont_df).add hcont_ddf)).mul hcont_g
    have hcs : HasCompactSupport
        (fun x ↦ f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x) := by
      have hre : (fun x ↦ f x * ((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x) =
          fun x ↦ f x * (((deriv g x / g x) * deriv f x + deriv (deriv f) x) * g x) := by
        funext x; ring
      rw [hre]
      exact hsupp.mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have huv : Integrable (fun x ↦ f x * (deriv f x * g x)) :=
    (hcont_f.mul (hcont_df.mul hcont_g)).integrable_of_hasCompactSupport hsupp.mul_right
  exact weightedDirichletEnergy_eq_neg_integral_of_integrable hg hgne hf hE hR huv

/-- Non-vacuity witness for the weighted Dirichlet form identity: for the exponential weight
`g = Real.exp`, there exists a compactly supported `C²` test function `f` with strictly positive
weighted Dirichlet energy satisfying the integration-by-parts identity. -/
theorem exists_weightedDirichletEnergy_pos_eq_neg_integral :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      0 < weightedDirichletEnergy Real.exp f ∧
      weightedDirichletEnergy Real.exp f =
        -∫ x : ℝ, f x * ((deriv Real.exp x / Real.exp x) * deriv f x + deriv (deriv f) x) *
          Real.exp x := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb2_cd : ContDiff ℝ 2 b := b.contDiff
  have hb1_cd : ContDiff ℝ 1 b := b.contDiff
  refine ⟨b, hb2_cd, b.hasCompactSupport, ?_, ?_⟩
  · have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    have hb2 : b 2 = 0 := by
      by_contra hne
      have hmem : (2 : ℝ) ∈ Function.support b := hne
      rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg zero_le_two] at hmem
      linarith
    have hb_diff : ∀ x ∈ Set.Icc (0 : ℝ) 2, DifferentiableAt ℝ b x := fun x _ ↦
      hb1_cd.differentiable one_ne_zero x
    obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope b zero_lt_two
      (fun x hx ↦ (hb_diff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hb_diff x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt)
    have hdc_ne : deriv b c ≠ 0 := by
      rw [hderiv_c, hb2, hb0]; norm_num
    have hpos_c : 0 < (deriv b c) ^ 2 * Real.exp c :=
      mul_pos (sq_pos_of_ne_zero hdc_ne) (Real.exp_pos c)
    have hcont : Continuous (fun x : ℝ ↦ (deriv b x) ^ 2 * Real.exp x) :=
      ((hb1_cd.continuous_deriv le_rfl).pow 2).mul Real.continuous_exp
    have hcs : HasCompactSupport (fun x : ℝ ↦ (deriv b x) ^ 2 * Real.exp x) :=
      (b.hasCompactSupport.deriv.comp_left (zero_pow two_ne_zero)).mul_right
    rw [weightedDirichletEnergy_apply,
      integral_pos_iff_support_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos x).le)
        (hcont.integrable_of_hasCompactSupport hcs)]
    exact (hcont.isOpen_support).measure_pos volume ⟨c, hpos_c.ne'⟩
  · exact weightedDirichletEnergy_eq_neg_integral_of_hasCompactSupport
      Real.contDiff_exp Real.exp_ne_zero hb2_cd b.hasCompactSupport

end WeightedDirichlet

end Papers.arxiv_2406_19510

end
