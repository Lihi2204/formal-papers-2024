module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alonso-Orán, Rafael
   Granero-Belinchón, "Well-posedness and decay for a nonlinear propagation wave model in
   atmospheric flows", arXiv:2401.09564, https://arxiv.org/abs/2401.09564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09564.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Energy Estimates, Sobolev Interpolations, and Uniqueness for the Atmospheric Wave Model

This module formalizes the $L^2(\Omega)$ and $\dot{H}^1(\Omega) / L^2(0, T; H^2(\Omega))$ a priori
energy estimates, the nonlocal operator $T$ bounds in $L^2(\Omega)$ and $L^4(\Omega)$, the
$L^4$–$L^2$–$L^\infty$ integration by parts interpolation inequalities, and the $L^2(\Omega)$
uniqueness stability estimate for the difference of two solutions from Section 2
(`main.tex`:295–367) of Diego Alonso-Orán and Rafael Granero-Belinchón, *Well-posedness and decay
for a nonlinear propagation wave model in atmospheric flows*, `arXiv:2401.09564v1`.

## Main declarations

* `Papers.«arxiv-2401.09564».sq_nonlocalT_le_integral_sq_partX`,
  `Papers.«arxiv-2401.09564».l2NormSq_nonlocalT_le_l2NormSq_partX`,
  `Papers.«arxiv-2401.09564».l2NormSq_nonlocalT_le_dotH1NormSq`,
  `Papers.«arxiv-2401.09564».pow_four_nonlocalT_le`,
  `Papers.«arxiv-2401.09564».l4Norm_nonlocalT_le_l4Norm_partX`: Jensen / Cauchy–Schwarz bounds for
  $Tu$ in $L^2(\Omega)$ and $L^4(\Omega)$.
* `Papers.«arxiv-2401.09564».l2_nonlocal_convective_cancellation`,
  `Papers.«arxiv-2401.09564».beta_nonlocalT_inner_bound`,
  `Papers.«arxiv-2401.09564».l2_energy_differential_ineq`,
  `Papers.«arxiv-2401.09564».l2_energy_gronwall_bound`: $L^2(\Omega)$ energy cancellation,
  differential inequality, and Grönwall estimate.
* `Papers.«arxiv-2401.09564».partX_l4_interpolation_raw`,
  `Papers.«arxiv-2401.09564».partX_l4_interpolation`,
  `Papers.«arxiv-2401.09564».partY_l4_interpolation_raw`,
  `Papers.«arxiv-2401.09564».partY_l4_interpolation`: horizontal and vertical
  $L^4$–$L^2$–$L^\infty$ interpolation inequalities.
* `Papers.«arxiv-2401.09564».convective_dotH1_bound`,
  `Papers.«arxiv-2401.09564».linear_alpha_dotH1_bound`,
  `Papers.«arxiv-2401.09564».linear_beta_dotH1_bound`,
  `Papers.«arxiv-2401.09564».dotH1_energy_differential_ineq`,
  `Papers.«arxiv-2401.09564».dotH1_energy_small_linf_ineq`,
  `Papers.«arxiv-2401.09564».dotH1_energy_integrated_bound`: $\dot{H}^1(\Omega)$ and
  $L^2(0, T; H^2(\Omega))$ energy estimates.
* `Papers.«arxiv-2401.09564».difference_pde_identity`,
  `Papers.«arxiv-2401.09564».uniqueness_l2_differential_ineq`,
  `Papers.«arxiv-2401.09564».uniqueness_of_small_linf`: difference PDE identity and $L^2(\Omega)$
  uniqueness estimate.
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral Topology

/-! ### Integration and Nonlocal Operator `T` Properties -/

private theorem continuous_innerIntegralY {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, f (x, y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun x y ↦ f (x, y)) hf (0 : ℝ) 1

private theorem continuous_innerIntegralX {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun y : ℝ ↦ ∫ x in (0 : ℝ)..(2 * π), f (x, y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun y x ↦ f (x, y)) (hf.comp continuous_swap) (0 : ℝ) (2 * π)

/-- If $\partial_x u$ is continuous on $\mathbb{R}^2$, then the nonlocal operator $Tu$ is
continuous on $\mathbb{R}^2$. -/
theorem continuous_nonlocalT {u : ℝ × ℝ → ℝ} (hux : Continuous (partX u)) :
    Continuous (nonlocalT u) := by
  have hcomp : Continuous (Function.uncurry fun (z : ℝ × ℝ) (ξ : ℝ) ↦ partX u (z.1, ξ)) :=
    hux.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hcont :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (f := fun (z : ℝ × ℝ) (ξ : ℝ) ↦ partX u (z.1, ξ))
      hcomp continuous_snd
  have heq : (fun z : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..z.2, partX u (z.1, t)) = nonlocalT u := by
    ext z
    exact (nonlocalT_def u z).symm
  rwa [heq] at hcont

/-- Fubini's theorem for `channelIntegral` of a continuous function on $\overline{\Omega}$:
$$\int_0^{2\pi} \left(\int_0^1 f(x, y) \, dy\right) dx =
\int_0^1 \left(\int_0^{2\pi} f(x, y) \, dx\right) dy.$$ -/
theorem channelIntegral_eq_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    channelIntegral f = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * π), f (x, y) := by
  rw [channelIntegral_def]
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [intervalIntegral.integral_of_le h2pi,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hsub : Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) 1 ⊆ closedChannelDomain := by
    rw [closedChannelDomain_def]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hint_on : IntegrableOn f (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) 1) volume :=
    (hf.continuousOn.integrableOn_compact isCompact_closedChannelDomain).mono_set hsub
  have hint_prod :
      Integrable (Function.uncurry fun x y : ℝ ↦ f (x, y))
        ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hint_on
  exact MeasureTheory.integral_integral_swap hint_prod

theorem channelIntegral_add {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    channelIntegral (fun z ↦ f z + g z) = channelIntegral f + channelIntegral g := by
  simp only [channelIntegral_def]
  have hcongr :
      (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, (f (x, y) + g (x, y))) =
        fun x : ℝ ↦ (∫ y in (0 : ℝ)..1, f (x, y)) + ∫ y in (0 : ℝ)..1, g (x, y) := by
    ext x
    exact intervalIntegral.integral_add
      ((hf.comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 1)
      ((hg.comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 1)
  rw [hcongr]
  exact intervalIntegral.integral_add
    ((continuous_innerIntegralY hf).intervalIntegrable (μ := volume) 0 (2 * π))
    ((continuous_innerIntegralY hg).intervalIntegrable (μ := volume) 0 (2 * π))

theorem channelIntegral_sub {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    channelIntegral (fun z ↦ f z - g z) = channelIntegral f - channelIntegral g := by
  simp only [channelIntegral_def]
  have hcongr :
      (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, (f (x, y) - g (x, y))) =
        fun x : ℝ ↦ (∫ y in (0 : ℝ)..1, f (x, y)) - ∫ y in (0 : ℝ)..1, g (x, y) := by
    ext x
    exact intervalIntegral.integral_sub
      ((hf.comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 1)
      ((hg.comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 1)
  rw [hcongr]
  exact intervalIntegral.integral_sub
    ((continuous_innerIntegralY hf).intervalIntegrable (μ := volume) 0 (2 * π))
    ((continuous_innerIntegralY hg).intervalIntegrable (μ := volume) 0 (2 * π))

theorem channelIntegral_nonneg {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ closedChannelDomain, 0 ≤ f z) :
    0 ≤ channelIntegral f := by
  rw [channelIntegral_def]
  refine intervalIntegral.integral_nonneg (by positivity) fun x hx ↦ ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
  apply hf (x, y)
  rw [mem_closedChannelDomain_iff]
  exact ⟨hx, hy⟩

theorem channelIntegral_mono {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z ∈ closedChannelDomain, f z ≤ g z) :
    channelIntegral f ≤ channelIntegral g := by
  have hsub : 0 ≤ channelIntegral (fun z ↦ g z - f z) :=
    channelIntegral_nonneg fun z hz ↦ sub_nonneg.mpr (hfg z hz)
  rw [channelIntegral_sub hg hf] at hsub
  linarith

/-! ### Nonlocal Operator `T` Bounds in $L^2(\Omega)$ and $L^4(\Omega)$ -/

private theorem sq_intervalIntegral_le_mul_integral_sq {g : ℝ → ℝ} (hg : Continuous g)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ ξ in (0 : ℝ)..y, g ξ) ^ 2 ≤ y * ∫ ξ in (0 : ℝ)..y, g ξ ^ 2 := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp
  · set I := ∫ ξ in (0 : ℝ)..y, g ξ
    set J := ∫ ξ in (0 : ℝ)..y, g ξ ^ 2
    have hnn : 0 ≤ ∫ ξ in (0 : ℝ)..y, (y * g ξ - I) ^ 2 :=
      intervalIntegral.integral_nonneg hy fun ξ _ ↦ sq_nonneg _
    have hg_int : IntervalIntegrable g volume 0 y := hg.intervalIntegrable (μ := volume) 0 y
    have hg2_int : IntervalIntegrable (fun ξ ↦ g ξ ^ 2) volume 0 y :=
      (hg.pow 2).intervalIntegrable (μ := volume) 0 y
    have h1 : IntervalIntegrable (fun ξ ↦ y ^ 2 * g ξ ^ 2) volume 0 y := hg2_int.const_mul (y ^ 2)
    have h2 : IntervalIntegrable (fun ξ ↦ (2 * y * I) * g ξ) volume 0 y :=
      hg_int.const_mul (2 * y * I)
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume 0 y :=
      intervalIntegrable_const
    have hexp :
        (fun ξ : ℝ ↦ (y * g ξ - I) ^ 2) =
          fun ξ : ℝ ↦ (y ^ 2 * g ξ ^ 2 - (2 * y * I) * g ξ) + I ^ 2 := by
      ext ξ
      ring
    rw [hexp, intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
    have hfac : (y ^ 2 * J - 2 * y * I * I) + y * I ^ 2 = y * (y * J - I ^ 2) := by ring
    rw [hfac] at hnn
    have hsub : 0 ≤ y * J - I ^ 2 := nonneg_of_mul_nonneg_right hnn hypos
    linarith

private theorem integral_nonneg_mono_upper {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ ξ : ℝ, 0 ≤ g ξ) {y : ℝ} (hy1 : y ≤ 1) :
    (∫ ξ in (0 : ℝ)..y, g ξ) ≤ ∫ ξ in (0 : ℝ)..1, g ξ := by
  have hadj :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 y)
      (hg.intervalIntegrable (μ := volume) y 1)
  have hrem : 0 ≤ ∫ ξ in y..1, g ξ :=
    intervalIntegral.integral_nonneg hy1 fun ξ _ ↦ hnn ξ
  linarith

/-- Pointwise quadratic Jensen / Cauchy–Schwarz bound for the nonlocal operator $Tu$ on
$y \in [0, 1]$ (`main.tex`:304):
$$(Tu(x, y))^2 \le y \int_0^y (\partial_x u(x, \xi))^2 \, d\xi \le
\int_0^1 (\partial_x u(x, \xi))^2 \, d\xi.$$ -/
theorem sq_nonlocalT_le_integral_sq_partX {u : ℝ × ℝ → ℝ} (z : ℝ × ℝ)
    (hy0 : 0 ≤ z.2) (hy1 : z.2 ≤ 1)
    (hcont : Continuous fun ξ ↦ partX u (z.1, ξ)) :
    nonlocalT u z ^ 2 ≤ z.2 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) ∧
      nonlocalT u z ^ 2 ≤ ∫ ξ in (0 : ℝ)..1, partX u (z.1, ξ) ^ 2 := by
  rw [nonlocalT_def]
  have h1 : (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ)) ^ 2 ≤
      z.2 * ∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2 :=
    sq_intervalIntegral_le_mul_integral_sq hcont hy0
  have hJnn : 0 ≤ ∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2 :=
    intervalIntegral.integral_nonneg hy0 fun ξ _ ↦ sq_nonneg _
  have h2 : z.2 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) ≤
      1 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) :=
    mul_le_mul_of_nonneg_right hy1 hJnn
  have h3 : (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) ≤
      ∫ ξ in (0 : ℝ)..1, partX u (z.1, ξ) ^ 2 :=
    integral_nonneg_mono_upper (hcont.pow 2) (fun ξ ↦ sq_nonneg _) hy1
  exact ⟨h1, by linarith⟩

/-- The $L^2(\Omega)$ norm squared of $Tu$ is bounded by the $L^2(\Omega)$ norm squared of
$\partial_x u$ (`main.tex`:304):
$$\|Tu\|_{L^2(\Omega)}^2 \le \|\partial_x u\|_{L^2(\Omega)}^2.$$ -/
theorem l2NormSq_nonlocalT_le_l2NormSq_partX {u : ℝ × ℝ → ℝ} (hux : Continuous (partX u)) :
    l2NormSq (nonlocalT u) ≤ l2NormSq (partX u) := by
  simp only [l2NormSq_def, channelIntegral_def]
  have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
  refine intervalIntegral.integral_mono_on (by positivity)
    ((continuous_innerIntegralY (hT.pow 2)).intervalIntegrable (μ := volume) 0 (2 * π))
    ((continuous_innerIntegralY (hux.pow 2)).intervalIntegrable (μ := volume) 0 (2 * π))
    fun x _ ↦ ?_
  have hx : Continuous fun ξ : ℝ ↦ partX u (x, ξ) := hux.comp (Continuous.prodMk_right x)
  have hmono :
      (∫ y in (0 : ℝ)..1, nonlocalT u (x, y) ^ 2) ≤
        ∫ _y in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..1, partX u (x, ξ) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hT.pow 2).comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 1)
      intervalIntegrable_const fun y hy ↦ ?_
    exact (sq_nonlocalT_le_integral_sq_partX (x, y) hy.1 hy.2 hx).2
  simpa using hmono

/-- The $L^2(\Omega)$ norm squared of $Tu$ is bounded by the homogeneous $\dot{H}^1(\Omega)$ norm
squared $\|\nabla u\|_{L^2(\Omega)}^2$ (`main.tex`:304). -/
theorem l2NormSq_nonlocalT_le_dotH1NormSq {u : ℝ × ℝ → ℝ} (hux : Continuous (partX u)) :
    l2NormSq (nonlocalT u) ≤ dotH1NormSq u := by
  rw [dotH1NormSq_def]
  have h1 := l2NormSq_nonlocalT_le_l2NormSq_partX hux
  have h2 := l2NormSq_nonneg (partY u)
  linarith

/-- The $L^2(\Omega)$ norm of $Tu$ is bounded by $\|\partial_x u\|_{L^2(\Omega)}$ and by
$\|\nabla u\|_{L^2(\Omega)}$ (`main.tex`:304). -/
theorem l2Norm_nonlocalT_le_l2Norm_partX {u : ℝ × ℝ → ℝ} (hux : Continuous (partX u)) :
    l2Norm (nonlocalT u) ≤ l2Norm (partX u) := by
  simp only [l2Norm_def]
  exact Real.sqrt_le_sqrt (l2NormSq_nonlocalT_le_l2NormSq_partX hux)

theorem l2Norm_nonlocalT_le_dotH1Norm {u : ℝ × ℝ → ℝ} (hux : Continuous (partX u)) :
    l2Norm (nonlocalT u) ≤ Real.sqrt (dotH1NormSq u) := by
  rw [l2Norm_def]
  exact Real.sqrt_le_sqrt (l2NormSq_nonlocalT_le_dotH1NormSq hux)

/-- Pointwise fourth-power Jensen bound for the nonlocal operator $Tu$ on $y \in [0, 1]$
(`main.tex`:323):
$$(Tu(x, y))^4 \le \int_0^1 (\partial_x u(x, \xi))^4 \, d\xi.$$ -/
theorem pow_four_nonlocalT_le {u : ℝ × ℝ → ℝ} (z : ℝ × ℝ)
    (hy0 : 0 ≤ z.2) (hy1 : z.2 ≤ 1)
    (hcont : Continuous fun ξ ↦ partX u (z.1, ξ)) :
    nonlocalT u z ^ 4 ≤ ∫ ξ in (0 : ℝ)..1, partX u (z.1, ξ) ^ 4 := by
  have hsq : nonlocalT u z ^ 2 ≤ ∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2 := by
    have h1 := (sq_nonlocalT_le_integral_sq_partX z hy0 hy1 hcont).1
    have hJnn : 0 ≤ ∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2 :=
      intervalIntegral.integral_nonneg hy0 fun ξ _ ↦ sq_nonneg _
    have h2 : z.2 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) ≤
        1 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) :=
      mul_le_mul_of_nonneg_right hy1 hJnn
    linarith
  have hpow4 : nonlocalT u z ^ 4 ≤ (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) ^ 2 := by
    have h4 : nonlocalT u z ^ 4 = (nonlocalT u z ^ 2) ^ 2 := by ring
    rw [h4]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
  have hsq2 :
      (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 2) ^ 2 ≤
        z.2 * ∫ ξ in (0 : ℝ)..z.2, (partX u (z.1, ξ) ^ 2) ^ 2 :=
    sq_intervalIntegral_le_mul_integral_sq (hcont.pow 2) hy0
  have hpow22 :
      (fun ξ : ℝ ↦ (partX u (z.1, ξ) ^ 2) ^ 2) = fun ξ : ℝ ↦ partX u (z.1, ξ) ^ 4 := by
    ext ξ
    ring
  rw [hpow22] at hsq2
  have hpow4_nn : ∀ ξ : ℝ, 0 ≤ partX u (z.1, ξ) ^ 4 := fun ξ ↦
    Even.pow_nonneg (by decide : Even 4) _
  have hJ4nn : 0 ≤ ∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 4 :=
    intervalIntegral.integral_nonneg hy0 fun ξ _ ↦ hpow4_nn ξ
  have h2 : z.2 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 4) ≤
      1 * (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 4) :=
    mul_le_mul_of_nonneg_right hy1 hJ4nn
  have h3 : (∫ ξ in (0 : ℝ)..z.2, partX u (z.1, ξ) ^ 4) ≤
      ∫ ξ in (0 : ℝ)..1, partX u (z.1, ξ) ^ 4 :=
    integral_nonneg_mono_upper (hcont.pow 4) hpow4_nn hy1
  linarith

/-- The $L^4(\Omega)$ norm fourth power of $Tu$ is bounded by that of $\partial_x u$
(`main.tex`:323):
$$\|Tu\|_{L^4(\Omega)}^4 \le \|\partial_x u\|_{L^4(\Omega)}^4.$$ -/
theorem l4NormPow4_nonlocalT_le_l4NormPow4_partX {u : ℝ × ℝ → ℝ}
    (hux : Continuous (partX u)) :
    l4NormPow4 (nonlocalT u) ≤ l4NormPow4 (partX u) := by
  simp only [l4NormPow4_def, channelIntegral_def]
  have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
  refine intervalIntegral.integral_mono_on (by positivity)
    ((continuous_innerIntegralY (hT.pow 4)).intervalIntegrable (μ := volume) 0 (2 * π))
    ((continuous_innerIntegralY (hux.pow 4)).intervalIntegrable (μ := volume) 0 (2 * π))
    fun x _ ↦ ?_
  have hx : Continuous fun ξ : ℝ ↦ partX u (x, ξ) := hux.comp (Continuous.prodMk_right x)
  have hmono :
      (∫ y in (0 : ℝ)..1, nonlocalT u (x, y) ^ 4) ≤
        ∫ _y in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..1, partX u (x, ξ) ^ 4 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hT.pow 4).comp (Continuous.prodMk_right x)).intervalIntegrable (μ := volume) 0 1)
      intervalIntegrable_const fun y hy ↦ ?_
    exact pow_four_nonlocalT_le (x, y) hy.1 hy.2 hx
  simpa using hmono

/-- The $L^4(\Omega)$ norm of $Tu$ is bounded by $\|\partial_x u\|_{L^4(\Omega)}$
(`main.tex`:323):
$$\|Tu\|_{L^4(\Omega)} \le \|\partial_x u\|_{L^4(\Omega)}.$$ -/
theorem l4Norm_nonlocalT_le_l4Norm_partX {u : ℝ × ℝ → ℝ} (hux : Continuous (partX u)) :
    l4Norm (nonlocalT u) ≤ l4Norm (partX u) := by
  simp only [l4Norm_def]
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (l4NormPow4_nonlocalT_le_l4NormPow4_partX hux))

/-! ### Cauchy–Schwarz and Hölder Inequalities on $\Omega$ -/

/-- Cauchy–Schwarz inequality for `l2Inner` in squared form:
$$(f, g)_{L^2(\Omega)}^2 \le \|f\|_{L^2(\Omega)}^2 \|g\|_{L^2(\Omega)}^2.$$ -/
theorem sq_l2Inner_le_l2NormSq_mul {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    l2Inner f g ^ 2 ≤ l2NormSq f * l2NormSq g := by
  have hquad : ∀ t : ℝ, 0 ≤ l2NormSq f + 2 * t * l2Inner f g + t ^ 2 * l2NormSq g := by
    intro t
    have hnn : 0 ≤ channelIntegral (fun z ↦ (f z + t * g z) ^ 2) :=
      channelIntegral_nonneg fun z _ ↦ sq_nonneg _
    have hexp :
        (fun z : ℝ × ℝ ↦ (f z + t * g z) ^ 2) =
          fun z : ℝ × ℝ ↦ (f z ^ 2 + (2 * t) * (f z * g z)) + t ^ 2 * g z ^ 2 := by
      ext z
      ring
    have hc12 : Continuous fun z ↦ f z ^ 2 + (2 * t) * (f z * g z) := by fun_prop
    have hc1 : Continuous fun z ↦ f z ^ 2 := by fun_prop
    have hc2 : Continuous fun z ↦ (2 * t) * (f z * g z) := by fun_prop
    have hc3 : Continuous fun z ↦ t ^ 2 * g z ^ 2 := by fun_prop
    rw [hexp, channelIntegral_add hc12 hc3, channelIntegral_add hc1 hc2,
      channelIntegral_const_mul, channelIntegral_const_mul,
      ← l2NormSq_def, ← l2Inner_def, ← l2NormSq_def] at hnn
    linarith
  rcases eq_or_lt_of_le (l2NormSq_nonneg g) with hB0 | hBpos
  · by_cases hC : l2Inner f g = 0
    · simp [hC, ← hB0]
    · have hspec := hquad (-(l2NormSq f + 1) / (2 * l2Inner f g))
      rw [← hB0, mul_zero, add_zero] at hspec
      have halg :
          l2NormSq f + 2 * (-(l2NormSq f + 1) / (2 * l2Inner f g)) * l2Inner f g = -1 := by
        field_simp [hC]
        ring
      linarith
  · have hspec := hquad (-l2Inner f g / l2NormSq g)
    have hmul : 0 ≤ l2NormSq g *
        (l2NormSq f + 2 * (-l2Inner f g / l2NormSq g) * l2Inner f g +
          (-l2Inner f g / l2NormSq g) ^ 2 * l2NormSq g) :=
      mul_nonneg (le_of_lt hBpos) hspec
    have halg :
        l2NormSq g *
          (l2NormSq f + 2 * (-l2Inner f g / l2NormSq g) * l2Inner f g +
            (-l2Inner f g / l2NormSq g) ^ 2 * l2NormSq g) =
          l2NormSq f * l2NormSq g - l2Inner f g ^ 2 := by
      have hne : l2NormSq g ≠ 0 := ne_of_gt hBpos
      field_simp [hne]
      ring
    linarith

/-- Cauchy–Schwarz inequality for `l2Inner`:
$$|(f, g)_{L^2(\Omega)}| \le \|f\|_{L^2(\Omega)} \|g\|_{L^2(\Omega)}.$$ -/
theorem abs_l2Inner_le_l2Norm_mul {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |l2Inner f g| ≤ l2Norm f * l2Norm g := by
  rw [← Real.sqrt_sq_eq_abs, l2Norm_def, l2Norm_def, ← Real.sqrt_mul (l2NormSq_nonneg f)]
  exact Real.sqrt_le_sqrt (sq_l2Inner_le_l2NormSq_mul hf hg)

theorem channelIntegral_abs_mul_le_l2Norm_mul {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    channelIntegral (fun z ↦ |f z * g z|) ≤ l2Norm f * l2Norm g := by
  have heq : (fun z : ℝ × ℝ ↦ |f z * g z|) = fun z : ℝ × ℝ ↦ |f z| * |g z| := by
    ext z
    exact abs_mul (f z) (g z)
  rw [heq]
  have hcs := abs_l2Inner_le_l2Norm_mul (by fun_prop : Continuous fun z ↦ |f z|)
    (by fun_prop : Continuous fun z ↦ |g z|)
  have h1 : l2Norm (fun z ↦ |f z|) = l2Norm f := by
    simp only [l2Norm_def, l2NormSq_def, sq_abs]
  have h2 : l2Norm (fun z ↦ |g z|) = l2Norm g := by
    simp only [l2Norm_def, l2NormSq_def, sq_abs]
  rw [h1, h2] at hcs
  exact le_trans (le_abs_self _) (by simpa [l2Inner_def] using hcs)

theorem abs_channelIntegral_le_channelIntegral_abs {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    |channelIntegral f| ≤ channelIntegral (fun z ↦ |f z|) := by
  rw [abs_le]
  constructor
  · have h := channelIntegral_mono (by fun_prop : Continuous fun z ↦ -|f z|) hf
      fun z _ ↦ neg_abs_le (f z)
    have hneg : channelIntegral (fun z ↦ -|f z|) = -channelIntegral (fun z ↦ |f z|) := by
      simpa using channelIntegral_const_mul (-1 : ℝ) (fun z ↦ |f z|)
    linarith
  · exact channelIntegral_mono hf (by fun_prop : Continuous fun z ↦ |f z|)
      fun z _ ↦ le_abs_self (f z)

theorem l2Norm_sq_fun_eq_sq_l4Norm (f : ℝ × ℝ → ℝ) :
    l2Norm (fun z ↦ f z ^ 2) = l4Norm f ^ 2 := by
  rw [sq_l4Norm, l2Norm_def, l2NormSq_def, l4NormPow4_def]
  congr 2
  ext z
  ring

theorem l2Norm_mul_le_l4Norm_mul {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    l2Norm (fun z ↦ f z * g z) ≤ l4Norm f * l4Norm g := by
  have hsq : l2NormSq (fun z ↦ f z * g z) = l2Inner (fun z ↦ f z ^ 2) (fun z ↦ g z ^ 2) := by
    simp only [l2NormSq_def, l2Inner_def]
    congr 1
    ext z
    ring
  have hcs := abs_l2Inner_le_l2Norm_mul (by fun_prop : Continuous fun z ↦ f z ^ 2)
    (by fun_prop : Continuous fun z ↦ g z ^ 2)
  rw [l2Norm_sq_fun_eq_sq_l4Norm, l2Norm_sq_fun_eq_sq_l4Norm] at hcs
  have hle : l2NormSq (fun z ↦ f z * g z) ≤ (l4Norm f * l4Norm g) ^ 2 := by
    calc
      l2NormSq (fun z ↦ f z * g z) ≤ |l2Inner (fun z ↦ f z ^ 2) (fun z ↦ g z ^ 2)| := by
        rw [hsq]
        exact le_abs_self _
      _ ≤ l4Norm f ^ 2 * l4Norm g ^ 2 := hcs
      _ = (l4Norm f * l4Norm g) ^ 2 := by ring
  rw [l2Norm_def, ← Real.sqrt_sq (mul_nonneg (l4Norm_nonneg f) (l4Norm_nonneg g))]
  exact Real.sqrt_le_sqrt hle

/-- Triple $L^4$–$L^4$–$L^2$ Hölder inequality on $\Omega$ (`main.tex`:322):
$$\left|\int_\Omega f(z) g(z) h(z) \, dz\right| \le
\|f\|_{L^4(\Omega)} \|g\|_{L^4(\Omega)} \|h\|_{L^2(\Omega)}.$$ -/
theorem abs_channelIntegral_mul_three_le_l4_l4_l2 {f g h : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    |channelIntegral (fun z ↦ f z * g z * h z)| ≤ l4Norm f * l4Norm g * l2Norm h := by
  have h1 : |l2Inner (fun z ↦ f z * g z) h| ≤ l2Norm (fun z ↦ f z * g z) * l2Norm h :=
    abs_l2Inner_le_l2Norm_mul (by fun_prop) hh
  have h2 : l2Norm (fun z ↦ f z * g z) * l2Norm h ≤ l4Norm f * l4Norm g * l2Norm h :=
    mul_le_mul_of_nonneg_right (l2Norm_mul_le_l4Norm_mul hf hg) (l2Norm_nonneg h)
  simpa [l2Inner_def] using le_trans h1 h2

/-- Triple $L^\infty$–$L^2$–$L^2$ Hölder inequality on $\Omega$ (`main.tex`:322):
$$\left|\int_\Omega u(z) f(z) g(z) \, dz\right| \le
\|u\|_{L^\infty(\Omega)} \|f\|_{L^2(\Omega)} \|g\|_{L^2(\Omega)}.$$ -/
theorem abs_channelIntegral_linf_mul_le {u f g : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hf : Continuous f) (hg : Continuous g) :
    |channelIntegral (fun z ↦ u z * f z * g z)| ≤ linfNorm u * l2Norm f * l2Norm g := by
  have hbdd : BddAbove ((fun z ↦ |u z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hu.abs).bddAbove
  have h1 := abs_channelIntegral_le_channelIntegral_abs
    (by fun_prop : Continuous fun z ↦ u z * f z * g z)
  have h2 :
      channelIntegral (fun z ↦ |u z * f z * g z|) ≤
        channelIntegral (fun z ↦ linfNorm u * |f z * g z|) := by
    refine channelIntegral_mono (by fun_prop : Continuous fun z ↦ |u z * f z * g z|)
      (by fun_prop : Continuous fun z ↦ linfNorm u * |f z * g z|) fun z hz ↦ ?_
    rw [abs_mul, abs_mul, mul_assoc, ← abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le_linfNorm hz hbdd) (abs_nonneg _)
  rw [channelIntegral_const_mul] at h2
  have h3 :
      linfNorm u * channelIntegral (fun z ↦ |f z * g z|) ≤
        linfNorm u * (l2Norm f * l2Norm g) :=
    mul_le_mul_of_nonneg_left (channelIntegral_abs_mul_le_l2Norm_mul hf hg)
      (linfNorm_nonneg hbdd)
  linarith

/-- Triple $L^\infty$–$L^4$–$L^2$ Hölder inequality on $\Omega$ (`main.tex`:327, 331):
$$\left|\int_\Omega u(z) f(z)^2 g(z) \, dz\right| \le
\|u\|_{L^\infty(\Omega)} \|f\|_{L^4(\Omega)}^2 \|g\|_{L^2(\Omega)}.$$ -/
theorem abs_channelIntegral_linf_sq_mul_le {u f g : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hf : Continuous f) (hg : Continuous g) :
    |channelIntegral (fun z ↦ u z * f z ^ 2 * g z)| ≤
      linfNorm u * l4Norm f ^ 2 * l2Norm g := by
  have h := abs_channelIntegral_linf_mul_le hu (by fun_prop : Continuous fun z ↦ f z ^ 2) hg
  rwa [l2Norm_sq_fun_eq_sq_l4Norm] at h

/-! ### $L^2(\Omega)$ Energy Estimates and Grönwall Bound -/

/-- Cancellation of the nonlocal vertical advection term in the $L^2(\Omega)$ energy balance
(equation `\label{eq:L2:2}`, `main.tex`:301):
$$\int_\Omega Tu(z) \partial_y u(z) u(z) \, dz =
-\frac{1}{2} \int_0^{2\pi} \int_0^1 \partial_x u(x, y) u(x, y)^2 \, dy \, dx = 0.$$ -/
theorem l2_nonlocal_convective_cancellation {u : ℝ × ℝ → ℝ}
    (hper : IsXPeriodic u) (hbc : HasChannelDirichletBC u)
    (hu : Continuous u) (hux : Continuous (partX u)) (huy : Continuous (partY u))
    (hdiff_x : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, y)) x)
    (hdiff_y : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (x, s)) y) :
    channelIntegral (fun z ↦ nonlocalT u z * partY u z * u z) =
      -(1 / 2 : ℝ) * channelIntegral (fun z ↦ partX u z * u z ^ 2) ∧
      channelIntegral (fun z ↦ nonlocalT u z * partY u z * u z) = 0 := by
  have h1 :
      channelIntegral (fun z ↦ nonlocalT u z * partY u z * u z) =
        -(1 / 2 : ℝ) * channelIntegral (fun z ↦ partX u z * u z ^ 2) := by
    simp only [channelIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hcont_ξ : Continuous fun ξ : ℝ ↦ partX u (x, ξ) :=
      hux.comp (Continuous.prodMk_right x)
    have hFTC :
        ∫ y in (0 : ℝ)..1,
            (partX u (x, y) * ((1 / 2 : ℝ) * u (x, y) ^ 2) +
              nonlocalT u (x, y) * (u (x, y) * partY u (x, y))) =
          nonlocalT u (x, 1) * ((1 / 2 : ℝ) * u (x, 1) ^ 2) -
            nonlocalT u (x, 0) * ((1 / 2 : ℝ) * u (x, 0) ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ nonlocalT u (x, y) * ((1 / 2 : ℝ) * u (x, y) ^ 2))
        (f' := fun y : ℝ ↦
          partX u (x, y) * ((1 / 2 : ℝ) * u (x, y) ^ 2) +
            nonlocalT u (x, y) * (u (x, y) * partY u (x, y)))
        (fun y _ ↦ ?_) ?_
      · have hdT : HasDerivAt (fun s ↦ nonlocalT u (x, s)) (partX u (x, y)) y := by
          simp only [nonlocalT_def]
          exact intervalIntegral.integral_hasDerivAt_right
            (hcont_ξ.intervalIntegrable (μ := volume) 0 y)
            (hcont_ξ.stronglyMeasurableAtFilter volume (𝓝 y))
            hcont_ξ.continuousAt
        have hdu : HasDerivAt (fun s ↦ u (x, s)) (partY u (x, y)) y := by
          rw [partY_def]
          exact (hdiff_y x y).hasDerivAt
        have hdu2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * u (x, s) ^ 2)
            (u (x, y) * partY u (x, y)) y := by
          convert (hdu.pow 2).const_mul (1 / 2 : ℝ) using 1
          ring
        exact hdT.mul hdu2
      · have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
        have hc : Continuous fun y : ℝ ↦
            partX u (x, y) * ((1 / 2 : ℝ) * u (x, y) ^ 2) +
              nonlocalT u (x, y) * (u (x, y) * partY u (x, y)) := by
          fun_prop
        exact hc.intervalIntegrable (μ := volume) 0 1
    rw [hbc.eval_one x, hbc.eval_zero x] at hFTC
    have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
    have hint1 :
        IntervalIntegrable (fun y : ℝ ↦ -(1 / 2 : ℝ) * (partX u (x, y) * u (x, y) ^ 2))
          volume 0 1 := by
      have hc : Continuous fun y : ℝ ↦ -(1 / 2 : ℝ) * (partX u (x, y) * u (x, y) ^ 2) := by
        fun_prop
      exact hc.intervalIntegrable (μ := volume) 0 1
    have hint2 :
        IntervalIntegrable (fun y : ℝ ↦ nonlocalT u (x, y) * partY u (x, y) * u (x, y))
          volume 0 1 := by
      have hc : Continuous fun y : ℝ ↦ nonlocalT u (x, y) * partY u (x, y) * u (x, y) := by
        fun_prop
      exact hc.intervalIntegrable (μ := volume) 0 1
    have hrew :
        (fun y : ℝ ↦
          partX u (x, y) * ((1 / 2 : ℝ) * u (x, y) ^ 2) +
            nonlocalT u (x, y) * (u (x, y) * partY u (x, y))) =
          fun y : ℝ ↦
            nonlocalT u (x, y) * partY u (x, y) * u (x, y) -
              (-(1 / 2 : ℝ) * (partX u (x, y) * u (x, y) ^ 2)) := by
      ext y
      ring
    rw [hrew, intervalIntegral.integral_sub hint2 hint1] at hFTC
    linarith
  have h2 : channelIntegral (fun z ↦ partX u z * u z ^ 2) = 0 := by
    rw [channelIntegral_eq_swap (by fun_prop : Continuous fun z ↦ partX u z * u z ^ 2)]
    have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..(2 * π), partX u (x, y) * u (x, y) ^ 2) = 0 := by
      intro y
      have hFTC :
          ∫ x in (0 : ℝ)..(2 * π), partX u (x, y) * u (x, y) ^ 2 =
            (1 / 3 : ℝ) * u (2 * π, y) ^ 3 - (1 / 3 : ℝ) * u (0, y) ^ 3 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ (1 / 3 : ℝ) * u (x, y) ^ 3)
          (f' := fun x : ℝ ↦ partX u (x, y) * u (x, y) ^ 2)
          (fun x _ ↦ ?_) ?_
        · have hdu : HasDerivAt (fun s ↦ u (s, y)) (partX u (x, y)) x := by
            rw [partX_def]
            exact (hdiff_x x y).hasDerivAt
          convert (hdu.pow 3).const_mul (1 / 3 : ℝ) using 1
          ring
        · have hc : Continuous fun x : ℝ ↦ partX u (x, y) * u (x, y) ^ 2 := by
            fun_prop
          exact hc.intervalIntegrable (μ := volume) 0 (2 * π)
      rw [hFTC, hper.eval_two_pi y, sub_self]
    simp [hinner]
  exact ⟨h1, by rw [h1, h2, mul_zero]⟩

private theorem young_mul_le {a b c ε : ℝ} (hε : 0 < ε) :
    c * a * b ≤ (ε / 2) * a ^ 2 + (c ^ 2 / (2 * ε)) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt ε * a - (c / Real.sqrt ε) * b) ^ 2 := sq_nonneg _
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hne : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
  have hexp :
      (Real.sqrt ε * a - (c / Real.sqrt ε) * b) ^ 2 =
        (Real.sqrt ε) ^ 2 * a ^ 2 - 2 * (c * a * b) + (c ^ 2 / (Real.sqrt ε) ^ 2) * b ^ 2 := by
    field_simp [hne]
    ring
  rw [hexp, Real.sq_sqrt hε0] at hsq
  have hdiv : c ^ 2 / (2 * ε) = (c ^ 2 / ε) / 2 := by ring
  rw [hdiv]
  linarith

/-- Bound on the nonlocal linear coupling term $\beta (Tu, u)_{L^2(\Omega)}$
(equation `\label{estimada:Tu}`, `main.tex`:307):
for $\mu > 0$,
$$|\beta (Tu, u)_{L^2}| \le |\beta| \|Tu\|_{L^2} \|u\|_{L^2} \le
\frac{\mu}{2} \|\nabla u\|_{L^2}^2 + \frac{\beta^2}{2\mu} \|u\|_{L^2}^2.$$ -/
theorem beta_nonlocalT_inner_bound {u : ℝ × ℝ → ℝ} (μ β : ℝ) (hμ : 0 < μ)
    (hu : Continuous u) (hux : Continuous (partX u)) :
    |β * l2Inner (nonlocalT u) u| ≤ |β| * l2Norm (nonlocalT u) * l2Norm u ∧
      |β| * l2Norm (nonlocalT u) * l2Norm u ≤
        (μ / 2) * dotH1NormSq u + (β ^ 2 / (2 * μ)) * l2NormSq u := by
  have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
  have h1 : |β * l2Inner (nonlocalT u) u| ≤ |β| * l2Norm (nonlocalT u) * l2Norm u := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_l2Inner_le_l2Norm_mul hT hu) (abs_nonneg β)
  have h2 :
      |β| * l2Norm (nonlocalT u) * l2Norm u ≤
        |β| * Real.sqrt (dotH1NormSq u) * l2Norm u :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l2Norm_nonlocalT_le_dotH1Norm hux) (abs_nonneg β))
      (l2Norm_nonneg u)
  have hyoung := young_mul_le (c := |β|) (a := Real.sqrt (dotH1NormSq u)) (b := l2Norm u) hμ
  rw [Real.sq_sqrt (dotH1NormSq_nonneg u), sq_abs, sq_l2Norm] at hyoung
  exact ⟨h1, le_trans h2 hyoung⟩

/-- Specialization of `beta_nonlocalT_inner_bound` to $\mu = 1$
(equation `\label{estimada:Tu}`, `main.tex`:307):
$$|\beta (Tu, u)_{L^2}| \le \frac{1}{2} \|\nabla u\|_{L^2}^2 + \frac{\beta^2}{2} \|u\|_{L^2}^2.$$ -/
theorem beta_nonlocalT_inner_bound_unit (u : ℝ × ℝ → ℝ) (β : ℝ)
    (hu : Continuous u) (hux : Continuous (partX u)) :
    |β * l2Inner (nonlocalT u) u| ≤
      (1 / 2 : ℝ) * dotH1NormSq u + (β ^ 2 / 2) * l2NormSq u := by
  obtain ⟨h1, h2⟩ := beta_nonlocalT_inner_bound 1 β one_pos hu hux
  linarith

/-- Differential $L^2(\Omega)$ energy inequality (`main.tex`:310):
from the $L^2$ energy identity `\label{eq:L2:1}` (`main.tex`:297) with $\alpha \le 0$ and
$\mu > 0$,
$$\frac{d}{dt} \|u(t)\|_{L^2(\Omega)}^2 + \mu \|\nabla u(t)\|_{L^2(\Omega)}^2 \le
\frac{\beta^2}{\mu} \|u(t)\|_{L^2(\Omega)}^2.$$ -/
theorem l2_energy_differential_ineq {u : ℝ × ℝ → ℝ} {dE μ α β : ℝ}
    (hμ : 0 < μ) (hα : α ≤ 0)
    (hper : IsXPeriodic u) (hbc : HasChannelDirichletBC u)
    (hu : Continuous u) (hux : Continuous (partX u)) (huy : Continuous (partY u))
    (hdiff_x : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, y)) x)
    (hdiff_y : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (x, s)) y)
    (hL2_id :
      (1 / 2 : ℝ) * dE + μ * dotH1NormSq u =
        -channelIntegral (fun z ↦ nonlocalT u z * partY u z * u z) +
          α * l2NormSq u - β * l2Inner (nonlocalT u) u) :
    dE + μ * dotH1NormSq u ≤ (β ^ 2 / μ) * l2NormSq u := by
  have hcancel :=
    (l2_nonlocal_convective_cancellation hper hbc hu hux huy hdiff_x hdiff_y).2
  obtain ⟨hb1, hb2⟩ := beta_nonlocalT_inner_bound μ β hμ hu hux
  have hbeta : -β * l2Inner (nonlocalT u) u ≤
      (μ / 2) * dotH1NormSq u + (β ^ 2 / (2 * μ)) * l2NormSq u := by
    have habs : -β * l2Inner (nonlocalT u) u ≤ |β * l2Inner (nonlocalT u) u| := by
      simpa [neg_mul] using neg_le_abs (β * l2Inner (nonlocalT u) u)
    exact le_trans habs (le_trans hb1 hb2)
  have hα_term : α * l2NormSq u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hα (l2NormSq_nonneg u)
  have hdiv : β ^ 2 / (2 * μ) = (β ^ 2 / μ) / 2 := by ring
  rw [hdiv] at hbeta
  linarith

/-- Integrated Grönwall $L^2(\Omega)$ energy estimate (equation `\label{estimateL2}`,
`main.tex`:313): if $E'(t) + c D(t) \le \gamma E(t)$ on $[0, T]$ with $c \ge 0$, $\gamma \ge 0$,
$E(0) \ge 0$, and $D(t) \ge 0$, then for every $t \in [0, T]$,
$$E(t) + c \int_0^t D(s) \, ds \le E(0) e^{\gamma t} \le E(0) e^{\gamma T}.$$ -/
theorem l2_energy_gronwall_bound {E E' D : ℝ → ℝ} {c γ T t : ℝ}
    (hc : 0 ≤ c) (hγ : 0 ≤ γ) (ht0 : 0 ≤ t) (htT : t ≤ T) (hE0 : 0 ≤ E 0)
    (hE_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt E (E' s) s)
    (hE'_cont : ContinuousOn E' (Icc (0 : ℝ) T))
    (hD_cont : ContinuousOn D (Icc (0 : ℝ) T))
    (hD_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ D s)
    (hineq : ∀ s ∈ Icc (0 : ℝ) T, E' s + c * D s ≤ γ * E s) :
    E t + c * (∫ s in (0 : ℝ)..t, D s) ≤ E 0 * Real.exp (γ * t) ∧
      E t + c * (∫ s in (0 : ℝ)..t, D s) ≤ E 0 * Real.exp (γ * T) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right htT
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) t) := fun s hs ↦
    (hE_deriv s (hsub hs)).continuousAt.continuousWithinAt
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-γ * s)) (Icc (0 : ℝ) t) :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-γ * s)).continuousOn
  have hFTC :
      ∫ s in (0 : ℝ)..t, Real.exp (-γ * s) * (E' s - γ * E s) =
        Real.exp (-γ * t) * E t - Real.exp (-γ * 0) * E 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0
      (hexp_cont.mul hE_cont) (fun s hs ↦ ?_) ?_
    · have hsT : s ∈ Icc (0 : ℝ) T := hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hd1 : HasDerivAt (fun r ↦ Real.exp (-γ * r)) (-γ * Real.exp (-γ * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (-γ)).exp using 1
        ring
      convert hd1.mul (hE_deriv s hsT) using 1
      ring
    · exact (hexp_cont.mul
        ((hE'_cont.mono hsub).sub (continuousOn_const.mul hE_cont))).intervalIntegrable_of_Icc ht0
  have hmono :
      (∫ s in (0 : ℝ)..t, Real.exp (-γ * s) * (E' s - γ * E s)) ≤
        ∫ s in (0 : ℝ)..t, (-c * Real.exp (-γ * t)) * D s := by
    refine intervalIntegral.integral_mono_on ht0
      ((hexp_cont.mul
        ((hE'_cont.mono hsub).sub (continuousOn_const.mul hE_cont))).intervalIntegrable_of_Icc ht0)
      ((continuousOn_const.mul (hD_cont.mono hsub)).intervalIntegrable_of_Icc ht0)
      fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) T := hsub hs
    have h1 : E' s - γ * E s ≤ -c * D s := by linarith [hineq s hsT]
    have h2 : Real.exp (-γ * s) * (E' s - γ * E s) ≤ Real.exp (-γ * s) * (-c * D s) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    have hexp_le : Real.exp (-γ * t) ≤ Real.exp (-γ * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have hcd : 0 ≤ c * D s := mul_nonneg hc (hD_nn s hsT)
    nlinarith
  rw [hFTC, intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero, one_mul] at hmono
  have hmul :
      Real.exp (γ * t) * (Real.exp (-γ * t) * E t - E 0) ≤
        Real.exp (γ * t) * ((-c * Real.exp (-γ * t)) * ∫ s in (0 : ℝ)..t, D s) :=
    mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos _))
  have hexp_cancel : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h1 : E t + c * (∫ s in (0 : ℝ)..t, D s) ≤ E 0 * Real.exp (γ * t) := by
    calc
      E t + c * (∫ s in (0 : ℝ)..t, D s)
        = (Real.exp (γ * t) * Real.exp (-γ * t)) * E t +
            c * (Real.exp (γ * t) * Real.exp (-γ * t)) * (∫ s in (0 : ℝ)..t, D s) := by
          rw [hexp_cancel, one_mul, mul_one]
      _ ≤ E 0 * Real.exp (γ * t) := by linarith
  have h2 : E 0 * Real.exp (γ * t) ≤ E 0 * Real.exp (γ * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hγ)) hE0
  exact ⟨h1, le_trans h1 h2⟩

/-- Specialization of `l2_energy_gronwall_bound` to $c = 1$, $\gamma \le 1$
(equation `\label{estimateL2}`, `main.tex`:313). -/
theorem l2_energy_gronwall_bound_unit {E E' D : ℝ → ℝ} {γ T t : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht0 : 0 ≤ t) (htT : t ≤ T) (hE0 : 0 ≤ E 0)
    (hE_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt E (E' s) s)
    (hE'_cont : ContinuousOn E' (Icc (0 : ℝ) T))
    (hD_cont : ContinuousOn D (Icc (0 : ℝ) T))
    (hD_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ D s)
    (hineq : ∀ s ∈ Icc (0 : ℝ) T, E' s + D s ≤ γ * E s) :
    E t + (∫ s in (0 : ℝ)..t, D s) ≤ E 0 * Real.exp T := by
  have h1 := (l2_energy_gronwall_bound zero_le_one hγ0 ht0 htT hE0 hE_deriv hE'_cont hD_cont hD_nn
    (fun s hs ↦ by simpa using hineq s hs)).2
  have hT0 : 0 ≤ T := le_trans ht0 htT
  have h2 : E 0 * Real.exp (γ * T) ≤ E 0 * Real.exp T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hE0
  linarith

/-- Global $L^2(\Omega)$ energy bound in the absence of Coriolis/rotation forcing ($\beta = 0$,
so $\gamma = 0$). -/
theorem l2_energy_gronwall_bound_beta_zero {E E' D : ℝ → ℝ} {μ T t : ℝ}
    (hμ : 0 ≤ μ) (ht0 : 0 ≤ t) (htT : t ≤ T) (hE0 : 0 ≤ E 0)
    (hE_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt E (E' s) s)
    (hE'_cont : ContinuousOn E' (Icc (0 : ℝ) T))
    (hD_cont : ContinuousOn D (Icc (0 : ℝ) T))
    (hD_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ D s)
    (hineq : ∀ s ∈ Icc (0 : ℝ) T, E' s + (2 * μ) * D s ≤ 0) :
    E t + (2 * μ) * (∫ s in (0 : ℝ)..t, D s) ≤ E 0 := by
  have h1 := (l2_energy_gronwall_bound (by positivity : 0 ≤ 2 * μ) le_rfl ht0 htT hE0
    hE_deriv hE'_cont hD_cont hD_nn (fun s hs ↦ by simpa using hineq s hs)).1
  simpa using h1

/-! ### $L^4$–$L^2$–$L^\infty$ Interpolation Inequalities and $\dot{H}^1$ Energy Estimates -/

/-- Horizontal integration by parts identity and raw $L^4$–$L^2$–$L^\infty$ interpolation bound for
$\partial_x u$ (equation `\label{interpolation:1}`, `main.tex`:327):
$$\|\partial_x u\|_{L^4(\Omega)}^4 = -3 \int_\Omega u (\partial_x u)^2 \partial_{xx} u \, dz \le
3 \|\partial_x u\|_{L^4(\Omega)}^2 \|\partial_{xx} u\|_{L^2(\Omega)} \|u\|_{L^\infty(\Omega)}.$$ -/
theorem partX_l4_interpolation_raw {u : ℝ × ℝ → ℝ}
    (hper : IsXPeriodic u) (hper_x : IsXPeriodic (partX u))
    (hu : Continuous u) (hux : Continuous (partX u)) (huxx : Continuous (partXX u))
    (hdiff_x : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, y)) x)
    (hdiff_xx : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partX u (s, y)) x) :
    l4NormPow4 (partX u) = -3 * channelIntegral (fun z ↦ u z * partX u z ^ 2 * partXX u z) ∧
      l4Norm (partX u) ^ 4 ≤
        3 * l4Norm (partX u) ^ 2 * l2Norm (partXX u) * linfNorm u := by
  have hid :
      l4NormPow4 (partX u) = -3 * channelIntegral (fun z ↦ u z * partX u z ^ 2 * partXX u z) := by
    rw [l4NormPow4_def,
      channelIntegral_eq_swap (by fun_prop : Continuous fun z ↦ partX u z ^ 4),
      channelIntegral_eq_swap (by fun_prop : Continuous fun z ↦ u z * partX u z ^ 2 * partXX u z),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hFTC :
        ∫ x in (0 : ℝ)..(2 * π),
            (partX u (x, y) ^ 4 + 3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y))) =
          u (2 * π, y) * partX u (2 * π, y) ^ 3 - u (0, y) * partX u (0, y) ^ 3 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ u (x, y) * partX u (x, y) ^ 3)
        (f' := fun x : ℝ ↦
          partX u (x, y) ^ 4 + 3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y)))
        (fun x _ ↦ ?_) ?_
      · have hdu : HasDerivAt (fun s ↦ u (s, y)) (partX u (x, y)) x := by
          rw [partX_def]; exact (hdiff_x x y).hasDerivAt
        have hdux : HasDerivAt (fun s ↦ partX u (s, y)) (partXX u (x, y)) x := by
          rw [partXX_def, partX_def]; exact (hdiff_xx x y).hasDerivAt
        convert hdu.mul (hdux.pow 3) using 1
        dsimp; ring
      · exact (by fun_prop : Continuous fun x : ℝ ↦
          partX u (x, y) ^ 4 +
            3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y))).intervalIntegrable
          (μ := volume) 0 (2 * π)
    rw [hper.eval_two_pi y, hper_x.eval_two_pi y, sub_self] at hFTC
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ partX u (x, y) ^ 4) volume 0 (2 * π) :=
      (by fun_prop : Continuous fun x : ℝ ↦ partX u (x, y) ^ 4).intervalIntegrable
        (μ := volume) 0 (2 * π)
    have hint2 :
        IntervalIntegrable (fun x : ℝ ↦ -3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y)))
          volume 0 (2 * π) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        -3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y))).intervalIntegrable
        (μ := volume) 0 (2 * π)
    have hrew :
        (fun x : ℝ ↦
          partX u (x, y) ^ 4 + 3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y))) =
          fun x : ℝ ↦
            partX u (x, y) ^ 4 - (-3 * (u (x, y) * partX u (x, y) ^ 2 * partXX u (x, y))) := by
      ext x; ring
    rw [hrew, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul] at hFTC
    linarith
  have hbound :
      l4Norm (partX u) ^ 4 ≤
        3 * l4Norm (partX u) ^ 2 * l2Norm (partXX u) * linfNorm u := by
    rw [pow_four_l4Norm]
    have hle := le_abs_self (-channelIntegral (fun z ↦ u z * partX u z ^ 2 * partXX u z))
    rw [abs_neg] at hle
    have hholder := abs_channelIntegral_linf_sq_mul_le hu hux huxx
    linarith
  exact ⟨hid, hbound⟩

/-- Cancelled horizontal $L^4$–$L^2$–$L^\infty$ interpolation inequality
(equation `\label{interpolation:1}`, `main.tex`:327):
$$\|\partial_x u\|_{L^4(\Omega)}^2 \le
3 \|\partial_{xx} u\|_{L^2(\Omega)} \|u\|_{L^\infty(\Omega)}.$$ -/
theorem partX_l4_interpolation {u : ℝ × ℝ → ℝ}
    (hper : IsXPeriodic u) (hper_x : IsXPeriodic (partX u))
    (hu : Continuous u) (hux : Continuous (partX u)) (huxx : Continuous (partXX u))
    (hdiff_x : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, y)) x)
    (hdiff_xx : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partX u (s, y)) x) :
    l4Norm (partX u) ^ 2 ≤ 3 * l2Norm (partXX u) * linfNorm u := by
  have hbdd : BddAbove ((fun z ↦ |u z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hu.abs).bddAbove
  rcases eq_or_lt_of_le (sq_nonneg (l4Norm (partX u))) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (by norm_num) (l2Norm_nonneg _)) (linfNorm_nonneg hbdd)
  · have hraw := (partX_l4_interpolation_raw hper hper_x hu hux huxx hdiff_x hdiff_xx).2
    have hfac :
        l4Norm (partX u) ^ 2 *
          (3 * l2Norm (partXX u) * linfNorm u - l4Norm (partX u) ^ 2) ≥ 0 := by
      linarith [show l4Norm (partX u) ^ 4 = l4Norm (partX u) ^ 2 * l4Norm (partX u) ^ 2 by ring]
    linarith [nonneg_of_mul_nonneg_right hfac hpos]

/-- Vertical integration by parts identity and raw $L^4$–$L^2$–$L^\infty$ interpolation bound for
$\partial_y u$ (equation `\label{interpolation:2}`, `main.tex`:331):
$$\|\partial_y u\|_{L^4(\Omega)}^4 = -3 \int_\Omega u (\partial_y u)^2 \partial_{yy} u \, dz \le
3 \|\partial_y u\|_{L^4(\Omega)}^2 \|\partial_{yy} u\|_{L^2(\Omega)} \|u\|_{L^\infty(\Omega)}.$$ -/
theorem partY_l4_interpolation_raw {u : ℝ × ℝ → ℝ}
    (hbc : HasChannelDirichletBC u)
    (hu : Continuous u) (huy : Continuous (partY u)) (huyy : Continuous (partYY u))
    (hdiff_y : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (x, s)) y)
    (hdiff_yy : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partY u (x, s)) y) :
    l4NormPow4 (partY u) = -3 * channelIntegral (fun z ↦ u z * partY u z ^ 2 * partYY u z) ∧
      l4Norm (partY u) ^ 4 ≤
        3 * l4Norm (partY u) ^ 2 * l2Norm (partYY u) * linfNorm u := by
  have hid :
      l4NormPow4 (partY u) = -3 * channelIntegral (fun z ↦ u z * partY u z ^ 2 * partYY u z) := by
    simp only [l4NormPow4_def, channelIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hFTC :
        ∫ y in (0 : ℝ)..1,
            (partY u (x, y) ^ 4 + 3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y))) =
          u (x, 1) * partY u (x, 1) ^ 3 - u (x, 0) * partY u (x, 0) ^ 3 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ u (x, y) * partY u (x, y) ^ 3)
        (f' := fun y : ℝ ↦
          partY u (x, y) ^ 4 + 3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y)))
        (fun y _ ↦ ?_) ?_
      · have hdu : HasDerivAt (fun s ↦ u (x, s)) (partY u (x, y)) y := by
          rw [partY_def]; exact (hdiff_y x y).hasDerivAt
        have hduy : HasDerivAt (fun s ↦ partY u (x, s)) (partYY u (x, y)) y := by
          rw [partYY_def, partY_def]; exact (hdiff_yy x y).hasDerivAt
        convert hdu.mul (hduy.pow 3) using 1
        dsimp; ring
      · exact (by fun_prop : Continuous fun y : ℝ ↦
          partY u (x, y) ^ 4 +
            3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y))).intervalIntegrable
          (μ := volume) 0 1
    rw [hbc.eval_one x, hbc.eval_zero x] at hFTC
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ partY u (x, y) ^ 4) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ partY u (x, y) ^ 4).intervalIntegrable
        (μ := volume) 0 1
    have hint2 :
        IntervalIntegrable (fun y : ℝ ↦ -3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y)))
          volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦
        -3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y))).intervalIntegrable
        (μ := volume) 0 1
    have hrew :
        (fun y : ℝ ↦
          partY u (x, y) ^ 4 + 3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y))) =
          fun y : ℝ ↦
            partY u (x, y) ^ 4 - (-3 * (u (x, y) * partY u (x, y) ^ 2 * partYY u (x, y))) := by
      ext y; ring
    rw [hrew, intervalIntegral.integral_sub hint1 hint2] at hFTC
    linarith
  have hbound :
      l4Norm (partY u) ^ 4 ≤
        3 * l4Norm (partY u) ^ 2 * l2Norm (partYY u) * linfNorm u := by
    rw [pow_four_l4Norm]
    have hle := le_abs_self (-channelIntegral (fun z ↦ u z * partY u z ^ 2 * partYY u z))
    rw [abs_neg] at hle
    have hholder := abs_channelIntegral_linf_sq_mul_le hu huy huyy
    linarith
  exact ⟨hid, hbound⟩

/-- Cancelled vertical $L^4$–$L^2$–$L^\infty$ interpolation inequality
(equation `\label{interpolation:2}`, `main.tex`:331):
$$\|\partial_y u\|_{L^4(\Omega)}^2 \le
3 \|\partial_{yy} u\|_{L^2(\Omega)} \|u\|_{L^\infty(\Omega)}.$$ -/
theorem partY_l4_interpolation {u : ℝ × ℝ → ℝ}
    (hbc : HasChannelDirichletBC u)
    (hu : Continuous u) (huy : Continuous (partY u)) (huyy : Continuous (partYY u))
    (hdiff_y : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (x, s)) y)
    (hdiff_yy : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partY u (x, s)) y) :
    l4Norm (partY u) ^ 2 ≤ 3 * l2Norm (partYY u) * linfNorm u := by
  have hbdd : BddAbove ((fun z ↦ |u z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hu.abs).bddAbove
  rcases eq_or_lt_of_le (sq_nonneg (l4Norm (partY u))) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (by norm_num) (l2Norm_nonneg _)) (linfNorm_nonneg hbdd)
  · have hraw := (partY_l4_interpolation_raw hbc hu huy huyy hdiff_y hdiff_yy).2
    have hfac :
        l4Norm (partY u) ^ 2 *
          (3 * l2Norm (partYY u) * linfNorm u - l4Norm (partY u) ^ 2) ≥ 0 := by
      linarith [show l4Norm (partY u) ^ 4 = l4Norm (partY u) ^ 2 * l4Norm (partY u) ^ 2 by ring]
    linarith [nonneg_of_mul_nonneg_right hfac hpos]

/-- For $u$ satisfying the second-derivative integration by parts identity
$(\partial_{xx} u, \partial_{yy} u)_{L^2} = \|\partial_{xy} u\|_{L^2}^2$, the squared $L^2(\Omega)$
norm of the Laplacian equals the homogeneous $\dot{H}^2(\Omega)$ norm squared (`main.tex`:215, 335):
$$\|\Delta u\|_{L^2(\Omega)}^2 = \|\partial_{xx} u\|_{L^2(\Omega)}^2 +
2 \|\partial_{xy} u\|_{L^2(\Omega)}^2 + \|\partial_{yy} u\|_{L^2(\Omega)}^2 =
\|u\|_{\dot{H}^2(\Omega)}^2.$$ -/
theorem l2NormSq_laplacian2D_eq_dotH2NormSq {u : ℝ × ℝ → ℝ}
    (huxx : Continuous (partXX u)) (huyy : Continuous (partYY u))
    (hmixed : l2Inner (partXX u) (partYY u) = l2NormSq (partXY u)) :
    l2NormSq (laplacian2D u) = dotH2NormSq u := by
  rw [l2NormSq_def, dotH2NormSq_def]
  have hexp :
      (fun z : ℝ × ℝ ↦ laplacian2D u z ^ 2) =
        fun z : ℝ × ℝ ↦
          (partXX u z ^ 2 + 2 * (partXX u z * partYY u z)) + partYY u z ^ 2 := by
    ext z; rw [laplacian2D_def]; ring
  have hc12 : Continuous fun z ↦ partXX u z ^ 2 + 2 * (partXX u z * partYY u z) := by fun_prop
  have hc1 : Continuous fun z ↦ partXX u z ^ 2 := by fun_prop
  have hc2 : Continuous fun z ↦ 2 * (partXX u z * partYY u z) := by fun_prop
  have hc3 : Continuous fun z ↦ partYY u z ^ 2 := by fun_prop
  rw [hexp, channelIntegral_add hc12 hc3, channelIntegral_add hc1 hc2,
    channelIntegral_const_mul, ← l2NormSq_def, ← l2Inner_def, ← l2NormSq_def, hmixed]

theorem l2Norm_partXX_le_l2Norm_laplacian2D {u : ℝ × ℝ → ℝ}
    (huxx : Continuous (partXX u)) (huyy : Continuous (partYY u))
    (hmixed : l2Inner (partXX u) (partYY u) = l2NormSq (partXY u)) :
    l2Norm (partXX u) ≤ l2Norm (laplacian2D u) := by
  simp only [l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSq_laplacian2D_eq_dotH2NormSq huxx huyy hmixed, dotH2NormSq_def]
  linarith [l2NormSq_nonneg (partXY u), l2NormSq_nonneg (partYY u)]

theorem l2Norm_partYY_le_l2Norm_laplacian2D {u : ℝ × ℝ → ℝ}
    (huxx : Continuous (partXX u)) (huyy : Continuous (partYY u))
    (hmixed : l2Inner (partXX u) (partYY u) = l2NormSq (partXY u)) :
    l2Norm (partYY u) ≤ l2Norm (laplacian2D u) := by
  simp only [l2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSq_laplacian2D_eq_dotH2NormSq huxx huyy hmixed, dotH2NormSq_def]
  linarith [l2NormSq_nonneg (partXX u), l2NormSq_nonneg (partXY u)]

theorem l2Norm_partX_le_sqrt_dotH1NormSq (u : ℝ × ℝ → ℝ) :
    l2Norm (partX u) ≤ Real.sqrt (dotH1NormSq u) := by
  rw [l2Norm_def, dotH1NormSq_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (l2NormSq_nonneg _))

theorem l2Norm_partY_le_sqrt_dotH1NormSq (u : ℝ × ℝ → ℝ) :
    l2Norm (partY u) ≤ Real.sqrt (dotH1NormSq u) := by
  rw [l2Norm_def, dotH1NormSq_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (l2NormSq_nonneg _))

/-- Bound on the nonlinear convective terms
$I_1 + I_2 = \int_\Omega Tu \, \partial_y u \, \Delta u \, dz -
\int_\Omega u \, \partial_x u \, \Delta u \, dz$
in the $\dot{H}^1(\Omega)$ energy evolution (equations `\label{i1i2}` and `\label{i1i2:final}`,
`main.tex`:322–338):
$$|I_1 + I_2| \le
\left(3 \|u\|_{L^\infty(\Omega)} + \frac{1}{2} \|u\|_{L^\infty(\Omega)}^2\right)
\|\Delta u\|_{L^2(\Omega)}^2 + \frac{1}{2} \|\nabla u\|_{L^2(\Omega)}^2.$$ -/
theorem convective_dotH1_bound {u : ℝ × ℝ → ℝ}
    (hper : IsXPeriodic u) (hper_x : IsXPeriodic (partX u))
    (hbc : HasChannelDirichletBC u)
    (hu : Continuous u) (hux : Continuous (partX u)) (huy : Continuous (partY u))
    (huxx : Continuous (partXX u)) (huyy : Continuous (partYY u))
    (hdiff_x : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, y)) x)
    (hdiff_xx : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partX u (s, y)) x)
    (hdiff_y : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (x, s)) y)
    (hdiff_yy : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partY u (x, s)) y)
    (hmixed : l2Inner (partXX u) (partYY u) = l2NormSq (partXY u)) :
    let I₁ := channelIntegral (fun z ↦ nonlocalT u z * partY u z * laplacian2D u z)
    let I₂ := -channelIntegral (fun z ↦ u z * partX u z * laplacian2D u z)
    |I₁ + I₂| ≤
      l4Norm (partX u) * l4Norm (partY u) * l2Norm (laplacian2D u) +
        linfNorm u * l2Norm (partX u) * l2Norm (laplacian2D u) ∧
      |I₁ + I₂| ≤
        (3 * linfNorm u + (1 / 2 : ℝ) * linfNorm u ^ 2) * l2NormSq (laplacian2D u) +
          (1 / 2 : ℝ) * dotH1NormSq u := by
  intro I₁ I₂
  have hbdd : BddAbove ((fun z ↦ |u z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hu.abs).bddAbove
  have hlinf_nn : 0 ≤ linfNorm u := linfNorm_nonneg hbdd
  have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
  have hlap : Continuous (laplacian2D u) := by
    have heq : laplacian2D u = fun z ↦ partXX u z + partYY u z := by
      ext z; exact laplacian2D_def u z
    rw [heq]; fun_prop
  have hI1 : |I₁| ≤ l4Norm (partX u) * l4Norm (partY u) * l2Norm (laplacian2D u) := by
    refine le_trans (abs_channelIntegral_mul_three_le_l4_l4_l2 hT huy hlap) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (l4Norm_nonlocalT_le_l4Norm_partX hux) (l4Norm_nonneg _))
      (l2Norm_nonneg _)
  have hI2 : |I₂| ≤ linfNorm u * l2Norm (partX u) * l2Norm (laplacian2D u) := by
    dsimp [I₂]; rw [abs_neg]; exact abs_channelIntegral_linf_mul_le hu hux hlap
  have hstep1 :
      |I₁ + I₂| ≤
        l4Norm (partX u) * l4Norm (partY u) * l2Norm (laplacian2D u) +
          linfNorm u * l2Norm (partX u) * l2Norm (laplacian2D u) :=
    le_trans (abs_add_le I₁ I₂) (add_le_add hI1 hI2)
  have h_interp_x : l4Norm (partX u) ^ 2 ≤ 3 * l2Norm (laplacian2D u) * linfNorm u :=
    le_trans (partX_l4_interpolation hper hper_x hu hux huxx hdiff_x hdiff_xx)
      (mul_le_mul_of_nonneg_right
        (by linarith [l2Norm_partXX_le_l2Norm_laplacian2D huxx huyy hmixed]) hlinf_nn)
  have h_interp_y : l4Norm (partY u) ^ 2 ≤ 3 * l2Norm (laplacian2D u) * linfNorm u :=
    le_trans (partY_l4_interpolation hbc hu huy huyy hdiff_y hdiff_yy)
      (mul_le_mul_of_nonneg_right
        (by linarith [l2Norm_partYY_le_l2Norm_laplacian2D huxx huyy hmixed]) hlinf_nn)
  have hprod_l4 :
      l4Norm (partX u) * l4Norm (partY u) ≤ 3 * linfNorm u * l2Norm (laplacian2D u) := by
    have h3_nn : 0 ≤ 3 * l2Norm (laplacian2D u) * linfNorm u :=
      mul_nonneg (mul_nonneg (by norm_num) (l2Norm_nonneg _)) hlinf_nn
    have h3'_nn : 0 ≤ 3 * linfNorm u * l2Norm (laplacian2D u) := by linarith
    have hsq_le :
        (l4Norm (partX u) * l4Norm (partY u)) ^ 2 ≤
          (3 * linfNorm u * l2Norm (laplacian2D u)) ^ 2 := by
      calc
        (l4Norm (partX u) * l4Norm (partY u)) ^ 2
          = l4Norm (partX u) ^ 2 * l4Norm (partY u) ^ 2 := by ring
        _ ≤ (3 * l2Norm (laplacian2D u) * linfNorm u) *
              (3 * l2Norm (laplacian2D u) * linfNorm u) :=
            mul_le_mul h_interp_x h_interp_y (sq_nonneg _) h3_nn
        _ = (3 * linfNorm u * l2Norm (laplacian2D u)) ^ 2 := by ring
    rw [← Real.sqrt_sq (mul_nonneg (l4Norm_nonneg _) (l4Norm_nonneg _)),
      ← Real.sqrt_sq h3'_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hterm1 :
      l4Norm (partX u) * l4Norm (partY u) * l2Norm (laplacian2D u) ≤
        3 * linfNorm u * l2NormSq (laplacian2D u) := by
    have hmul := mul_le_mul_of_nonneg_right hprod_l4 (l2Norm_nonneg (laplacian2D u))
    have hsq :
        3 * linfNorm u * l2Norm (laplacian2D u) * l2Norm (laplacian2D u) =
          3 * linfNorm u * l2NormSq (laplacian2D u) := by
      rw [← sq_l2Norm (laplacian2D u)]; ring
    linarith
  have hterm2 :
      linfNorm u * l2Norm (partX u) * l2Norm (laplacian2D u) ≤
        (1 / 2 : ℝ) * linfNorm u ^ 2 * l2NormSq (laplacian2D u) +
          (1 / 2 : ℝ) * dotH1NormSq u := by
    have hyoung : 0 ≤ (linfNorm u * l2Norm (laplacian2D u) - l2Norm (partX u)) ^ 2 := sq_nonneg _
    have hexp :
        (linfNorm u * l2Norm (laplacian2D u) - l2Norm (partX u)) ^ 2 =
          linfNorm u ^ 2 * l2Norm (laplacian2D u) ^ 2 -
            2 * (linfNorm u * l2Norm (partX u) * l2Norm (laplacian2D u)) +
            l2Norm (partX u) ^ 2 := by ring
    rw [hexp, sq_l2Norm, sq_l2Norm] at hyoung
    have hgrad : l2NormSq (partX u) ≤ dotH1NormSq u := by
      rw [dotH1NormSq_def]; exact le_add_of_nonneg_right (l2NormSq_nonneg _)
    linarith
  exact ⟨hstep1, by linarith⟩

/-- Bound on the linear damping term $I_3 = -\alpha \int_\Omega u \Delta u \, dz$ in the
$\dot{H}^1(\Omega)$ energy evolution (equation `\label{i3:final}`, `main.tex`:341):
for every $\epsilon > 0$,
$$|I_3| \le |\alpha| \|\Delta u\|_{L^2(\Omega)} \|u\|_{L^2(\Omega)} \le
\frac{\epsilon}{2} \|\Delta u\|_{L^2(\Omega)}^2 +
\frac{|\alpha|^2}{2\epsilon} \|u\|_{L^2(\Omega)}^2.$$ -/
theorem linear_alpha_dotH1_bound {u : ℝ × ℝ → ℝ} (α ε : ℝ) (hε : 0 < ε)
    (hu : Continuous u) (hlap : Continuous (laplacian2D u)) :
    |-α * l2Inner u (laplacian2D u)| ≤ |α| * l2Norm (laplacian2D u) * l2Norm u ∧
      |α| * l2Norm (laplacian2D u) * l2Norm u ≤
        (ε / 2) * l2NormSq (laplacian2D u) + (|α| ^ 2 / (2 * ε)) * l2NormSq u := by
  have h1 : |-α * l2Inner u (laplacian2D u)| ≤ |α| * l2Norm (laplacian2D u) * l2Norm u := by
    rw [abs_mul, abs_neg, mul_assoc, l2Inner_comm]
    exact mul_le_mul_of_nonneg_left (abs_l2Inner_le_l2Norm_mul hlap hu) (abs_nonneg α)
  have hyoung := young_mul_le (c := |α|) (a := l2Norm (laplacian2D u)) (b := l2Norm u) hε
  rw [sq_l2Norm, sq_l2Norm] at hyoung
  exact ⟨h1, hyoung⟩

/-- Bound on the nonlocal linear dispersion term $I_4 = \beta \int_\Omega Tu \, \Delta u \, dz$ in
the $\dot{H}^1(\Omega)$ energy evolution (equation `\label{i4:final}`, `main.tex`:342):
for every $\epsilon > 0$,
$$|I_4| \le |\beta| \|Tu\|_{L^2(\Omega)} \|\Delta u\|_{L^2(\Omega)} \le
\frac{\epsilon}{2} \|\Delta u\|_{L^2(\Omega)}^2 +
\frac{|\beta|^2}{2\epsilon} \|\nabla u\|_{L^2(\Omega)}^2.$$ -/
theorem linear_beta_dotH1_bound {u : ℝ × ℝ → ℝ} (β ε : ℝ) (hε : 0 < ε)
    (hux : Continuous (partX u)) (hlap : Continuous (laplacian2D u)) :
    |β * l2Inner (nonlocalT u) (laplacian2D u)| ≤
      |β| * l2Norm (nonlocalT u) * l2Norm (laplacian2D u) ∧
      |β| * l2Norm (nonlocalT u) * l2Norm (laplacian2D u) ≤
        (ε / 2) * l2NormSq (laplacian2D u) + (|β| ^ 2 / (2 * ε)) * dotH1NormSq u := by
  have hT : Continuous (nonlocalT u) := continuous_nonlocalT hux
  have h1 :
      |β * l2Inner (nonlocalT u) (laplacian2D u)| ≤
        |β| * l2Norm (nonlocalT u) * l2Norm (laplacian2D u) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_l2Inner_le_l2Norm_mul hT hlap) (abs_nonneg β)
  have h2 :
      |β| * l2Norm (nonlocalT u) * l2Norm (laplacian2D u) ≤
        |β| * l2Norm (laplacian2D u) * Real.sqrt (dotH1NormSq u) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l2Norm_nonlocalT_le_dotH1Norm hux) (abs_nonneg β))
      (l2Norm_nonneg (laplacian2D u))
    linarith
  have hyoung := young_mul_le (c := |β|) (a := l2Norm (laplacian2D u))
    (b := Real.sqrt (dotH1NormSq u)) hε
  rw [sq_l2Norm, Real.sq_sqrt (dotH1NormSq_nonneg u)] at hyoung
  exact ⟨h1, le_trans h2 hyoung⟩

/-- Collected $\dot{H}^1(\Omega)$ differential energy inequality (equation (25),
`main.tex`:347):
$$\frac{1}{2} \frac{d}{dt} \|\nabla u\|_{L^2}^2 + \|\Delta u\|_{L^2}^2 \le
\left(3 \|u\|_{L^\infty} + \frac{1}{2} \|u\|_{L^\infty}^2 + \epsilon\right) \|\Delta u\|_{L^2}^2 +
\left(\frac{1}{2} + \frac{|\beta|^2}{2\epsilon}\right) \|\nabla u\|_{L^2}^2 +
\frac{|\alpha|^2}{2\epsilon} \|u\|_{L^2}^2.$$ -/
theorem dotH1_energy_differential_ineq {u : ℝ × ℝ → ℝ} {dH1 α β ε : ℝ} (hε : 0 < ε)
    (hper : IsXPeriodic u) (hper_x : IsXPeriodic (partX u))
    (hbc : HasChannelDirichletBC u)
    (hu : Continuous u) (hux : Continuous (partX u)) (huy : Continuous (partY u))
    (huxx : Continuous (partXX u)) (huyy : Continuous (partYY u))
    (hdiff_x : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, y)) x)
    (hdiff_xx : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partX u (s, y)) x)
    (hdiff_y : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ u (x, s)) y)
    (hdiff_yy : ∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ partY u (x, s)) y)
    (hmixed : l2Inner (partXX u) (partYY u) = l2NormSq (partXY u))
    (hH1_id :
      (1 / 2 : ℝ) * dH1 + l2NormSq (laplacian2D u) =
        channelIntegral (fun z ↦ nonlocalT u z * partY u z * laplacian2D u z) -
          channelIntegral (fun z ↦ u z * partX u z * laplacian2D u z) -
          α * l2Inner u (laplacian2D u) +
          β * l2Inner (nonlocalT u) (laplacian2D u)) :
    (1 / 2 : ℝ) * dH1 + l2NormSq (laplacian2D u) ≤
      (3 * linfNorm u + (1 / 2 : ℝ) * linfNorm u ^ 2 + ε) * l2NormSq (laplacian2D u) +
        ((1 / 2 : ℝ) + |β| ^ 2 / (2 * ε)) * dotH1NormSq u +
        (|α| ^ 2 / (2 * ε)) * l2NormSq u := by
  have hlap : Continuous (laplacian2D u) := by
    have heq : laplacian2D u = fun z ↦ partXX u z + partYY u z := by
      ext z; exact laplacian2D_def u z
    rw [heq]; fun_prop
  have h12 := (convective_dotH1_bound hper hper_x hbc hu hux huy huxx huyy
    hdiff_x hdiff_xx hdiff_y hdiff_yy hmixed).2
  obtain ⟨ha1, ha2⟩ := linear_alpha_dotH1_bound α ε hε hu hlap
  obtain ⟨hb1, hb2⟩ := linear_beta_dotH1_bound β ε hε hux hlap
  have hI12 :
      channelIntegral (fun z ↦ nonlocalT u z * partY u z * laplacian2D u z) -
          channelIntegral (fun z ↦ u z * partX u z * laplacian2D u z) ≤
        (3 * linfNorm u + (1 / 2 : ℝ) * linfNorm u ^ 2) * l2NormSq (laplacian2D u) +
          (1 / 2 : ℝ) * dotH1NormSq u :=
    le_trans (by simpa [sub_eq_add_neg] using
      le_abs_self (channelIntegral (fun z ↦ nonlocalT u z * partY u z * laplacian2D u z) +
        -channelIntegral (fun z ↦ u z * partX u z * laplacian2D u z))) h12
  have hI3 := le_trans (le_abs_self _) (le_trans ha1 ha2)
  have hI4 := le_trans (le_abs_self _) (le_trans hb1 hb2)
  linarith

/-- Small-$L^\infty$ absorption step in the $\dot{H}^1(\Omega)$ energy estimate (equation (26),
`main.tex`:351): when $\|u\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$ and
$3 \|u_0\|_{L^\infty(\Omega)} + \frac{1}{2} \|u_0\|_{L^\infty(\Omega)}^2 + \epsilon \le
\frac{1}{2}$, we obtain
$$\frac{1}{2} \frac{d}{dt} \|\nabla u\|_{L^2}^2 + \frac{1}{2} \|\Delta u\|_{L^2}^2 \le
\left(\frac{1}{2} + \frac{|\beta|^2}{2\epsilon}\right) \|\nabla u\|_{L^2}^2 +
\frac{|\alpha|^2}{2\epsilon} \|u\|_{L^2}^2.$$ -/
theorem dotH1_energy_small_linf_ineq {u u₀ : ℝ × ℝ → ℝ} {dH1 α β ε : ℝ}
    (hu : Continuous u)
    (hdecay : linfNorm u ≤ linfNorm u₀)
    (hsmall : 3 * linfNorm u₀ + (1 / 2 : ℝ) * linfNorm u₀ ^ 2 + ε ≤ 1 / 2)
    (hdiff_ineq :
      (1 / 2 : ℝ) * dH1 + l2NormSq (laplacian2D u) ≤
        (3 * linfNorm u + (1 / 2 : ℝ) * linfNorm u ^ 2 + ε) * l2NormSq (laplacian2D u) +
          ((1 / 2 : ℝ) + |β| ^ 2 / (2 * ε)) * dotH1NormSq u +
          (|α| ^ 2 / (2 * ε)) * l2NormSq u) :
    (1 / 2 : ℝ) * dH1 + (1 / 2 : ℝ) * l2NormSq (laplacian2D u) ≤
      ((1 / 2 : ℝ) + |β| ^ 2 / (2 * ε)) * dotH1NormSq u +
        (|α| ^ 2 / (2 * ε)) * l2NormSq u := by
  have hbdd : BddAbove ((fun z ↦ |u z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hu.abs).bddAbove
  have hsq_le : linfNorm u ^ 2 ≤ linfNorm u₀ ^ 2 :=
    pow_le_pow_left₀ (linfNorm_nonneg hbdd) hdecay 2
  have hcoeff : 3 * linfNorm u + (1 / 2 : ℝ) * linfNorm u ^ 2 + ε ≤ 1 / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (l2NormSq_nonneg (laplacian2D u))
  linarith

/-- Integrated $\dot{H}^1(\Omega)$ and $L^2(0, T; \dot{H}^2(\Omega))$ a priori bound (equation
(27), `main.tex`:355–356):
integrating $\frac{1}{2} H'(s) + \frac{1}{2} D_2(s) \le C_\beta H(s) + C_\alpha E(s)$ over
$s \in [0, t] \subseteq [0, T]$ and combining with the $L^2$ Grönwall bounds
$\int_0^t H(s) \, ds \le E_0 e^T$ and $E(s) \le E_0 e^T$ yields
$$H(t) + \int_0^t D_2(s) \, ds \le
H(0) + 2 C_\beta \int_0^t H(s) \, ds + 2 C_\alpha \int_0^t E(s) \, ds \le
H(0) + 2 C_\beta E_0 e^T + 2 C_\alpha E_0 e^T T.$$ -/
theorem dotH1_energy_integrated_bound {H H' D₂ E : ℝ → ℝ} {Cβ Cα E₀ T t : ℝ}
    (hCβ : 0 ≤ Cβ) (hCα : 0 ≤ Cα) (ht0 : 0 ≤ t) (htT : t ≤ T) (hE₀ : 0 ≤ E₀)
    (hH_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt H (H' s) s)
    (hH'_cont : ContinuousOn H' (Icc (0 : ℝ) T))
    (hD2_cont : ContinuousOn D₂ (Icc (0 : ℝ) T))
    (hE_cont : ContinuousOn E (Icc (0 : ℝ) T))
    (hineq : ∀ s ∈ Icc (0 : ℝ) T,
      (1 / 2 : ℝ) * H' s + (1 / 2 : ℝ) * D₂ s ≤ Cβ * H s + Cα * E s)
    (hH_int_le : (∫ s in (0 : ℝ)..t, H s) ≤ E₀ * Real.exp T)
    (hE_le : ∀ s ∈ Icc (0 : ℝ) T, E s ≤ E₀ * Real.exp T) :
    H t + (∫ s in (0 : ℝ)..t, D₂ s) ≤
      H 0 + 2 * Cβ * (∫ s in (0 : ℝ)..t, H s) + 2 * Cα * (∫ s in (0 : ℝ)..t, E s) ∧
      H t + (∫ s in (0 : ℝ)..t, D₂ s) ≤
        H 0 + 2 * Cβ * E₀ * Real.exp T + 2 * Cα * E₀ * Real.exp T * T := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right htT
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) t) := fun s hs ↦
    (hH_deriv s (hsub hs)).continuousAt.continuousWithinAt
  have hH'_int : IntervalIntegrable H' volume 0 t :=
    (hH'_cont.mono hsub).intervalIntegrable_of_Icc ht0
  have hD2_int : IntervalIntegrable D₂ volume 0 t :=
    (hD2_cont.mono hsub).intervalIntegrable_of_Icc ht0
  have hH_int : IntervalIntegrable H volume 0 t := hH_cont.intervalIntegrable_of_Icc ht0
  have hE_int : IntervalIntegrable E volume 0 t :=
    (hE_cont.mono hsub).intervalIntegrable_of_Icc ht0
  have hFTC : ∫ s in (0 : ℝ)..t, H' s = H t - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hH_cont
      (fun s hs ↦ hH_deriv s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩)) hH'_int
  have hmono :
      (∫ s in (0 : ℝ)..t, (H' s + D₂ s)) ≤
        ∫ s in (0 : ℝ)..t, ((2 * Cβ) * H s + (2 * Cα) * E s) :=
    intervalIntegral.integral_mono_on ht0 (hH'_int.add hD2_int)
      ((hH_int.const_mul (2 * Cβ)).add (hE_int.const_mul (2 * Cα))) fun s hs ↦ by
        linarith [hineq s (hsub hs)]
  rw [intervalIntegral.integral_add hH'_int hD2_int,
    intervalIntegral.integral_add (hH_int.const_mul (2 * Cβ)) (hE_int.const_mul (2 * Cα)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC] at hmono
  have h1 :
      H t + (∫ s in (0 : ℝ)..t, D₂ s) ≤
        H 0 + 2 * Cβ * (∫ s in (0 : ℝ)..t, H s) + 2 * Cα * (∫ s in (0 : ℝ)..t, E s) := by
    linarith
  have hE_int_le : (∫ s in (0 : ℝ)..t, E s) ≤ E₀ * Real.exp T * T := by
    have hm : (∫ s in (0 : ℝ)..t, E s) ≤ ∫ _s in (0 : ℝ)..t, (E₀ * Real.exp T) :=
      intervalIntegral.integral_mono_on ht0 hE_int intervalIntegrable_const
        fun s hs ↦ hE_le s (hsub hs)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    have hmul : t * (E₀ * Real.exp T) ≤ T * (E₀ * Real.exp T) :=
      mul_le_mul_of_nonneg_right htT (mul_nonneg hE₀ (le_of_lt (Real.exp_pos T)))
    linarith
  exact ⟨h1, by nlinarith⟩

/-! ### Uniqueness Estimate for the Difference of Two Solutions -/

/-- Linearity of the nonlocal vertical integration operator $T$ on a difference $u - w$
(`main.tex`:360):
$$T(u - w)(x, y) = Tu(x, y) - Tw(x, y).$$ -/
theorem nonlocalT_sub {u w : ℝ × ℝ → ℝ} (z : ℝ × ℝ)
    (hux : Continuous fun ξ ↦ partX u (z.1, ξ))
    (hwx : Continuous fun ξ ↦ partX w (z.1, ξ))
    (hdiff_u : ∀ ξ : ℝ, DifferentiableAt ℝ (fun s ↦ u (s, ξ)) z.1)
    (hdiff_w : ∀ ξ : ℝ, DifferentiableAt ℝ (fun s ↦ w (s, ξ)) z.1) :
    nonlocalT (fun p ↦ u p - w p) z = nonlocalT u z - nonlocalT w z := by
  simp only [nonlocalT_def]
  have hcongr :
      (fun ξ : ℝ ↦ partX (fun p ↦ u p - w p) (z.1, ξ)) =
        fun ξ : ℝ ↦ partX u (z.1, ξ) - partX w (z.1, ξ) := by
    ext ξ; simp only [partX_def]; exact deriv_sub (hdiff_u ξ) (hdiff_w ξ)
  rw [hcongr]
  exact intervalIntegral.integral_sub
    (hux.intervalIntegrable (μ := volume) 0 z.2)
    (hwx.intervalIntegrable (μ := volume) 0 z.2)

/-- Pointwise PDE identity satisfied by the difference $U = u - w$ of two solutions $u$ and $w$ of
the atmospheric wave equation (`main.tex`:360):
$$U_t = -u U_x + TU \, u_y - U w_x + Tw \, U_y + \mu \Delta U + \alpha U - \beta TU.$$ -/
theorem difference_pde_identity {μ α β : ℝ} {u₀ w₀ : ℝ × ℝ → ℝ}
    {u w : ℝ → ℝ × ℝ → ℝ}
    (hu : IsAtmosphericWaveSolution μ α β u₀ u)
    (hw : IsAtmosphericWaveSolution μ α β w₀ w)
    {t : ℝ} (ht : 0 ≤ t) {z : ℝ × ℝ} (hz : z ∈ closedChannelDomain) :
    (partT u t z - partT w t z) =
      -u t z * (partX (u t) z - partX (w t) z) +
        (nonlocalT (u t) z - nonlocalT (w t) z) * partY (u t) z -
        (u t z - w t z) * partX (w t) z +
        nonlocalT (w t) z * (partY (u t) z - partY (w t) z) +
        μ * (laplacian2D (u t) z - laplacian2D (w t) z) +
        α * (u t z - w t z) -
        β * (nonlocalT (u t) z - nonlocalT (w t) z) := by
  have hpde_u := hu.pde t ht z hz
  have hpde_w := hw.pde t ht z hz
  have hu' :
      partT u t z =
        -u t z * partX (u t) z + nonlocalT (u t) z * partY (u t) z +
          μ * laplacian2D (u t) z + α * u t z - β * nonlocalT (u t) z := by linarith
  have hw' :
      partT w t z =
        -w t z * partX (w t) z + nonlocalT (w t) z * partY (w t) z +
          μ * laplacian2D (w t) z + α * w t z - β * nonlocalT (w t) z := by linarith
  rw [hu', hw']
  ring

/-- From the difference $L^2(\Omega)$ differential inequality (`main.tex`:364):
$$\frac{d}{dt} \|U\|_{L^2}^2 \le -\|\nabla U\|_{L^2}^2 +
\|U\|_{L^2} \|\nabla U\|_{L^2} (\|u\|_{L^\infty} + \|w\|_{L^\infty}) +
\|\partial_y U\|_{L^2} \|TU\|_{L^2} \|u\|_{L^\infty} +
2 \|U\|_{L^2} \|\partial_x U\|_{L^2} \|w\|_{L^\infty},$$
if $\|u\|_{L^\infty} \le 1$, then absorbing the gradient terms yields a linear Grönwall
differential inequality $\frac{d}{dt} \|U\|_{L^2}^2 \le C \|U\|_{L^2}^2$. -/
theorem uniqueness_l2_differential_ineq {U u w : ℝ × ℝ → ℝ} {dE : ℝ}
    (hu : Continuous u) (hw : Continuous w) (hUx : Continuous (partX U))
    (hsmall_u : linfNorm u ≤ 1)
    (hdiff_ineq :
      dE ≤ -dotH1NormSq U +
        l2Norm U * Real.sqrt (dotH1NormSq U) * (linfNorm u + linfNorm w) +
        l2Norm (partY U) * l2Norm (nonlocalT U) * linfNorm u +
        2 * l2Norm U * l2Norm (partX U) * linfNorm w) :
    dE ≤ (linfNorm u + 3 * linfNorm w) ^ 2 * l2NormSq U := by
  have hbdd_u : BddAbove ((fun z ↦ |u z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hu.abs).bddAbove
  have hbdd_w : BddAbove ((fun z ↦ |w z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image hw.abs).bddAbove
  have hu_nn : 0 ≤ linfNorm u := linfNorm_nonneg hbdd_u
  have hw_nn : 0 ≤ linfNorm w := linfNorm_nonneg hbdd_w
  have hTU_bound :
      l2Norm (partY U) * l2Norm (nonlocalT U) ≤ (1 / 2 : ℝ) * dotH1NormSq U := by
    have h2 : l2Norm (partY U) * l2Norm (nonlocalT U) ≤ l2Norm (partY U) * l2Norm (partX U) :=
      mul_le_mul_of_nonneg_left (l2Norm_nonlocalT_le_l2Norm_partX hUx) (l2Norm_nonneg _)
    have hsq : 0 ≤ (l2Norm (partX U) - l2Norm (partY U)) ^ 2 := sq_nonneg _
    have hexp :
        (l2Norm (partX U) - l2Norm (partY U)) ^ 2 =
          l2Norm (partX U) ^ 2 - 2 * (l2Norm (partY U) * l2Norm (partX U)) +
            l2Norm (partY U) ^ 2 := by ring
    rw [hexp, sq_l2Norm, sq_l2Norm] at hsq
    rw [dotH1NormSq_def]
    linarith
  have hterm_u :
      l2Norm (partY U) * l2Norm (nonlocalT U) * linfNorm u ≤ (1 / 2 : ℝ) * dotH1NormSq U := by
    calc
      l2Norm (partY U) * l2Norm (nonlocalT U) * linfNorm u
        ≤ ((1 / 2 : ℝ) * dotH1NormSq U) * linfNorm u :=
          mul_le_mul_of_nonneg_right hTU_bound hu_nn
      _ ≤ ((1 / 2 : ℝ) * dotH1NormSq U) * 1 :=
          mul_le_mul_of_nonneg_left hsmall_u (mul_nonneg (by norm_num) (dotH1NormSq_nonneg U))
      _ = (1 / 2 : ℝ) * dotH1NormSq U := mul_one _
  have hterm_w :
      2 * l2Norm U * l2Norm (partX U) * linfNorm w ≤
        2 * l2Norm U * Real.sqrt (dotH1NormSq U) * linfNorm w :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l2Norm_partX_le_sqrt_dotH1NormSq U)
        (mul_nonneg zero_le_two (l2Norm_nonneg U)))
      hw_nn
  have hyoung := young_mul_le (c := linfNorm u + 3 * linfNorm w)
    (a := Real.sqrt (dotH1NormSq U)) (b := l2Norm U) one_pos
  rw [Real.sq_sqrt (dotH1NormSq_nonneg U), sq_l2Norm] at hyoung
  have hpos : 0 ≤ (1 / 2 : ℝ) * (linfNorm u + 3 * linfNorm w) ^ 2 * l2NormSq U :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (l2NormSq_nonneg U)
  linarith

/-- Uniqueness via Grönwall's inequality (`main.tex`:364–366): if the difference $L^2(\Omega)$
energy $E(t) = \|U(t)\|_{L^2(\Omega)}^2$ satisfies $E(0) = 0$, $E(t) \ge 0$, and
$E'(t) \le \gamma E(t)$ on $[0, T]$ with $\gamma \ge 0$, then $E(t) = 0$ for all $t \in [0, T]$. -/
theorem uniqueness_of_small_linf {E E' : ℝ → ℝ} {γ T t : ℝ}
    (hγ : 0 ≤ γ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hE0 : E 0 = 0)
    (hE_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ E s)
    (hE_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt E (E' s) s)
    (hE'_cont : ContinuousOn E' (Icc (0 : ℝ) T))
    (hineq : ∀ s ∈ Icc (0 : ℝ) T, E' s ≤ γ * E s) :
    E t = 0 := by
  have hgron :=
    (l2_energy_gronwall_bound (D := fun _ ↦ (0 : ℝ)) (c := 0)
      le_rfl hγ ht0 htT (by rw [hE0]) hE_deriv hE'_cont continuousOn_const
      (fun _ _ ↦ le_rfl) (fun s hs ↦ by simpa using hineq s hs)).1
  rw [hE0, zero_mul, zero_mul, add_zero] at hgron
  exact le_antisymm hgron (hE_nn t ⟨ht0, htT⟩)

end Papers.arxiv_2401_09564
