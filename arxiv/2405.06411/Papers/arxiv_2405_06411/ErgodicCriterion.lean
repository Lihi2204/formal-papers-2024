module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.Defs

import PaperLib.Analysis.Complex.HardySpace.Disk
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Circle

/-!
# Fourier Coefficients of Inner Functions and General Ergodicity Criterion

Formalizes Sections 2 and 3 of
*Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`):

- Trigonometric monomials `trigMonomial k ξ = ξ ^ k` (`k : ℤ`), $L^2(\partial\mathbb{D})$
  approximation by trigonometric polynomials (`exists_trigPoly_approx_L2`), and Fourier
  coefficients of radial boundary maps of inner functions
  (`integral_innerRadialMap_mul_star_pow_eq`, `integral_innerRadialMap_mul_pow_eq_zero`).
- Löwner's harmonic-measure pushforward and measure-preservation corollaries
  (`lowner_harmonicMeasure_eq`, `integral_comp_innerRadialMap_eq`).
- Higher-order derivative identity $(g^n)^{(n)}(0) = n! (g'(0))^n$ (`iteratedDeriv_pow_at_zero`)
  and inner product formula $\langle e_\ell \circ \hat{G}_n, e_\ell \circ \hat{G}_m \rangle =
  ((G_m^n)'(0))^\ell$ (`innerProduct_trigMonomial_comp_innerBoundarySeq`).
- General characterization of ergodicity of $\{\hat{G}_n\}$ (`isErgodicSeq_innerBoundarySeq_iff`).

## Main declarations

- `Papers.«arxiv-2405.06411».trigMonomial`
- `Papers.«arxiv-2405.06411».integral_innerRadialMap_mul_star_pow_eq`,
  `Papers.«arxiv-2405.06411».integral_innerRadialMap_mul_pow_eq_zero`
- `Papers.«arxiv-2405.06411».lowner_harmonicMeasure_eq`,
  `Papers.«arxiv-2405.06411».integral_comp_innerRadialMap_eq`
- `Papers.«arxiv-2405.06411».iteratedDeriv_pow_at_zero`,
  `Papers.«arxiv-2405.06411».innerProduct_trigMonomial_comp_innerBoundarySeq`
- `Papers.«arxiv-2405.06411».exists_trigPoly_approx_L2`,
  `Papers.«arxiv-2405.06411».tendsto_isErgodicSeq_unitCircleMeasure_of_trigMonomial`,
  `Papers.«arxiv-2405.06411».isErgodicSeq_innerBoundarySeq_iff`

## Source correspondence

- `\label{eq:riesz}`: `integral_innerRadialMap_mul_star_pow_eq`,
  `integral_innerRadialMap_mul_pow_eq_zero`.
- `\label{lem:innerharmonic}`: `lowner_harmonicMeasure_eq`, `integral_comp_innerRadialMap_eq`.
- `\label{lem:derivative}`: `iteratedDeriv_pow_at_zero`.
- `\label{lem:cauchy}`: `innerProduct_trigMonomial_comp_innerBoundarySeq`.
- `\label{thm:ergodic}`: `isErgodicSeq_innerBoundarySeq_iff`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

/-! ### Trigonometric Monomials and Fourier Coefficients of Inner Functions -/

section FourierInner

/-- The trigonometric monomial `e_k(ξ) = ξ ^ k` (`k : ℤ`) on `ℂ`. -/
def trigMonomial (k : ℤ) (ξ : ℂ) : ℂ := ξ ^ k

theorem trigMonomial_def (k : ℤ) (ξ : ℂ) : trigMonomial k ξ = ξ ^ k := rfl

@[simp, grind =]
theorem trigMonomial_zero (ξ : ℂ) : trigMonomial 0 ξ = 1 := zpow_zero ξ

@[simp, grind =]
theorem trigMonomial_natCast (n : ℕ) (ξ : ℂ) : trigMonomial (n : ℤ) ξ = ξ ^ n :=
  zpow_natCast ξ n

@[simp, grind =]
theorem trigMonomial_neg_natCast (n : ℕ) (ξ : ℂ) :
    trigMonomial (-(n : ℤ)) ξ = (ξ⁻¹) ^ n := by
  rw [trigMonomial_def, zpow_neg, zpow_natCast, inv_pow]

theorem norm_trigMonomial_eq_one (k : ℤ) {ξ : ℂ} (hξ : ξ ∈ Complex.unitCircleSet) :
    ‖trigMonomial k ξ‖ = 1 := by
  rw [trigMonomial_def, norm_zpow, Complex.mem_unitCircleSet_iff.mp hξ, one_zpow]

theorem star_trigMonomial_of_mem_unitCircleSet (k : ℤ) {ξ : ℂ}
    (hξ : ξ ∈ Complex.unitCircleSet) :
    star (trigMonomial k ξ) = trigMonomial (-k) ξ := by
  rw [trigMonomial_def, trigMonomial_def, star_zpow₀,
    Complex.star_eq_inv_of_mem_unitCircleSet hξ, zpow_neg, inv_zpow]

theorem measurable_trigMonomial (k : ℤ) : Measurable (trigMonomial k) := by
  unfold trigMonomial
  fun_prop

theorem memLp_trigMonomial (k : ℤ) : MemLp (trigMonomial k) 2 Complex.unitCircleMeasure := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  refine MemLp.of_bound (measurable_trigMonomial k).aestronglyMeasurable 1 ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
  rw [norm_trigMonomial_eq_one k hξ]

private lemma analyticOnNhd_iteratedDeriv {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n g) (ball (0 : ℂ) 1)
  | 0 => by simpa using hg
  | n + 1 => by
      rw [iteratedDeriv_succ]
      exact (analyticOnNhd_iteratedDeriv hg n).deriv

private lemma iteratedDeriv_comp_const_mul_all {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (c : ℂ) : ∀ (n : ℕ) {z : ℂ}, c * z ∈ ball (0 : ℂ) 1 →
    iteratedDeriv n (fun w ↦ g (c * w)) z = c ^ n * iteratedDeriv n g (c * z)
  | 0, z, _ => by simp
  | n + 1, z, hz => by
      have hopen : IsOpen ((fun w : ℂ ↦ c * w) ⁻¹' ball (0 : ℂ) 1) :=
        isOpen_ball.preimage (continuous_const.mul continuous_id)
      have hfn : (fun w ↦ iteratedDeriv n (fun u ↦ g (c * u)) w) =ᶠ[𝓝 z]
          fun w ↦ c ^ n * iteratedDeriv n g (c * w) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact iteratedDeriv_comp_const_mul_all hg c n hw
      rw [iteratedDeriv_succ, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hfn]
      have hd : DifferentiableAt ℂ (iteratedDeriv n g) (c * z) :=
        (analyticOnNhd_iteratedDeriv hg n (c * z) hz).differentiableAt
      have hmul_eq : (fun w ↦ c ^ n * iteratedDeriv n g (c * w)) =
          fun w ↦ c ^ n * (iteratedDeriv n g ∘ fun u ↦ c * u) w := rfl
      have hderiv_c : deriv (HMul.hMul c) z = c := by simp
      rw [hmul_eq, deriv_const_mul (c ^ n)
        (hd.comp z ((differentiableAt_const c).mul differentiableAt_id)),
        deriv_comp z hd ((differentiableAt_const c).mul differentiableAt_id),
        hderiv_c, pow_succ']
      ring

/-- **Cauchy–Fourier formula (`\eqref{eq:riesz}`, `n ≥ 0`)**: for an inner function `g` and
`n : ℕ`, the `n`-th Fourier coefficient of `\hat{g}` is `g^{(n)}(0) / n!`. -/
theorem integral_innerRadialMap_mul_star_pow_eq {g : ℂ → ℂ}
    (hg : Complex.IsInnerFunction g) (n : ℕ) :
    ∫ ξ, Complex.innerRadialMap g ξ * (star ξ) ^ n ∂Complex.unitCircleMeasure =
      iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp [r]
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hr_lt : ∀ k : ℕ, r k < 1 := fun k ↦ by
    dsimp [r]; exact sub_lt_self 1 (by positivity)
  have hr_tend : Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto r atTop (𝓝 1) := by
      simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
      (Eventually.of_forall hr_lt)
  have hr_eval : ∀ k : ℕ,
      ∫ ξ, g ((r k : ℂ) * ξ) * (star ξ) ^ n ∂Complex.unitCircleMeasure =
        (r k : ℂ) ^ n * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
    intro k
    let gr : ℂ → ℂ := fun z ↦ g ((r k : ℂ) * z)
    have hgr_diff : DifferentiableOn ℂ gr Complex.openUnitDisk := by
      refine hg.differentiableOn.comp (differentiableOn_const _ |>.mul differentiableOn_id) ?_
      intro z hz
      rw [Complex.mem_openUnitDisk_iff] at hz
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos k).le]
      calc r k * ‖z‖ ≤ r k * 1 := mul_le_mul_of_nonneg_left hz.le (hr_pos k).le
        _ < 1 := by linarith [hr_lt k]
    have hgr_cont : ContinuousOn gr Complex.closedUnitDisk := by
      refine hg.differentiableOn.continuousOn.comp
        (continuousOn_const.mul continuousOn_id) ?_
      intro z hz
      rw [Complex.mem_closedUnitDisk_iff] at hz
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos k).le]
      calc r k * ‖z‖ ≤ r k * 1 := mul_le_mul_of_nonneg_left hz (hr_pos k).le
        _ < 1 := by linarith [hr_lt k]
    have hhardy : Complex.IsInUnitDiskHardy gr :=
      Complex.isInUnitDiskHardy_of_continuousOn_closedBall hgr_cont hgr_diff
    have hcauchy := Complex.integral_star_pow_div_one_sub_mul_star_pow_smul_unitCircleMeasure
      hhardy (w := 0) (by simp) n
    simp only [zero_mul, sub_zero, one_pow, div_one, smul_eq_mul] at hcauchy
    have hderiv_gr : iteratedDeriv n gr 0 = (r k : ℂ) ^ n * iteratedDeriv n g 0 := by
      have h0 : (r k : ℂ) * 0 ∈ ball (0 : ℂ) 1 := by simp
      simpa using iteratedDeriv_comp_const_mul_all (hg.differentiableOn.analyticOnNhd isOpen_ball)
        (r k : ℂ) n h0
    have hcomm : (∫ ξ, g ((r k : ℂ) * ξ) * (star ξ) ^ n ∂Complex.unitCircleMeasure) =
        ∫ ξ, (star ξ) ^ n * gr ξ ∂Complex.unitCircleMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp [gr]; ring
    rw [hcomm, hcauchy, hderiv_gr]
    ring
  have hlim_int : Tendsto (fun k : ℕ ↦
      ∫ ξ, g ((r k : ℂ) * ξ) * (star ξ) ^ n ∂Complex.unitCircleMeasure) atTop
      (𝓝 (∫ ξ, Complex.innerRadialMap g ξ * (star ξ) ^ n ∂Complex.unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro k
      have hcont : ContinuousOn (fun ξ : ℂ ↦ g ((r k : ℂ) * ξ) * (star ξ) ^ n)
          Complex.unitCircleSet := by
        refine (hg.differentiableOn.continuousOn.comp
          ((continuous_const.mul continuous_id).continuousOn)
          fun ξ hξ ↦ ?_).mul ((continuous_star.pow n).continuousOn)
        dsimp only [Pi.mul_apply, id_eq]
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos k).le,
          Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
        exact hr_lt k
      have hrestr : Complex.unitCircleMeasure.restrict Complex.unitCircleSet =
          Complex.unitCircleMeasure := by
        ext s hs
        rw [Measure.restrict_apply hs]
        exact measure_congr (Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ by simp [hξ])
      exact hrestr ▸ hcont.aestronglyMeasurable Complex.measurableSet_unitCircleSet
    · intro k
      filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      have hmem : (r k : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos k).le,
          Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
        exact hr_lt k
      rw [norm_mul, norm_pow, norm_star, Complex.mem_unitCircleSet_iff.mp hξ, one_pow, mul_one]
      exact (hg.norm_lt_one hmem).le
    · filter_upwards [hg.ae_tendsto_innerRadialMap] with ξ hξ
      exact (hξ.comp hr_tend).mul tendsto_const_nhds
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      (r k : ℂ) ^ n * (iteratedDeriv n g 0 / (n.factorial : ℂ))) atTop
      (𝓝 (iteratedDeriv n g 0 / (n.factorial : ℂ))) := by
    have hr1 : Tendsto (fun k : ℕ ↦ (r k : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hr_tend.mono_right nhdsWithin_le_nhds)
    simpa using (hr1.pow n).mul tendsto_const_nhds
  simp_rw [hr_eval] at hlim_int
  exact tendsto_nhds_unique hlim_int hlim_rhs

/-- **Cauchy–Fourier formula (`\eqref{eq:riesz}`, `n < 0`)**: for an inner function `g` and
`m ≥ 1`, the `(-m)`-th Fourier coefficient of `\hat{g}` vanishes. -/
theorem integral_innerRadialMap_mul_pow_eq_zero {g : ℂ → ℂ}
    (hg : Complex.IsInnerFunction g) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ξ, Complex.innerRadialMap g ξ * ξ ^ m ∂Complex.unitCircleMeasure = 0 := by
  let h : ℂ → ℂ := fun z ↦ z ^ m * g z
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (differentiableOn_id.pow m).mul hg.differentiableOn
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    have hlt := hg.norm_lt_one hz
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp [h]
    rw [norm_mul, norm_pow]
    have hpow : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
    calc ‖z‖ ^ m * ‖g z‖ ≤ 1 * ‖g z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = ‖g z‖ := one_mul _
      _ < 1 := hlt
  have hh_inner : Complex.IsInnerFunction h := by
    refine ⟨hh_diff, hh_maps, ?_⟩
    filter_upwards [Complex.ae_mem_unitCircleSet, hg.ae_radial_limit] with ξ hξ ⟨w, hw_mem, hw⟩
    refine ⟨ξ ^ m * w, ?_, ?_⟩
    · rw [Complex.mem_unitCircleSet_iff, norm_mul, norm_pow,
        Complex.mem_unitCircleSet_iff.mp hξ, Complex.mem_unitCircleSet_iff.mp hw_mem,
        one_pow, mul_one]
    · have hpow : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ξ) ^ m) (𝓝[<] (1 : ℝ)) (𝓝 (ξ ^ m)) := by
        have hc : Continuous fun r : ℝ ↦ ((r : ℂ) * ξ) ^ m := by fun_prop
        exact (hc.tendsto' 1 (ξ ^ m) (by simp)).mono_left nhdsWithin_le_nhds
      exact hpow.mul hw
  have hae : (fun ξ ↦ Complex.innerRadialMap h ξ) =ᵐ[Complex.unitCircleMeasure]
      fun ξ ↦ Complex.innerRadialMap g ξ * ξ ^ m := by
    filter_upwards [Complex.ae_mem_unitCircleSet, hg.ae_tendsto_innerRadialMap] with ξ hξ hrad
    have hpow : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ξ) ^ m) (𝓝[<] (1 : ℝ)) (𝓝 (ξ ^ m)) := by
      have hc : Continuous fun r : ℝ ↦ ((r : ℂ) * ξ) ^ m := by fun_prop
      exact (hc.tendsto' 1 (ξ ^ m) (by simp)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ ↦ h ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ))
        (𝓝 (ξ ^ m * Complex.innerRadialMap g ξ)) := hpow.mul hrad
    rw [Complex.innerRadialMap_eq_of_tendsto hξ hlim, mul_comm]
  have h0 := integral_innerRadialMap_mul_star_pow_eq hh_inner 0
  simp only [pow_zero, mul_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
  rw [← integral_congr_ae hae, h0]
  dsimp [h]
  rw [zero_pow (by omega : m ≠ 0), zero_mul]

/-- The integral of every non-zero trigonometric monomial `e_k` (`k ≠ 0`) on `∂𝔻` vanishes. -/
theorem integral_trigMonomial_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ ξ, trigMonomial k ξ ∂Complex.unitCircleMeasure = 0 := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hpos_int : ∀ m : ℕ, 1 ≤ m →
      ∫ ξ, trigMonomial (m : ℤ) ξ ∂Complex.unitCircleMeasure = 0 := by
    intro m hm
    have h1 := integral_innerRadialMap_mul_star_pow_eq (Complex.isInnerFunction_pow hm) 0
    simp only [pow_zero, mul_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at h1
    rw [zero_pow (by omega : m ≠ 0)] at h1
    have hae : (fun ξ ↦ Complex.innerRadialMap (fun z : ℂ ↦ z ^ m) ξ) =ᵐ[
        Complex.unitCircleMeasure] trigMonomial (m : ℤ) := by
      filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      rw [Complex.innerRadialMap_of_continuousAt hξ (continuous_pow m).continuousAt,
        trigMonomial_natCast]
    rwa [← integral_congr_ae hae]
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hm : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hae : trigMonomial k =ᵐ[Complex.unitCircleMeasure]
        fun ξ ↦ star (trigMonomial (k.natAbs : ℤ) ξ) := by
      filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      rw [star_trigMonomial_of_mem_unitCircleSet _ hξ, trigMonomial_def, trigMonomial_def]
      congr 1
      omega
    rw [integral_congr_ae hae]
    have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm
      ((memLp_trigMonomial (k.natAbs : ℤ)).integrable one_le_two)
    have hstar : ∫ ξ, star (trigMonomial (k.natAbs : ℤ) ξ) ∂Complex.unitCircleMeasure =
        star (∫ ξ, trigMonomial (k.natAbs : ℤ) ξ ∂Complex.unitCircleMeasure) := by
      simpa [Complex.conjCLE_apply] using hconj
    rw [hstar, hpos_int k.natAbs hm, star_zero]
  · exact False.elim (hk rfl)
  · have hm : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hcast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk_pos.le
    simpa [hcast] using hpos_int k.natAbs hm

/-- **Löwner's Lemma (`\label{lem:innerharmonic}`)**: pushing forward harmonic measure `ω_z` by
`\hat{g}` yields `ω_{g(z)}`. -/
theorem lowner_harmonicMeasure_eq {g : ℂ → ℂ} (hg : Complex.IsInnerFunction g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Measure.map (Complex.innerRadialMap g) (Complex.diskHarmonicMeasure z) =
      Complex.diskHarmonicMeasure (g z) :=
  hg.map_innerRadialMap_diskHarmonicMeasure hz

/-- **Measure-invariance corollary of Löwner's Lemma (`\label{lem:innerharmonic}`)**: if `g` is
an inner function with `g(0) = 0`, then `∫ (φ ∘ \hat{g}) dm = ∫ φ dm`. -/
theorem integral_comp_innerRadialMap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → ℂ} (hg : Complex.IsInnerFunction g) (hg0 : g 0 = 0) {φ : ℂ → E}
    (hφ : AEStronglyMeasurable φ Complex.unitCircleMeasure) :
    ∫ ξ, φ (Complex.innerRadialMap g ξ) ∂Complex.unitCircleMeasure =
      ∫ ξ, φ ξ ∂Complex.unitCircleMeasure := by
  have hmp := hg.measurePreserving_innerRadialMap_of_apply_zero hg0
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hφ)).symm

end FourierInner

/-! ### Higher-Order Derivatives of Powers and Inner Products on the Circle -/

section DerivativeAndInnerProduct

private lemma analyticAt_pow_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ (g z) ^ k) 0 := by
  induction k with
  | zero => exact analyticAt_const
  | succ k ih =>
      have hmul : (fun z ↦ (g z) ^ (k + 1)) = (fun z ↦ (g z) ^ k) * g := by
        ext z; exact pow_succ (g z) k
      rw [hmul]
      exact ih.mul hg

private lemma iteratedDeriv_pow_eq_zero_of_lt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) : ∀ {k m : ℕ}, m < k → iteratedDeriv m (fun z ↦ (g z) ^ k) 0 = 0
  | 0, _, hmk => by omega
  | k + 1, m, hmk => by
      have hmul : (fun z ↦ (g z) ^ (k + 1)) = (fun z ↦ (g z) ^ k) * g := by
        ext z; exact pow_succ (g z) k
      rw [hmul, iteratedDeriv_mul (analyticAt_pow_zero hg k).contDiffAt hg.contDiffAt]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjk : j < k
      · rw [iteratedDeriv_pow_eq_zero_of_lt hg hg0 hjk, mul_zero, zero_mul]
      · have hmj0 : m - j = 0 := by omega
        rw [hmj0, iteratedDeriv_zero, hg0, mul_zero]

/-- **Lemma 3.1 (`\label{lem:derivative}`)**: if `g` is holomorphic on `ball (0 : ℂ) 1` with
`g(0) = 0`, then `(g^n)^{(n)}(0) = n! (g'(0))^n` for all `n : ℕ`. -/
theorem iteratedDeriv_pow_at_zero {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (n : ℕ) :
    iteratedDeriv n (fun z ↦ (g z) ^ n) 0 = (n.factorial : ℂ) * (deriv g 0) ^ n := by
  have hgan : AnalyticAt ℂ g 0 :=
    (hg.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one)
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul : (fun z ↦ (g z) ^ (n + 1)) = (fun z ↦ (g z) ^ n) * g := by
        ext z; exact pow_succ (g z) n
      rw [hmul, iteratedDeriv_mul (analyticAt_pow_zero hgan n).contDiffAt hgan.contDiffAt,
        Finset.sum_eq_single n]
      · have hsub : n + 1 - n = 1 := by omega
        rw [hsub, iteratedDeriv_one, ih, Nat.choose_succ_self_right, Nat.factorial_succ,
          pow_succ]
        push_cast
        ring
      · intro j hj hjn
        have hjm : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjlt : j < n
        · rw [iteratedDeriv_pow_eq_zero_of_lt hgan hg0 hjlt, mul_zero, zero_mul]
        · have hjtop : j = n + 1 := by omega
          rw [hjtop, Nat.sub_self, iteratedDeriv_zero, hg0, mul_zero]
      · intro hn_mem
        exact False.elim (hn_mem (Finset.mem_range.mpr (by omega)))

/-- **Lemma 3.2 (`\label{lem:cauchy}`)**: for `0 ≤ m < n` and `ℓ ≥ 1`,
`⟨e_ℓ ∘ \hat{G}_n, e_ℓ ∘ \hat{G}_m⟩ = ((G_m^n)'(0))^ℓ`. -/
theorem innerProduct_trigMonomial_comp_innerBoundarySeq {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    {m n ℓ : ℕ} (hmn : m < n) (hℓ : 1 ≤ ℓ) :
    ∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) *
      star (trigMonomial (ℓ : ℤ) (innerBoundarySeq g m ξ)) ∂Complex.unitCircleMeasure =
      (deriv (innerCompBlock g m n) 0) ^ ℓ := by
  have hae_comp := ae_innerBoundarySeq_eq_comp hg hmn.le
  set H := innerCompBlock g m n
  have hH : Complex.IsInnerFunction H := isInnerFunction_innerCompBlock hg m n
  have hH0 : H 0 = 0 := innerCompBlock_apply_zero hg0 m n
  set d := deriv H 0
  have hd_eq : deriv H 0 = d := rfl
  clear_value H d
  have hstep1 :
      (∫ ξ, trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ) *
        star (trigMonomial (ℓ : ℤ) (innerBoundarySeq g m ξ)) ∂Complex.unitCircleMeasure) =
      ∫ ξ, trigMonomial (ℓ : ℤ) (Complex.innerRadialMap H (innerBoundarySeq g m ξ)) *
        star (trigMonomial (ℓ : ℤ) (innerBoundarySeq g m ξ)) ∂Complex.unitCircleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hae_comp] with ξ hξ
    rw [hξ, Function.comp_apply]
  have hmp := measurePreserving_innerBoundarySeq hg hg0 m
  have haesm : AEStronglyMeasurable
      (fun ξ ↦ trigMonomial (ℓ : ℤ) (Complex.innerRadialMap H ξ) *
        star (trigMonomial (ℓ : ℤ) ξ)) Complex.unitCircleMeasure :=
    (((measurable_trigMonomial (ℓ : ℤ)).comp hH.measurable_innerRadialMap).mul
      (continuous_star.measurable.comp (measurable_trigMonomial (ℓ : ℤ)))).aestronglyMeasurable
  have hstep2 :
      (∫ ξ, trigMonomial (ℓ : ℤ) (Complex.innerRadialMap H (innerBoundarySeq g m ξ)) *
        star (trigMonomial (ℓ : ℤ) (innerBoundarySeq g m ξ)) ∂Complex.unitCircleMeasure) =
      ∫ ξ, trigMonomial (ℓ : ℤ) (Complex.innerRadialMap H ξ) *
        star (trigMonomial (ℓ : ℤ) ξ) ∂Complex.unitCircleMeasure := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ haesm)).symm
  have hpow_inner : Complex.IsInnerFunction (fun z ↦ (H z) ^ ℓ) :=
    (Complex.isInnerFunction_pow hℓ).comp hH
  have hae_pow : (fun ξ ↦ trigMonomial (ℓ : ℤ) (Complex.innerRadialMap H ξ)) =ᵐ[
      Complex.unitCircleMeasure] Complex.innerRadialMap (fun z ↦ (H z) ^ ℓ) := by
    have hc := hH.ae_innerRadialMap_comp (Complex.isInnerFunction_pow hℓ).isBoundedHolomorphicOn
    filter_upwards [hc, hH.ae_mem_unitCircleSet_innerRadialMap] with ξ h1 h2
    have hpow_at : Complex.innerRadialMap (fun z : ℂ ↦ z ^ ℓ) (Complex.innerRadialMap H ξ) =
        (Complex.innerRadialMap H ξ) ^ ℓ :=
      Complex.innerRadialMap_of_continuousAt h2 (continuous_pow ℓ).continuousAt
    change (Complex.innerRadialMap H ξ) ^ ℓ = Complex.innerRadialMap ((fun z ↦ z ^ ℓ) ∘ H) ξ
    rw [h1, Function.comp_apply, hpow_at]
  have hstep3 :
      (∫ ξ, trigMonomial (ℓ : ℤ) (Complex.innerRadialMap H ξ) *
        star (trigMonomial (ℓ : ℤ) ξ) ∂Complex.unitCircleMeasure) =
      ∫ ξ, Complex.innerRadialMap (fun z ↦ (H z) ^ ℓ) ξ * (star ξ) ^ ℓ
        ∂Complex.unitCircleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hae_pow] with ξ hξ
    rw [hξ, trigMonomial_natCast, star_pow]
  rw [hstep1, hstep2, hstep3, integral_innerRadialMap_mul_star_pow_eq hpow_inner ℓ,
    iteratedDeriv_pow_at_zero hH.differentiableOn hH0 ℓ, hd_eq]
  have hfac : ((ℓ.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  field_simp [hfac]

end DerivativeAndInnerProduct

/-! ### Trigonometric Polynomial Density and Theorem 1.2 -/

section ErgodicCriterion

private lemma integrable_finset_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ S, f i x) ∂μ = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self a S))
          (integrable_finset_sum_aux S f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (S : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ S, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ S, f i x) p μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma l2_avg_trigMonomial_eq {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    {ℓ N : ℕ} (hℓ : 1 ≤ ℓ) (hN : 1 ≤ N) :
    (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ)‖ ^ 2 ∂Complex.unitCircleMeasure) =
    (N : ℝ)⁻¹ + 2 * (((N : ℝ) ^ 2)⁻¹ *
      ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
        ((deriv (innerCompBlock g m n) 0) ^ ℓ).re) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  let u : ℕ → ℂ → ℂ := fun n ξ ↦ trigMonomial (ℓ : ℤ) (innerBoundarySeq g n ξ)
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦
    (measurable_trigMonomial (ℓ : ℤ)).comp
      (isInnerFunction_innerCompSeq hg n).measurable_innerRadialMap
  have hu_ae_norm : ∀ n, ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖u n ξ‖ = 1 := fun n ↦
    (isInnerFunction_innerCompSeq hg n).ae_mem_unitCircleSet_innerRadialMap.mono fun ξ hξ ↦
      norm_trigMonomial_eq_one (ℓ : ℤ) hξ
  have hpoint_expand : ∀ ξ : ℂ,
      ‖∑ n ∈ Finset.Icc 1 N, u n ξ‖ ^ 2 =
        (∑ n ∈ Finset.Icc 1 N, ‖u n ξ‖ ^ 2) +
          2 * ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
            (u n ξ * star (u m ξ)).re := by
    intro ξ
    have hind : ∀ K : ℕ,
        ‖∑ n ∈ Finset.Icc 1 K, u n ξ‖ ^ 2 =
          (∑ n ∈ Finset.Icc 1 K, ‖u n ξ‖ ^ 2) +
            2 * ∑ m ∈ Finset.Icc 1 (K - 1), ∑ n ∈ Finset.Icc (m + 1) K,
              (u n ξ * star (u m ξ)).re := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K),
            Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, ih]
          have hcross : ((∑ n ∈ Finset.Icc 1 K, u n ξ) * star (u (K + 1) ξ)).re =
              ∑ m ∈ Finset.Icc 1 K, (u (K + 1) ξ * star (u m ξ)).re := by
            rw [Finset.sum_mul, Complex.re_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hconj := Complex.conj_re (u m ξ * star (u (K + 1) ξ))
            simp only [starRingEnd_apply, star_mul', star_star] at hconj
            rw [mul_comm] at hconj
            exact hconj.symm
          have hdouble :
              (∑ m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc (m + 1) (K + 1), (u n ξ * star (u m ξ)).re) =
              (∑ m ∈ Finset.Icc 1 (K - 1), ∑ n ∈ Finset.Icc (m + 1) K, (u n ξ * star (u m ξ)).re) +
                ∑ m ∈ Finset.Icc 1 K, (u (K + 1) ξ * star (u m ξ)).re := by
            cases K with
            | zero => simp
            | succ K =>
                simp only [Nat.add_sub_cancel]
                rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
                have hsplit : ∀ m ∈ Finset.Icc 1 K,
                    (∑ n ∈ Finset.Icc (m + 1) (K + 1 + 1), (u n ξ * star (u m ξ)).re) =
                    (∑ n ∈ Finset.Icc (m + 1) (K + 1), (u n ξ * star (u m ξ)).re) +
                      (u (K + 1 + 1) ξ * star (u m ξ)).re := by
                  intro m hm
                  have hle : m + 1 ≤ K + 1 + 1 := by
                    have := (Finset.mem_Icc.mp hm).2; omega
                  exact Finset.sum_Icc_succ_top hle (f := fun n ↦ (u n ξ * star (u m ξ)).re)
                rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
                have hself : Finset.Icc (K + 1 + 1) (K + 1 + 1) = {K + 1 + 1} := Finset.Icc_self _
                rw [hself, Finset.sum_singleton, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
                ring
          simp only [Nat.add_sub_cancel]
          rw [hdouble]
          have hcross' : ((∑ k ∈ Finset.Icc 1 K, u k ξ) * (starRingEnd ℂ) (u (K + 1) ξ)).re =
              ∑ m ∈ Finset.Icc 1 K, (u (K + 1) ξ * star (u m ξ)).re := hcross
          rw [hcross']
          ring
    exact hind N
  have hint_diag : ∀ n : ℕ, ∫ ξ, ‖u n ξ‖ ^ 2 ∂Complex.unitCircleMeasure = 1 := by
    intro n
    have hae : (fun ξ ↦ ‖u n ξ‖ ^ 2) =ᵐ[Complex.unitCircleMeasure] fun _ ↦ (1 : ℝ) :=
      (hu_ae_norm n).mono fun ξ hξ ↦ by dsimp only; rw [hξ, one_pow]
    rw [integral_congr_ae hae, integral_const]
    simp
  have hint_off : ∀ m n : ℕ, m < n →
      ∫ ξ, (u n ξ * star (u m ξ)).re ∂Complex.unitCircleMeasure =
        ((deriv (innerCompBlock g m n) 0) ^ ℓ).re := by
    intro m n hmn
    have hint_c : Integrable (fun ξ ↦ u n ξ * star (u m ξ)) Complex.unitCircleMeasure := by
      refine Integrable.of_bound
        (((hu_meas n).mul (continuous_star.measurable.comp (hu_meas m))).aestronglyMeasurable)
        1 ?_
      filter_upwards [hu_ae_norm n, hu_ae_norm m] with ξ hn hm
      rw [norm_mul, norm_star, hn, hm, mul_one]
    have hre := Complex.reCLM.integral_comp_comm hint_c
    simpa [Complex.reCLM_apply] using
      hre.trans (congrArg Complex.re
        (innerProduct_trigMonomial_comp_innerBoundarySeq hg hg0 hmn hℓ))
  have hint_sum_diag :
      ∫ ξ, (∑ n ∈ Finset.Icc 1 N, ‖u n ξ‖ ^ 2) ∂Complex.unitCircleMeasure = (N : ℝ) := by
    rw [integral_finset_sum_aux]
    · simp [hint_diag]
    · intro n _
      refine Integrable.of_bound ((hu_meas n).norm.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hu_ae_norm n] with ξ hn
      rw [Real.norm_of_nonneg (sq_nonneg _), hn, one_pow]
  have hint_sum_off :
      ∫ ξ, (∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
        (u n ξ * star (u m ξ)).re) ∂Complex.unitCircleMeasure =
      ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
        ((deriv (innerCompBlock g m n) 0) ^ ℓ).re := by
    rw [integral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_finset_sum_aux]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmn : m < n := by have := (Finset.mem_Icc.mp hn).1; omega
        exact hint_off m n hmn
      · intro n _
        refine Integrable.of_bound
          ((Complex.continuous_re.measurable.comp
            ((hu_meas n).mul (continuous_star.measurable.comp (hu_meas m)))).aestronglyMeasurable)
          1 ?_
        filter_upwards [hu_ae_norm n, hu_ae_norm m] with ξ hn hm
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star, hn, hm, mul_one])
    · intro m _
      refine integrable_finset_sum_aux _ _ fun n _ ↦ ?_
      refine Integrable.of_bound
        ((Complex.continuous_re.measurable.comp
          ((hu_meas n).mul (continuous_star.measurable.comp (hu_meas m)))).aestronglyMeasurable)
        1 ?_
      filter_upwards [hu_ae_norm n, hu_ae_norm m] with ξ hn hm
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star, hn, hm, mul_one])
  have hnorm_pull : (fun ξ : ℂ ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n ξ‖ ^ 2) =
      fun ξ ↦ ((N : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, u n ξ‖ ^ 2 := by
    ext ξ
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hnorm_pull, integral_const_mul]
  have hint_total :
      ∫ ξ, ‖∑ n ∈ Finset.Icc 1 N, u n ξ‖ ^ 2 ∂Complex.unitCircleMeasure =
        (N : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
          ((deriv (innerCompBlock g m n) 0) ^ ℓ).re := by
    have h1 : Integrable (fun ξ ↦ ∑ n ∈ Finset.Icc 1 N, ‖u n ξ‖ ^ 2) Complex.unitCircleMeasure := by
      refine integrable_finset_sum_aux _ _ fun n _ ↦ ?_
      refine Integrable.of_bound ((hu_meas n).norm.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hu_ae_norm n] with ξ hn
      rw [Real.norm_of_nonneg (sq_nonneg _), hn, one_pow]
    have h2 : Integrable (fun ξ ↦ 2 * ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
        (u n ξ * star (u m ξ)).re) Complex.unitCircleMeasure := by
      refine Integrable.const_mul (integrable_finset_sum_aux _ _ fun m _ ↦
        integrable_finset_sum_aux _ _ fun n _ ↦ ?_) 2
      refine Integrable.of_bound
        ((Complex.continuous_re.measurable.comp
          ((hu_meas n).mul (continuous_star.measurable.comp (hu_meas m)))).aestronglyMeasurable)
        1 ?_
      filter_upwards [hu_ae_norm n, hu_ae_norm m] with ξ hn hm
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star, hn, hm, mul_one])
    simp_rw [hpoint_expand]
    rw [integral_add h1 h2, integral_const_mul, hint_sum_diag, hint_sum_off]
  rw [hint_total]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- Trigonometric polynomials `∑_{k ∈ S} c_k e_k` are dense in `L^2(∂𝔻)`. -/
theorem exists_trigPoly_approx_L2 {φ : ℂ → ℂ} (hφ : MemLp φ 2 Complex.unitCircleMeasure)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset ℤ) (c : ℤ → ℂ),
      (∫ ξ, ‖φ ξ - ∑ k ∈ S, c k * trigMonomial k ξ‖ ^ 2 ∂Complex.unitCircleMeasure) ≤ δ ^ 2 := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let toC : UnitAddCircle → ℂ := fun t ↦ (AddCircle.toCircle t : ℂ)
  have hmeas_toC : MeasurableEmbedding toC := by
    have heq : toC = (fun z : Circle ↦ (z : ℂ)) ∘
        AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) := by
      ext t; simp [toC, AddCircle.homeomorphCircle_apply]
    rw [heq]
    have hc : IsClosed (Submonoid.unitSphere ℂ : Set ℂ) := by
      simpa [Submonoid.unitSphere] using isClosed_sphere (x := (0 : ℂ)) (ε := 1)
    exact hc.isClosedEmbedding_subtypeVal.measurableEmbedding.comp
      (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).measurableEmbedding
  have hmap_vol : Measure.map toC (volume : Measure UnitAddCircle) = Complex.unitCircleMeasure :=
    Complex.map_toCircle_volume_eq_unitCircleMeasure
  have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hψ_mem : MemLp (φ ∘ toC) 2 AddCircle.haarAddCircle := by
    have hφ_vol : MemLp φ 2 (Measure.map toC (volume : Measure UnitAddCircle)) := by
      rwa [hmap_vol]
    have hψ_vol : MemLp (φ ∘ toC) 2 (volume : Measure UnitAddCircle) :=
      (hmeas_toC.memLp_map_measure_iff).mp hφ_vol
    rwa [← hhaar]
  let ψLp : Lp ℂ 2 AddCircle.haarAddCircle := hψ_mem.toLp (φ ∘ toC)
  have hdense := span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 2) (by norm_num)
  have hmem_top :
      ψLp ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2)) :
        Set (Lp ℂ 2 AddCircle.haarAddCircle)) := by
    change ψLp ∈ (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 2))).topologicalClosure
    rw [hdense]; exact Submodule.mem_top
  rw [Metric.mem_closure_iff] at hmem_top
  obtain ⟨p, hp_span, hp_dist⟩ := hmem_top δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp_span
  obtain ⟨c0, rfl⟩ := hp_span
  let S : Finset ℤ := c0.support
  refine ⟨S, fun k ↦ c0 k, ?_⟩
  let P : ℂ → ℂ := fun ξ ↦ ∑ k ∈ S, c0 k * trigMonomial k ξ
  have hfourier_nat : ∀ (n : ℕ) (t : UnitAddCircle), fourier (n : ℤ) t = (toC t) ^ n := by
    intro n t
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]
        congr 1
        simp [toC, fourier_apply]
  have hfourier_int : ∀ (k : ℤ) (t : UnitAddCircle), fourier k t = (toC t) ^ k := by
    intro k t
    cases k with
    | ofNat n =>
        simpa using hfourier_nat n t
    | negSucc n =>
        have hneg : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
        have hinv : fourier (-((n + 1 : ℕ) : ℤ)) t = (fourier ((n + 1 : ℕ) : ℤ) t)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← fourier_add, neg_add_cancel, fourier_zero])
        rw [zpow_negSucc, hneg, hinv, hfourier_nat (n + 1) t]
  have hP_toC : ∀ t : UnitAddCircle, P (toC t) = ∑ k ∈ S, c0 k * fourier k t := by
    intro t
    dsimp [P]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [trigMonomial_def]
    exact congrArg (c0 k * ·) (hfourier_int k t).symm
  have hint_eq : (∫ ξ, ‖φ ξ - P ξ‖ ^ 2 ∂Complex.unitCircleMeasure) =
      ∫ t : UnitAddCircle, ‖(φ ∘ toC) t - ∑ k ∈ S, c0 k * fourier k t‖ ^ 2
        ∂AddCircle.haarAddCircle := by
    have hmap_haar : Measure.map toC AddCircle.haarAddCircle = Complex.unitCircleMeasure :=
      hhaar ▸ hmap_vol
    rw [← hmap_vol, hhaar, integral_map hmeas_toC.measurable.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [hP_toC]
    · have hP_meas : Measurable P :=
        Finset.measurable_fun_sum S fun k _ ↦ measurable_const.mul (measurable_trigMonomial k)
      rw [hmap_haar]
      exact (continuous_pow 2).comp_aestronglyMeasurable
        (hφ.aestronglyMeasurable.sub hP_meas.aestronglyMeasurable).norm
  let pLp : Lp ℂ 2 AddCircle.haarAddCircle :=
    ∑ k ∈ S, c0 k • fourierLp (T := (1 : ℝ)) 2 k
  have hsumLp_ae : (pLp : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ ∑ k ∈ S, c0 k * fourier k t := by
    change ((∑ k ∈ S, c0 k • fourierLp (T := (1 : ℝ)) 2 k :
      Lp ℂ 2 AddCircle.haarAddCircle) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] _
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact (Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle).mono fun t ht ↦ ht
    | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c0 a • fourierLp (T := (1 : ℝ)) 2 a)
          (∑ k ∈ S, c0 k • fourierLp (T := (1 : ℝ)) 2 k),
          Lp.coeFn_smul (c0 a) (fourierLp (T := (1 : ℝ)) 2 a),
          coeFn_fourierLp (T := (1 : ℝ)) (p := 2) (n := a), ih] with t ht1 ht2 ht3 ht4
        rw [ht1, Pi.add_apply, ht2, Pi.smul_apply, ht3, smul_eq_mul, ht4]
  have hdiff_ae : (fun t ↦ ‖(φ ∘ toC) t - ∑ k ∈ S, c0 k * fourier k t‖ ^ 2) =ᵐ[
      AddCircle.haarAddCircle] fun t ↦ ‖(ψLp - pLp) t‖ ^ 2 := by
    filter_upwards [hψ_mem.coeFn_toLp, hsumLp_ae, Lp.coeFn_sub ψLp pLp] with t ht1 ht2 ht3
    rw [ht3, Pi.sub_apply, ht1, ht2]
  rw [hint_eq, integral_congr_ae hdiff_ae]
  have hnorm_sq : ∫ t : UnitAddCircle, ‖(ψLp - pLp) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ‖ψLp - pLp‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change ∫ t : UnitAddCircle, ‖(ψLp - pLp) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      (∫ a : UnitAddCircle, inner ℂ ((ψLp - pLp) a) ((ψLp - pLp) a) ∂AddCircle.haarAddCircle).re
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (ψLp - pLp) (ψLp - pLp))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) ((ψLp - pLp) t)
  rw [hnorm_sq]
  rw [dist_eq_norm] at hp_dist
  exact pow_le_pow_left₀ (norm_nonneg _) hp_dist.le 2

private lemma sq_norm_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  have htri : ‖∑ i ∈ S, f i‖ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le S f
  calc ‖∑ i ∈ S, f i‖ ^ 2 ≤ (∑ i ∈ S, ‖f i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = (∑ i ∈ S, (1 : ℝ) * ‖f i‖) ^ 2 := by simp
    _ ≤ (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ 1) (fun i ↦ ‖f i‖)
    _ = (S.card : ℝ) * ∑ i ∈ S, ‖f i‖ ^ 2 := by simp

private lemma sq_norm_add_three_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])
  calc ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ S, f i N) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If `T_n` (`n ≥ 1`) preserve `Complex.unitCircleMeasure` and Cesàro averages of `e_ℓ ∘ T_n`
tend to `0` in `L^2(∂𝔻)` for every integer `ℓ ≥ 1`, then `{T_n}` is ergodic. -/
theorem tendsto_isErgodicSeq_unitCircleMeasure_of_trigMonomial {T : ℕ → ℂ → ℂ}
    (hmp : ∀ n, 1 ≤ n →
      MeasurePreserving (T n) Complex.unitCircleMeasure Complex.unitCircleMeasure)
    (hpos : ∀ ℓ : ℕ, 1 ≤ ℓ →
      Tendsto (fun N : ℕ ↦
        ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial (ℓ : ℤ) (T n ξ)‖ ^ 2
          ∂Complex.unitCircleMeasure) atTop (𝓝 0)) :
    IsErgodicSeq Complex.unitCircleMeasure T := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hall_int : ∀ k : ℤ,
      Tendsto (fun N : ℕ ↦
        ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
          ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2
          ∂Complex.unitCircleMeasure) atTop (𝓝 0) := by
    intro k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk0 : k ≠ 0 := hk.ne
      rw [integral_trigMonomial_eq_zero hk0]
      simp only [sub_zero]
      have hℓ : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      refine (hpos k.natAbs hℓ).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      refine integral_congr_ae ?_
      have hae_set : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∀ n ∈ Finset.Icc 1 N,
          T n ξ ∈ Complex.unitCircleSet :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun n hn ↦
          (hmp n (Finset.mem_Icc.mp hn).1).quasiMeasurePreserving.ae Complex.ae_mem_unitCircleSet
      filter_upwards [hae_set] with ξ hξ
      have hsum_star :
          (∑ n ∈ Finset.Icc 1 N, trigMonomial (k.natAbs : ℤ) (T n ξ)) =
          star (∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [star_trigMonomial_of_mem_unitCircleSet k (hξ n hn), trigMonomial_def,
          trigMonomial_def]
        congr 1
        omega
      rw [hsum_star, norm_mul, norm_star, ← norm_mul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcard : (Finset.Icc 1 N).card = N := by simp
      simp [hcard, inv_mul_cancel₀ hN0]
    · have hk0 : k ≠ 0 := hk.ne'
      rw [integral_trigMonomial_eq_zero hk0]
      simp only [sub_zero]
      have hℓ : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      have hcast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk.le
      simpa [hcast] using hpos k.natAbs hℓ
  have hpoly : ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      Tendsto (fun N : ℕ ↦
        ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ S, c k * trigMonomial k (T n ξ)) -
          ∫ η, (∑ k ∈ S, c k * trigMonomial k η) ∂Complex.unitCircleMeasure‖ ^ 2
          ∂Complex.unitCircleMeasure) atTop (𝓝 0) := by
    intro S c
    by_cases hS : S.card = 0
    · rw [Finset.card_eq_zero.mp hS]
      simp
    · have hintP : ∫ η, (∑ k ∈ S, c k * trigMonomial k η) ∂Complex.unitCircleMeasure =
          ∑ k ∈ S, c k * ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure := by
        rw [integral_finset_sum_aux]
        · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
        · intro k _
          exact ((memLp_trigMonomial k).integrable one_le_two).const_mul (c k)
      have hbound : ∀ N : ℕ,
          (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ S, c k * trigMonomial k (T n ξ)) -
            ∫ η, (∑ k ∈ S, c k * trigMonomial k η) ∂Complex.unitCircleMeasure‖ ^ 2
            ∂Complex.unitCircleMeasure) ≤
          (S.card : ℝ) * ∑ k ∈ S, ‖c k‖ ^ 2 *
            ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
              ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2
              ∂Complex.unitCircleMeasure := by
        intro N
        have hpt : ∀ ξ : ℂ,
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ S, c k * trigMonomial k (T n ξ)) -
              ∫ η, (∑ k ∈ S, c k * trigMonomial k η) ∂Complex.unitCircleMeasure‖ ^ 2 ≤
            (S.card : ℝ) * ∑ k ∈ S, ‖c k‖ ^ 2 *
              ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
                ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2 := by
          intro ξ
          have hlin :
              (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ S, c k * trigMonomial k (T n ξ)) -
                ∫ η, (∑ k ∈ S, c k * trigMonomial k η) ∂Complex.unitCircleMeasure =
              ∑ k ∈ S, c k * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
                ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure) := by
            rw [hintP, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.mul_sum]
            ring
          rw [hlin]
          calc ‖∑ k ∈ S, c k * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
                  ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure)‖ ^ 2
              ≤ (S.card : ℝ) * ∑ k ∈ S, ‖c k * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
                  trigMonomial k (T n ξ) - ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure)‖ ^ 2 :=
                sq_norm_finset_sum_le S _
            _ = (S.card : ℝ) * ∑ k ∈ S, ‖c k‖ ^ 2 *
                  ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
                    ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2 := by
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_mul, mul_pow]
        have hint_term : ∀ k ∈ S, Integrable (fun ξ ↦
            ‖c k‖ ^ 2 * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
              ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2)
            Complex.unitCircleMeasure := by
          intro k _
          refine Integrable.const_mul (Integrable.of_bound ?_ (2 ^ 2) ?_) _
          · have hm_sum : Measurable (fun ξ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
                trigMonomial k (T n ξ) - ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure) := by
              refine (measurable_const.mul (Finset.measurable_fun_sum _ fun n hn ↦
                (measurable_trigMonomial k).comp
                  (hmp n (Finset.mem_Icc.mp hn).1).measurable)).sub measurable_const
            exact (hm_sum.norm.pow_const 2).aestronglyMeasurable
          · have hae_set : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∀ n ∈ Finset.Icc 1 N,
                T n ξ ∈ Complex.unitCircleSet :=
              (ae_ball_iff (Finset.countable_toSet _)).mpr fun n hn ↦
                (hmp n (Finset.mem_Icc.mp hn).1).quasiMeasurePreserving.ae
                  Complex.ae_mem_unitCircleSet
            filter_upwards [hae_set] with ξ hξ
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            have hb1 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ)‖ ≤ 1 := by
              rcases Nat.eq_zero_or_pos N with rfl | hN
              · simp
              · rw [norm_mul, norm_inv, Complex.norm_natCast,
                  inv_mul_le_iff₀ (Nat.cast_pos.mpr hN), mul_one]
                refine (norm_sum_le _ _).trans ?_
                have hle1 : ∑ n ∈ Finset.Icc 1 N, ‖trigMonomial k (T n ξ)‖ ≤
                    ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
                  Finset.sum_le_sum fun n hn ↦ (norm_trigMonomial_eq_one k (hξ n hn)).le
                simpa using hle1
            have hb2 : ‖∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ≤ 1 := by
              refine (norm_integral_le_integral_norm _).trans ?_
              have hae1 : (fun η ↦ ‖trigMonomial k η‖) =ᵐ[Complex.unitCircleMeasure]
                  fun _ ↦ (1 : ℝ) :=
                Complex.ae_mem_unitCircleSet.mono fun η hη ↦ norm_trigMonomial_eq_one k hη
              rw [integral_congr_ae hae1, integral_const]
              simp
            linarith [norm_sub_le ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ))
              (∫ η, trigMonomial k η ∂Complex.unitCircleMeasure)]
        calc (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ k ∈ S, c k * trigMonomial k (T n ξ)) -
                ∫ η, (∑ k ∈ S, c k * trigMonomial k η) ∂Complex.unitCircleMeasure‖ ^ 2
                ∂Complex.unitCircleMeasure)
            ≤ ∫ ξ, ((S.card : ℝ) * ∑ k ∈ S, ‖c k‖ ^ 2 *
                ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
                  ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2)
                ∂Complex.unitCircleMeasure := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
                ((integrable_finset_sum_aux S _ hint_term).const_mul _)
                (Eventually.of_forall hpt)
          _ = (S.card : ℝ) * ∑ k ∈ S, ‖c k‖ ^ 2 *
                ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
                  ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2
                ∂Complex.unitCircleMeasure := by
              rw [integral_const_mul, integral_finset_sum_aux S _ hint_term]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      have hrhs_tend : Tendsto (fun N : ℕ ↦
          (S.card : ℝ) * ∑ k ∈ S, ‖c k‖ ^ 2 *
            ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
              ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2
              ∂Complex.unitCircleMeasure) atTop (𝓝 0) := by
        have hsum := tendsto_finset_sum_zero S
          (fun k N ↦ ‖c k‖ ^ 2 *
            ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, trigMonomial k (T n ξ) -
              ∫ η, trigMonomial k η ∂Complex.unitCircleMeasure‖ ^ 2
              ∂Complex.unitCircleMeasure)
          fun k _ ↦ by simpa using (hall_int k).const_mul (‖c k‖ ^ 2)
        simpa using hsum.const_mul (S.card : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hbound)
  intro φ hφ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := Real.sqrt (ε / 12)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨S, c, happrox⟩ := exists_trigPoly_approx_L2 hφ hδ
  let P : ℂ → ℂ := fun ξ ↦ ∑ k ∈ S, c k * trigMonomial k ξ
  have hP_memLp : MemLp P 2 Complex.unitCircleMeasure :=
    memLp_finset_sum_aux S _ fun k _ ↦ (memLp_trigMonomial k).const_mul (c k)
  have hdiff_memLp : MemLp (fun ξ ↦ φ ξ - P ξ) 2 Complex.unitCircleMeasure := hφ.sub hP_memLp
  have hP_tend : Tendsto (fun N : ℕ ↦
      ∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
        ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2 ∂Complex.unitCircleMeasure) atTop (𝓝 0) :=
    hpoly S c
  have hP_ev : ∀ᶠ N : ℕ in atTop,
      (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
        ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2 ∂Complex.unitCircleMeasure) < ε / 6 :=
    (Metric.tendsto_nhds.mp hP_tend (ε / 6) (by positivity)).mono fun N hN ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hN
      exact hN
  filter_upwards [hP_ev, Filter.eventually_ge_atTop 1] with N hPN hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit_pt : ∀ ξ : ℂ,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (T n ξ) -
        ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2 ≤
      3 * (‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2 +
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
          ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2 +
        ‖∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2) := by
    intro ξ
    have heq : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (T n ξ) -
          ∫ η, φ η ∂Complex.unitCircleMeasure =
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))) +
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
            ∫ η, P η ∂Complex.unitCircleMeasure) +
          (∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure) := by
      rw [Finset.sum_sub_distrib, mul_sub]
      ring
    rw [heq]
    exact sq_norm_add_three_le _ _ _
  have hterm1 :
      (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2
        ∂Complex.unitCircleMeasure) ≤ δ ^ 2 := by
    have hpt1 : ∀ ξ : ℂ,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖φ (T n ξ) - P (T n ξ)‖ ^ 2 := by
      intro ξ
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      have hcard : (Finset.Icc 1 N).card = N := by simp
      have hcs := sq_norm_finset_sum_le (Finset.Icc 1 N) (fun n ↦ φ (T n ξ) - P (T n ξ))
      rw [hcard] at hcs
      calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖φ (T n ξ) - P (T n ξ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖φ (T n ξ) - P (T n ξ)‖ ^ 2 := by
            field_simp [hNpos.ne']
    have hint_n : ∀ n ∈ Finset.Icc 1 N,
        Integrable (fun ξ ↦ ‖φ (T n ξ) - P (T n ξ)‖ ^ 2) Complex.unitCircleMeasure := by
      intro n hn
      have hcomp := hdiff_memLp.comp_measurePreserving (hmp n (Finset.mem_Icc.mp hn).1)
      exact (hcomp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (Eventually.of_forall fun ξ ↦ by simp)
    calc (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2
            ∂Complex.unitCircleMeasure)
        ≤ ∫ ξ, ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖φ (T n ξ) - P (T n ξ)‖ ^ 2)
            ∂Complex.unitCircleMeasure := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((integrable_finset_sum_aux _ _ hint_n).const_mul _)
            (Eventually.of_forall hpt1)
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ∫ ξ, ‖φ (T n ξ) - P (T n ξ)‖ ^ 2 ∂Complex.unitCircleMeasure := by
          rw [integral_const_mul, integral_finset_sum_aux _ _ hint_n]
      _ = (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N,
            ∫ ξ, ‖φ ξ - P ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
          congr 1
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hmpn := hmp n (Finset.mem_Icc.mp hn).1
          have haesm_sq :
              AEStronglyMeasurable (fun ξ ↦ ‖φ ξ - P ξ‖ ^ 2) Complex.unitCircleMeasure :=
            (continuous_pow 2).comp_aestronglyMeasurable hdiff_memLp.aestronglyMeasurable.norm
          conv_rhs => rw [← hmpn.map_eq]
          exact (integral_map hmpn.measurable.aemeasurable (hmpn.map_eq.symm ▸ haesm_sq)).symm
      _ = ∫ ξ, ‖φ ξ - P ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
          have hcard : (Finset.Icc 1 N).card = N := by simp
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]
      _ ≤ δ ^ 2 := happrox
  have hterm3 :
      ‖∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2 ≤ δ ^ 2 := by
    have hsub_int : ∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure =
        ∫ η, (P η - φ η) ∂Complex.unitCircleMeasure :=
      (integral_sub (hP_memLp.integrable one_le_two) (hφ.integrable one_le_two)).symm
    rw [hsub_int]
    let m1 : ℝ := ∫ η, ‖P η - φ η‖ ∂Complex.unitCircleMeasure
    have hint1 : Integrable (fun η ↦ ‖P η - φ η‖) Complex.unitCircleMeasure :=
      ((hP_memLp.sub hφ).integrable one_le_two).norm
    have hint2 : Integrable (fun η ↦ ‖P η - φ η‖ ^ 2) Complex.unitCircleMeasure :=
      ((hP_memLp.sub hφ).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (Eventually.of_forall fun η ↦ by simp)
    have hvar : 0 ≤ ∫ η, (‖P η - φ η‖ - m1) ^ 2 ∂Complex.unitCircleMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp_var : ∫ η, (‖P η - φ η‖ - m1) ^ 2 ∂Complex.unitCircleMeasure =
        (∫ η, ‖P η - φ η‖ ^ 2 ∂Complex.unitCircleMeasure) - m1 ^ 2 := by
      have hfn : (fun η ↦ (‖P η - φ η‖ - m1) ^ 2) =
          (fun η ↦ ‖P η - φ η‖ ^ 2 - 2 * m1 * ‖P η - φ η‖ + m1 ^ 2) := by
        ext η; ring
      have hadd := integral_add (hint2.sub (hint1.const_mul (2 * m1))) (integrable_const (m1 ^ 2))
      have hsub := integral_sub hint2 (hint1.const_mul (2 * m1))
      simp only [Pi.sub_apply] at hadd hsub
      rw [hfn, hadd, hsub, integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      change (∫ η, ‖P η - φ η‖ ^ 2 ∂Complex.unitCircleMeasure) - 2 * m1 * m1 + m1 ^ 2 = _
      ring
    have hcs : m1 ^ 2 ≤ ∫ η, ‖P η - φ η‖ ^ 2 ∂Complex.unitCircleMeasure := by linarith
    calc ‖∫ η, (P η - φ η) ∂Complex.unitCircleMeasure‖ ^ 2
        ≤ m1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ ∫ η, ‖P η - φ η‖ ^ 2 ∂Complex.unitCircleMeasure := hcs
      _ = ∫ η, ‖φ η - P η‖ ^ 2 ∂Complex.unitCircleMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
          dsimp only
          rw [norm_sub_rev]
      _ ≤ δ ^ 2 := happrox
  have hint_t1 : Integrable (fun ξ ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
      (φ (T n ξ) - P (T n ξ))‖ ^ 2) Complex.unitCircleMeasure := by
    have hm : MemLp (fun ξ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N, (φ (T n ξ) - P (T n ξ)))
        2 Complex.unitCircleMeasure :=
      MemLp.const_mul (memLp_finset_sum_aux (Finset.Icc (1 : ℕ) N) _ fun n hn ↦
        hdiff_memLp.comp_measurePreserving (hmp n (Finset.mem_Icc.mp hn).1)) _
    exact (hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hint_t2 : Integrable (fun ξ ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N, P (T n ξ) -
      ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2) Complex.unitCircleMeasure := by
    have hm : MemLp (fun ξ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N, P (T n ξ) -
        ∫ η, P η ∂Complex.unitCircleMeasure) 2 Complex.unitCircleMeasure :=
      (MemLp.const_mul (memLp_finset_sum_aux (Finset.Icc (1 : ℕ) N) _ fun n hn ↦
        hP_memLp.comp_measurePreserving (hmp n (Finset.mem_Icc.mp hn).1)) _).sub
        (memLp_const _)
    exact (hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have htotal_le :
      (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (T n ξ) -
        ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2 ∂Complex.unitCircleMeasure) ≤
      3 * ((∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2
          ∂Complex.unitCircleMeasure) +
        (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
          ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2 ∂Complex.unitCircleMeasure) +
        ‖∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2) := by
    calc (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (T n ξ) -
            ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2 ∂Complex.unitCircleMeasure)
        ≤ ∫ ξ, (3 * (‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2 +
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
              ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2 +
            ‖∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2))
            ∂Complex.unitCircleMeasure := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (((hint_t1.add hint_t2).add (integrable_const _)).const_mul 3)
            (Eventually.of_forall hsplit_pt)
      _ = 3 * ((∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (T n ξ) - P (T n ξ))‖ ^ 2
              ∂Complex.unitCircleMeasure) +
            (∫ ξ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, P (T n ξ) -
              ∫ η, P η ∂Complex.unitCircleMeasure‖ ^ 2 ∂Complex.unitCircleMeasure) +
            ‖∫ η, P η ∂Complex.unitCircleMeasure - ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2) := by
          rw [integral_const_mul]
          congr 1
          have hadd1 := integral_add (hint_t1.add hint_t2)
            (integrable_const (‖∫ η, P η ∂Complex.unitCircleMeasure -
              ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2))
          have hadd2 := integral_add hint_t1 hint_t2
          simp only [Pi.add_apply] at hadd1 hadd2
          rw [hadd1, hadd2, integral_const]
          simp
  have hδsq : δ ^ 2 = ε / 12 := Real.sq_sqrt (by positivity)
  linarith

/-- **Theorem 1.2 (`\label{thm:ergodic}`)**: for a sequence `{g_n}` of inner functions fixing `0`,
the boundary composition sequence `{\hat{G}_n}` is ergodic on `(∂𝔻, m)` if and only if
`lim_{N → ∞} Re(N⁻² ∑_{m=1}^{N-1} ∑_{n=m+1}^N ((G_m^n)'(0))^ℓ) = 0` for every integer `ℓ ≥ 1`. -/
theorem isErgodicSeq_innerBoundarySeq_iff {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) :
    IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
            ((deriv (innerCompBlock g m n) 0) ^ ℓ).re) atTop (𝓝 0) := by
  constructor
  · intro herg ℓ hℓ
    have hmon := herg (trigMonomial (ℓ : ℤ)) (memLp_trigMonomial (ℓ : ℤ))
    have hℓ0 : (ℓ : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
    rw [integral_trigMonomial_eq_zero hℓ0] at hmon
    simp only [sub_zero] at hmon
    have hcongr : Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ + 2 * (((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
            ((deriv (innerCompBlock g m n) 0) ^ ℓ).re)) atTop (𝓝 0) := by
      refine hmon.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact l2_avg_trigMonomial_eq hg hg0 hℓ hN
    have hsub := hcongr.sub tendsto_one_div_atTop_nhds_zero_nat
    have hlim2 : Tendsto (fun N : ℕ ↦
        2 * (((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
            ((deriv (innerCompBlock g m n) 0) ^ ℓ).re)) atTop (𝓝 0) := by
      simpa [one_div] using hsub
    simpa using hlim2.const_mul (2 : ℝ)⁻¹
  · intro hcond
    refine tendsto_isErgodicSeq_unitCircleMeasure_of_trigMonomial
      (fun n _ ↦ measurePreserving_innerBoundarySeq hg hg0 n) fun ℓ hℓ ↦ ?_
    have hlim : Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ + 2 * (((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
            ((deriv (innerCompBlock g m n) 0) ^ ℓ).re)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat.add ((hcond ℓ hℓ).const_mul 2)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (l2_avg_trigMonomial_eq hg hg0 hℓ hN).symm

end ErgodicCriterion

end Papers.arxiv_2405_06411
