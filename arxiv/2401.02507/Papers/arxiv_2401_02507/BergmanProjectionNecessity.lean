module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanProjectionSufficiency

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Necessity Estimates for the Bergman Projection

Formalization of the rectangular test-function lower and upper bounds, cone geometry estimates,
weight integral bounds, and the strict/critical necessity case
(`param_lt_of_isBergmanProjBounded_case1`) from Section 3 of Jean-Marcel Tanoh Dje, Felix Ofori,
and Benoît F. Sehba, *Boundedness of
the Bergman projection on some weighted mixed norm Lebesgue spaces of the upper-half space*
(`arXiv:2401.02507v1`, `main.tex`, ll. 390–476).

## Main declarations

* `bergmanProj_rect_lower`, `bergmanProj_box_bound`:
  pointwise and mixed-norm lower/upper estimates for $P_\beta$ applied to rectangular indicator
  functions supported in cones at angle $\theta_0 \in \{\pi/2, \pi\}$.
* `cone_geom_pi2`, `cone_geom_pi`:
  cone sector and distance bounds for $\theta_0 = \pi/2$ and $\theta_0 = \pi$.
* `weightOmega_rpow_sq_bound`, `lintegral_weightOmega_Ioo_ge`,
  `weightOmega_le_of_Ioo_one_two`, `weightOmega_le_of_Ioo_zero_one_false`:
  slow-variation and interval bounds for $\omega(y) = \mathcal{T}_\Phi^{\vec{\varepsilon}}(y)$.
* `param_lt_of_isBergmanProjBounded_case1`:
  necessity contradiction in the strict regime $q(\beta + 1) < \alpha + 1$ and the endpoint
  logarithmic regime $q = 1$, $\beta = \alpha$, $k < 0$, $\varepsilon_1 = \mathrm{true}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 3 (`ll. 414–458`, `ll. 473–476`): necessity estimates for `\label{prop:main1}` and
  `\label{prop:largep}`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2401_02507
noncomputable section
open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### Rectangular Test-Function Estimates and Strict-Case Necessity -/

section NecessityEstimates

lemma measurable_rect_indicator {S_v S_u : Set ℝ}
    (hSv : MeasurableSet S_v) (hSu : MeasurableSet S_u)
    {gv gu : ℝ → ℝ} (hgv : Measurable gv) (hgu : Measurable gu) :
    Measurable (fun w : ℂ ↦
      (S_v ×ˢ S_u).indicator (fun p : ℝ × ℝ ↦ ((gv p.1 * gu p.2 : ℝ) : ℂ)) (w.im, w.re)) :=
  ((Complex.continuous_ofReal.measurable.comp ((hgv.comp measurable_fst).mul
    (hgu.comp measurable_snd))).indicator (hSv.prod hSu)).comp
    (Complex.continuous_im.measurable.prodMk Complex.continuous_re.measurable)

lemma aestronglyMeasurable_uhp_rect_indicator (μ : Measure ℝ) {S_v S_u : Set ℝ}
    (hSv : MeasurableSet S_v) (hSu : MeasurableSet S_u)
    {gv gu : ℝ → ℝ} (hgv : Measurable gv) (hgu : Measurable gu) :
    AEStronglyMeasurable (fun yx : ℝ × ℝ ↦
      (S_v ×ˢ S_u).indicator (fun p : ℝ × ℝ ↦ ((gv p.1 * gu p.2 : ℝ) : ℂ))
        ((uhpCoord yx).im, (uhpCoord yx).re)) (μ.prod volume) := by
  have heq : (fun yx : ℝ × ℝ ↦
      (S_v ×ˢ S_u).indicator (fun p : ℝ × ℝ ↦ ((gv p.1 * gu p.2 : ℝ) : ℂ))
        ((uhpCoord yx).im, (uhpCoord yx).re)) =
      (S_v ×ˢ S_u).indicator (fun p : ℝ × ℝ ↦ ((gv p.1 * gu p.2 : ℝ) : ℂ)) := by ext yx; simp
  rw [heq]
  exact ((Complex.continuous_ofReal.measurable.comp ((hgv.comp measurable_fst).mul
    (hgu.comp measurable_snd))).indicator (hSv.prod hSu)).aestronglyMeasurable

lemma bergmanProj_rect_lower {β : ℝ} (hβ : -1 < β)
    {S_v S_u T_u : Set ℝ} (hSv : MeasurableSet S_v) (hSu : MeasurableSet S_u)
    (hTu : MeasurableSet T_u) (hTu_sub : T_u ⊆ S_u)
    {gv gu : ℝ → ℝ} (hgv_meas : Measurable gv) (hgu_meas : Measurable gu)
    (hgv_nn : ∀ v ∈ S_v, 0 ≤ gv v) (hgu_nn : ∀ u ∈ S_u, 0 ≤ gu u)
    (hgv_int : IntegrableOn (fun v : ℝ ↦ gv v * v ^ β) S_v) (hgu_int : IntegrableOn gu S_u)
    (hSv_pos : S_v ⊆ Set.Ioi 0)
    {y x θ₀ R_lo R_up : ℝ} (hθ₀ : θ₀ = Real.pi / 2 ∨ θ₀ = Real.pi) (hRlo : 0 < R_lo)
    (hcone : ∀ v ∈ S_v, ∀ u ∈ S_u,
      R_lo ≤ (Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
      |(Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
        min (1 / 2) (1 / (5 * (2 + β))) *
          (Complex.exp ((-θ₀ : ℝ) * Complex.I) *
            (uhpCoord (y, x) - star (uhpCoord (v, u)))).re)
    (hθ₀_im : θ₀ = Real.pi → ∀ v ∈ S_v, ∀ u ∈ S_u,
      (Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).im ≤ 0)
    (hgeom : ∀ v ∈ S_v, ∀ u ∈ T_u,
      ‖Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ R_up) :
    ‖bergmanConst β‖ * ((1 / 2) * R_up ^ (-(2 + β))) *
        (∫ v in S_v, gv v * v ^ β) * (∫ u in T_u, gu u) ≤
      ‖bergmanProj β
        (fun w : ℂ ↦ (S_v ×ˢ S_u).indicator (fun p : ℝ × ℝ ↦ ((gv p.1 * gu p.2 : ℝ) : ℂ))
          (w.im, w.re))
        (uhpCoord (y, x))‖ := by
  have hs : 0 < 2 + β := by linarith
  set z := uhpCoord (y, x)
  let f : ℂ → ℂ := fun w ↦
    (S_v ×ˢ S_u).indicator (fun p : ℝ × ℝ ↦ ((gv p.1 * gu p.2 : ℝ) : ℂ)) (w.im, w.re)
  let u₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  let u₀_inv : ℂ := Complex.exp ((-θ₀ : ℝ) * Complex.I)
  have hu₀_ne : u₀ ≠ 0 := Complex.exp_ne_zero _
  have hcpow_split : ∀ v ∈ S_v, ∀ u ∈ S_u,
      ((z - star (uhpCoord (v, u))) ^ ((2 + β : ℝ) : ℂ))⁻¹ =
        (u₀ ^ ((-(2 + β) : ℝ) : ℂ)) *
          ((u₀_inv * (z - star (uhpCoord (v, u)))) ^ ((-(2 + β) : ℝ) : ℂ)) := by
    intro v hv u hu
    obtain ⟨hre_lo, him'⟩ := hcone v hv u hu
    set η := u₀_inv * (z - star (uhpCoord (v, u)))
    have hre' : 0 < η.re := lt_of_lt_of_le hRlo hre_lo
    have hη_ne : η ≠ 0 := fun h ↦ by rw [h, zero_re] at hre'; exact lt_irrefl 0 hre'
    obtain ⟨harg_lo, harg_hi⟩ := abs_lt.mp (by
      calc |η.arg| ≤ 2 / (5 * (2 + β)) := abs_arg_le_of_small_im hs hre' him'
        _ ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ < Real.pi / 4 := by linarith [Real.two_le_pi])
    have harg_u₀ : u₀.arg = θ₀ := by
      dsimp [u₀]; rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      rcases hθ₀ with rfl | rfl <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsum_arg : u₀.arg + η.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_u₀]; rcases hθ₀ with rfl | rfl
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · have harg_le : η.arg ≤ 0 := by
          rw [Complex.arg, ite_eq_left_iff.mpr fun h ↦ absurd hre'.le h]
          exact Real.arcsin_nonpos.mpr
            (div_nonpos_of_nonpos_of_nonneg (hθ₀_im rfl v hv u hu) (norm_nonneg η))
        exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hu₀_mul : u₀ * η = z - star (uhpCoord (v, u)) := by
      dsimp [η, u₀, u₀_inv]; rw [← mul_assoc, ← Complex.exp_add,
        show (θ₀ : ℂ) * Complex.I + ((-θ₀ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero, one_mul]
    rw [← hu₀_mul, ← Complex.cpow_neg, ← Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hu₀_ne hη_ne),
      Complex.cpow_def_of_ne_zero hu₀_ne, Complex.cpow_def_of_ne_zero hη_ne,
      Complex.log_mul hu₀_ne hη_ne hsum_arg, add_mul, Complex.exp_add]
  have hprod_int : IntegrableOn (fun q : ℝ × ℝ ↦ (gv q.1 * q.1 ^ β) * gu q.2) (S_v ×ˢ S_u) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hgv_int.mul_prod hgu_int
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    ((u₀_inv * (z - star (uhpCoord p))) ^ ((-(2 + β) : ℝ) : ℂ)) *
      (((gv p.1 * p.1 ^ β) * gu p.2 : ℝ) : ℂ)
  have hproj_eq : bergmanProj β f z =
      bergmanConst β * (u₀ ^ ((-(2 + β) : ℝ) : ℂ)) * ∫ p : ℝ × ℝ in S_v ×ˢ S_u, ψ p := by
    rw [bergmanProj_def, ← map_uhpCoordEquiv_restrict_Ioi,
      integral_map uhpCoordEquiv.measurable.aemeasurable]
    · have hcongr : (fun p : ℝ × ℝ ↦
          bergmanKernel β z (uhpCoordEquiv p) * f (uhpCoordEquiv p) *
            ((uhpCoordEquiv p).im ^ β : ℝ)) =
          fun p : ℝ × ℝ ↦
            bergmanConst β * (u₀ ^ ((-(2 + β) : ℝ) : ℂ)) * (S_v ×ˢ S_u).indicator ψ p := by
        ext p; rw [uhpCoordEquiv_apply]; by_cases hp : p ∈ S_v ×ˢ S_u
        · simp only [f, ψ, uhpCoord_im, uhpCoord_re, Set.indicator_of_mem hp, bergmanKernel_def,
            div_eq_mul_inv]
          rw [hcpow_split p.1 hp.1 p.2 hp.2]; push_cast; ring
        · simp [f, hp]
      rw [hcongr, integral_const_mul, integral_indicator (hSv.prod hSu)]
      congr 2; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        Measure.restrict_restrict_of_subset hSv_pos]
    · rw [map_uhpCoordEquiv_restrict_Ioi]
      have hm_ker : Measurable (fun w : ℂ ↦ bergmanKernel β z w * ((w.im ^ β : ℝ) : ℂ)) := by
        simp only [bergmanKernel_def]
        exact (measurable_const.div
          ((measurable_const.sub Complex.continuous_conj.measurable).pow_const _)).mul
          (Complex.continuous_ofReal.measurable.comp
            (Complex.continuous_im.measurable.pow_const β))
      exact ((hm_ker.mul (measurable_rect_indicator hSv hSu hgv_meas hgu_meas)).aestronglyMeasurable
        ).congr (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring)
  have hint_c : IntegrableOn ψ (S_v ×ˢ S_u) := by
    have hm_eta : Measurable (fun p : ℝ × ℝ ↦
        (u₀_inv * (z - star (uhpCoord p))) ^ ((-(2 + β) : ℝ) : ℂ)) :=
      (measurable_const.mul (measurable_const.sub
        (Complex.continuous_conj.measurable.comp
          (Complex.continuous_ofReal.measurable.comp measurable_snd |>.add
            ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
              measurable_const))))).pow_const _
    refine (hprod_int.const_mul (R_lo ^ (-(2 + β)))).mono'
      (hm_eta.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod_int.aestronglyMeasurable))
      ((ae_restrict_iff' (hSv.prod hSu)).mpr (Eventually.of_forall fun p hp ↦ ?_))
    have hre : 0 < (u₀_inv * (z - star (uhpCoord p))).re :=
      lt_of_lt_of_le hRlo (hcone p.1 hp.1 p.2 hp.2).1
    have hη_ne : u₀_inv * (z - star (uhpCoord p)) ≠ 0 :=
      fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hsc_nn : 0 ≤ (gv p.1 * p.1 ^ β) * gu p.2 :=
      mul_nonneg (mul_nonneg (hgv_nn p.1 hp.1) (Real.rpow_nonneg (hSv_pos hp.1).le β))
        (hgu_nn p.2 hp.2)
    dsimp only [ψ]
    rw [norm_mul, norm_cpow_ofReal_of_ne_zero hη_ne, Complex.norm_real,
      Real.norm_of_nonneg hsc_nn]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hRlo
      ((hcone p.1 hp.1 p.2 hp.2).1.trans (Complex.re_le_norm _)) (by linarith)) hsc_nn
  have hre_ge : ((1 / 2) * R_up ^ (-(2 + β))) *
      (∫ v in S_v, gv v * v ^ β) * (∫ u in T_u, gu u) ≤
      (∫ p : ℝ × ℝ in S_v ×ˢ S_u, ψ p).re := by
    change _ ≤ Complex.reCLM (∫ p : ℝ × ℝ in S_v ×ˢ S_u, ψ p)
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    have hre_int : IntegrableOn (fun p : ℝ × ℝ ↦ Complex.reCLM (ψ p)) (S_v ×ˢ S_u) :=
      Complex.reCLM.integrable_comp hint_c
    have hnonneg_S : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (S_v ×ˢ S_u), 0 ≤ Complex.reCLM (ψ p) := by
      refine (ae_restrict_iff' (hSv.prod hSu)).mpr (Eventually.of_forall fun p hp ↦ ?_)
      obtain ⟨hre_lo, him⟩ := hcone p.1 hp.1 p.2 hp.2
      dsimp only [ψ]; simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonneg ((by positivity : (0 : ℝ) ≤ 1 / 2 * ‖u₀_inv * (z - star (uhpCoord p))‖ ^
        (-(2 + β))).trans (re_cpow_neg_ge_of_small_im hs (lt_of_lt_of_le hRlo hre_lo) him))
        (mul_nonneg (mul_nonneg (hgv_nn p.1 hp.1) (Real.rpow_nonneg (hSv_pos hp.1).le β))
          (hgu_nn p.2 hp.2))
    have hmono := setIntegral_mono_on
      ((hprod_int.mono_set (Set.prod_mono Subset.rfl hTu_sub)).const_mul
        ((1 / 2) * R_up ^ (-(2 + β))))
      (hre_int.mono_set (Set.prod_mono Subset.rfl hTu_sub)) (hSv.prod hTu) fun p hp ↦ by
        obtain ⟨hre_lo, him⟩ := hcone p.1 hp.1 p.2 (hTu_sub hp.2)
        have hre : 0 < (u₀_inv * (z - star (uhpCoord p))).re := lt_of_lt_of_le hRlo hre_lo
        dsimp only [ψ]; simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hre (Complex.re_le_norm _))
            (hgeom p.1 hp.1 p.2 hp.2) (by linarith))
          (by norm_num)).trans (re_cpow_neg_ge_of_small_im hs hre him))
          (mul_nonneg (mul_nonneg (hgv_nn p.1 hp.1) (Real.rpow_nonneg (hSv_pos hp.1).le β))
            (hgu_nn p.2 (hTu_sub hp.2)))
    rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun v ↦ gv v * v ^ β) (g := gu), ← mul_assoc,
      Measure.prod_restrict, ← Measure.volume_eq_prod] at hmono
    exact hmono.trans (setIntegral_mono_set hre_int hnonneg_S
      (ae_of_all _ (Set.prod_mono Subset.rfl hTu_sub)))
  rw [hproj_eq, norm_mul, norm_mul,
    norm_cpow_ofReal_of_ne_zero hu₀_ne, Complex.norm_exp_ofReal_mul_I, Real.one_rpow, mul_one]
  exact (mul_le_mul_of_nonneg_left
    (hre_ge.trans (Complex.re_le_norm _)) (norm_nonneg (bergmanConst β))).trans_eq' (by ring)

lemma eMixedUhNorm_rect_eq {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {S_v S_u : Set ℝ} (hSv : MeasurableSet S_v) (hSu : MeasurableSet S_u)
    (hSv_pos : S_v ⊆ Set.Ioi 0)
    {gv gu : ℝ → ℝ} (hgv_meas : Measurable gv) (hgu_meas : Measurable gu)
    (hgv_nn : ∀ v ∈ S_v, 0 ≤ gv v) (hgu_nn : ∀ u ∈ S_u, 0 ≤ gu u)
    (hIu_ne : (∫⁻ u in S_u, ENNReal.ofReal (gu u) ^ p) ≠ ∞) :
    eMixedUhNorm (omegaWeight Φ ε k) α p q
      (fun w : ℂ ↦ (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ))
        (w.im, w.re)) =
      (∫⁻ u in S_u, ENNReal.ofReal (gu u) ^ p) ^ (1 / p) *
        (∫⁻ v in S_v,
          ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
            ENNReal.ofReal (gv v) ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let f : ℂ → ℂ := fun w ↦
    (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ)) (w.im, w.re)
  let I_u : ℝ≥0∞ := (∫⁻ u in S_u, ENNReal.ofReal (gu u) ^ p) ^ (1 / p)
  have hslice : ∀ v : ℝ,
      eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) volume =
        S_v.indicator (fun v ↦ ENNReal.ofReal (gv v) * I_u) v := by
    intro v; by_cases hv : v ∈ S_v
    · rw [Set.indicator_of_mem hv]
      have hfun : (fun u : ℝ ↦ f (uhpCoord (v, u))) =
          S_u.indicator (fun u : ℝ ↦ ((gv v * gu u : ℝ) : ℂ)) := by
        ext u; dsimp [f]; rw [uhpCoord_im, uhpCoord_re]; by_cases hu : u ∈ S_u <;> simp [hv, hu]
      have hind_u : (fun u : ℝ ↦ ‖S_u.indicator (fun u ↦ ((gv v * gu u : ℝ) : ℂ)) u‖ₑ ^ p) =
          S_u.indicator (fun u : ℝ ↦ ENNReal.ofReal (gv v) ^ p * ENNReal.ofReal (gu u) ^ p) := by
        ext u; by_cases hu : u ∈ S_u
        · simp only [hu, Set.indicator_of_mem, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (hgv_nn v hv) (hgu_nn u hu)),
            ENNReal.ofReal_mul (hgv_nn v hv), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        · simp [hu, ENNReal.zero_rpow_of_pos hp0]
      rw [hfun, eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          (by exact ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul hgu_meas)).indicator hSu).aestronglyMeasurable),
        ENNReal.toReal_ofReal hp0.le, hind_u, lintegral_indicator hSu,
        lintegral_const_mul' (ENNReal.ofReal (gv v) ^ p) _
          (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (gv v) ^ p) _ (one_div_nonneg.mpr hp0.le),
        ← ENNReal.rpow_mul (ENNReal.ofReal (gv v)),
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    · simp only [hv, not_false_eq_true, Set.indicator_of_notMem]
      rw [show (fun u : ℝ ↦ f (uhpCoord (v, u))) = 0 by
        ext u; dsimp [f]; rw [uhpCoord_im, uhpCoord_re]; simp [hv], eLpNorm_zero]
  have hind_v : (fun v : ℝ ↦ ‖S_v.indicator (fun v ↦ ENNReal.ofReal (gv v) * I_u) v‖ₑ ^ q) =
      S_v.indicator (fun v : ℝ ↦ (ENNReal.ofReal (gv v) * I_u) ^ q) := by
    ext v; by_cases hv : v ∈ S_v <;> simp [hv, ENNReal.zero_rpow_of_pos hq0]
  rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
    uhpVerticalMeasure_omegaWeight_eq_lineWeightMeasure,
    show (fun y ↦ eLpNorm (fun x ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume) =
      fun v ↦ S_v.indicator (fun v ↦ ENNReal.ofReal (gv v) * I_u) v from funext hslice,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      (by exact (((ENNReal.measurable_ofReal.comp hgv_meas).mul measurable_const).indicator
        hSv).aestronglyMeasurable),
    ENNReal.toReal_ofReal hq0.le, hind_v, lintegral_lineWeightMeasure hΦ, ← lintegral_indicator hSv]
  have hcongr : ∀ v ∈ Set.Ioi (0 : ℝ),
      lineWeightDensity Φ ε k α v * S_v.indicator (fun v ↦ (ENNReal.ofReal (gv v) * I_u) ^ q) v =
      S_v.indicator (fun v ↦ I_u ^ q *
        (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) * ENNReal.ofReal (gv v) ^ q)) v := by
    intro v _; by_cases hv : v ∈ S_v
    · simp only [hv, Set.indicator_of_mem, lineWeightDensity_apply,
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le]; ring
    · simp [hv]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator hSv,
    Measure.restrict_restrict_of_subset hSv_pos, lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hq0.le
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) hIu_ne)),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, lintegral_indicator hSv]

lemma bergmanProj_box_bound {β : ℝ} (hβ : -1 < β)
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {ε : Bool × Bool} {k α p q C : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hC : ∀ f : ℂ → ℂ,
      MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p)
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
      eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) ≤
        ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f)
    {S_v S_u T_u S'_v S'_u : Set ℝ}
    (hSv : MeasurableSet S_v) (hSu : MeasurableSet S_u)
    (hTu : MeasurableSet T_u) (hTu_sub : T_u ⊆ S_u)
    (hSv' : MeasurableSet S'_v) (hSu' : MeasurableSet S'_u)
    (hSv_pos : S_v ⊆ Set.Ioi 0) (hSv'_pos : S'_v ⊆ Set.Ioi 0)
    (hSu'_fin : volume S'_u ≠ ∞)
    {gv gu : ℝ → ℝ} (hgv_meas : Measurable gv) (hgu_meas : Measurable gu)
    (hgv_nn : ∀ v ∈ S_v, 0 ≤ gv v) (hgu_nn : ∀ u ∈ S_u, 0 ≤ gu u)
    (hgv_int : IntegrableOn (fun v : ℝ ↦ gv v * v ^ β) S_v) (hgu_int : IntegrableOn gu S_u)
    (hIu_ne : (∫⁻ u in S_u, ENNReal.ofReal (gu u) ^ p) ≠ ∞)
    (hIv_ne : (∫⁻ v in S_v,
      ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) * ENNReal.ofReal (gv v) ^ q) ≠ ∞)
    {θ₀ R_lo R_up : ℝ} (hθ₀ : θ₀ = Real.pi / 2 ∨ θ₀ = Real.pi) (hRlo : 0 < R_lo)
    (hcone : ∀ y ∈ S'_v, ∀ x ∈ S'_u, ∀ v ∈ S_v, ∀ u ∈ S_u,
      R_lo ≤ (Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
      |(Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
        min (1 / 2) (1 / (5 * (2 + β))) *
          (Complex.exp ((-θ₀ : ℝ) * Complex.I) *
            (uhpCoord (y, x) - star (uhpCoord (v, u)))).re)
    (hθ₀_im : θ₀ = Real.pi → ∀ y ∈ S'_v, ∀ x ∈ S'_u, ∀ v ∈ S_v, ∀ u ∈ S_u,
      (Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).im ≤ 0)
    (hgeom : ∀ y ∈ S'_v, ∀ x ∈ S'_u, ∀ v ∈ S_v, ∀ u ∈ T_u,
      ‖Complex.exp ((-θ₀ : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ R_up) :
    ENNReal.ofReal (‖bergmanConst β‖ * ((1 / 2) * R_up ^ (-(2 + β))) *
        (∫ v in S_v, gv v * v ^ β) * (∫ u in T_u, gu u)) *
      ((volume S'_u) ^ (1 / p) *
        (∫⁻ y in S'_v, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α)) ^ (1 / q)) ≤
    ENNReal.ofReal C *
      ((∫⁻ u in S_u, ENNReal.ofReal (gu u) ^ p) ^ (1 / p) *
        (∫⁻ v in S_v,
          ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
            ENNReal.ofReal (gv v) ^ q) ^ (1 / q)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let f : ℂ → ℂ := fun w ↦
    (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ)) (w.im, w.re)
  let L : ℝ := ‖bergmanConst β‖ * ((1 / 2) * R_up ^ (-(2 + β))) *
    (∫ v in S_v, gv v * v ^ β) * (∫ u in T_u, gu u)
  have hf_eq := eMixedUhNorm_rect_eq hΦ (ε := ε) (k := k) (α := α) hp hq hSv hSu hSv_pos
    hgv_meas hgu_meas hgv_nn hgu_nn hIu_ne
  have hf_lt : eMixedUhNorm (omegaWeight Φ ε k) α p q f < ∞ := by
    change eMixedUhNorm (omegaWeight Φ ε k) α p q
      (fun w : ℂ ↦ (S_v ×ˢ S_u).indicator (fun r : ℝ × ℝ ↦ ((gv r.1 * gu r.2 : ℝ) : ℂ))
        (w.im, w.re)) < ∞
    rw [hf_eq]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hIu_ne)
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hIv_ne)
  have hSu'_eq : (∫⁻ u in S'_u, ENNReal.ofReal (1 : ℝ) ^ p) = volume S'_u := by
    simp [ENNReal.ofReal_one, ENNReal.one_rpow]
  have hL_eq : ENNReal.ofReal L = ENNReal.ofReal (max L 0) := by
    rcases le_total 0 L with hL | hL <;> simp [ENNReal.ofReal_of_nonpos, hL]
  have hlow : (∫⁻ u in S'_u, ENNReal.ofReal (1 : ℝ) ^ p) ^ (1 / p) *
      (∫⁻ y in S'_v,
        ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) *
          ENNReal.ofReal (max L 0) ^ q) ^ (1 / q) ≤
      eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) := by
    rw [← eMixedUhNorm_rect_eq hΦ (ε := ε) (k := k) (α := α) hp hq hSv' hSu' hSv'_pos
      measurable_const measurable_const (fun _ _ ↦ le_max_right L 0) (fun _ _ ↦ zero_le_one)
      (hSu'_eq ▸ hSu'_fin)]
    refine MeasureTheory.eProdLpNorm_mono_enorm_ae
      (aestronglyMeasurable_uhp_rect_indicator _ hSv' hSu' measurable_const measurable_const)
      (Eventually.of_forall fun yx ↦ ?_)
    dsimp only; rw [uhpCoord_im, uhpCoord_re]
    by_cases hyx : yx ∈ S'_v ×ˢ S'_u
    · simp only [hyx, Set.indicator_of_mem, mul_one, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (le_max_right L 0)]
      exact ENNReal.ofReal_le_ofReal (max_le (bergmanProj_rect_lower hβ hSv hSu hTu hTu_sub
        hgv_meas hgu_meas hgv_nn hgu_nn hgv_int hgu_int hSv_pos hθ₀ hRlo
        (hcone yx.1 hyx.1 yx.2 hyx.2) (fun hπ ↦ hθ₀_im hπ yx.1 hyx.1 yx.2 hyx.2)
        (hgeom yx.1 hyx.1 yx.2 hyx.2)) (norm_nonneg _))
    · simp [hyx]
  have hSv'_eq : (∫⁻ y in S'_v,
      ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) * ENNReal.ofReal (max L 0) ^ q) ^ (1 / q) =
      ENNReal.ofReal (max L 0) *
        (∫⁻ y in S'_v, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α)) ^ (1 / q) := by
    simp_rw [mul_comm (ENNReal.ofReal ((weightOmega Φ ε _) ^ k * _ ^ α))]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  rw [hSu'_eq, hSv'_eq, ← mul_assoc, mul_comm ((volume S'_u) ^ (1 / p)), mul_assoc, ← hL_eq]
    at hlow
  exact hlow.trans ((hC f (MeasureTheory.memProdLp_iff.mpr
    ⟨aestronglyMeasurable_uhp_rect_indicator _ hSv hSu hgv_meas hgu_meas, hf_lt⟩)).trans_eq
    (by rw [hf_eq]))

lemma eMixedUhNorm_lintegral_rect_ge {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {ε : Bool × Bool} {k α p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} {S_v S_u : Set ℝ}
    (hSv : MeasurableSet S_v) (hSu : MeasurableSet S_u) (hSv_pos : S_v ⊆ Set.Ioi 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ v ∈ S_v, ∀ u ∈ S_u, L ≤ ‖f (uhpCoord (v, u))‖) :
    ENNReal.ofReal L * (volume S_u) ^ (1 / p) *
      (∫⁻ v in S_v, ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α)) ≤
      ∫⁻ v in S_v, eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) volume
        ∂(lineWeightMeasure Φ ε k α) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm_Φ : AEMeasurable Φ (volume.restrict S_v) :=
    (hΦ.continuousOn.mono (hSv_pos.trans Set.Ioi_subset_Ici_self)).aemeasurable hSv
  have hm_Φinv : AEMeasurable (fun v : ℝ ↦ Φ v⁻¹) (volume.restrict S_v) :=
    (hΦ.continuousOn.comp (continuousOn_inv₀.mono fun v hv ↦ (hSv_pos hv).ne')
      fun v hv ↦ Set.mem_Ici.mpr (inv_nonneg.mpr (hSv_pos hv).le)).aemeasurable hSv
  have hm_w : AEMeasurable (fun v : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α))
      (volume.restrict S_v) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable
      ((AEMeasurable.pow_const ?_ k).mul (measurable_id.pow_const α).aemeasurable)
    have h_eq : weightOmega Φ ε = fun v : ℝ ↦ 1 +
        (if ε.1 = true then max (Real.log (Φ v⁻¹)) 0 else 0) +
        (if ε.2 = true then max (Real.log (Φ v)) 0 else 0) :=
      funext fun v ↦ weightOmega_apply Φ ε v
    rw [h_eq]
    refine (aemeasurable_const.add ?_).add ?_
    · split_ifs
      · exact (Real.measurable_log.comp_aemeasurable hm_Φinv).max aemeasurable_const
      · exact aemeasurable_const
    · split_ifs
      · exact (Real.measurable_log.comp_aemeasurable hm_Φ).max aemeasurable_const
      · exact aemeasurable_const
  rw [mul_assoc, ← lintegral_const_mul'' _ hm_w,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSv,
    ← lintegral_indicator hSv, lintegral_lineWeightMeasure hΦ,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun v ↦ ?_
  by_cases hv : v ∈ S_v
  · have hv0 : v ∈ Set.Ioi (0 : ℝ) := hSv_pos hv
    simp only [hv, hv0, Set.indicator_of_mem, lineWeightDensity_apply]
    have hSu_norm : ENNReal.ofReal L * (volume S_u) ^ (1 / p) ≤
        eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) volume := by
      calc ENNReal.ofReal L * (volume S_u) ^ (1 / p)
          = eLpNorm (fun _ : ℝ ↦ ((L : ℝ) : ℂ)) (ENNReal.ofReal p) (volume.restrict S_u) := by
            rcases eq_or_ne (volume.restrict S_u) 0 with hμ0 | hμ0
            · have hSu0 : volume S_u = 0 := by
                simpa using congr_arg (fun m : Measure ℝ ↦ m Set.univ) hμ0
              rw [hμ0, eLpNorm_measure_zero, hSu0, ENNReal.zero_rpow_of_pos (by positivity),
                mul_zero]
            · rw [eLpNorm_const ((L : ℝ) : ℂ) (ENNReal.ofReal_pos.mpr hp0).ne' hμ0,
                Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le,
                ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hL]
        _ ≤ eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) (volume.restrict S_u) :=
            eLpNorm_mono_eNorm_ae aestronglyMeasurable_const
              ((ae_restrict_iff' hSu).mpr (Eventually.of_forall fun u hu ↦ by
                rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hL]
                exact ENNReal.ofReal_le_ofReal (hbound v hv u hu)))
        _ ≤ eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
    calc ENNReal.ofReal L * ((volume S_u) ^ (1 / p) *
          ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α))
        = ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
            (ENNReal.ofReal L * (volume S_u) ^ (1 / p)) := by ring
      _ ≤ ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
            eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) volume := by gcongr
  · simp [hv]

lemma cone_geom_pi2 {δ R_lo R_up y x v u : ℝ} (hδ0 : 0 ≤ δ) (hRlo : 0 ≤ R_lo)
    (hy_lo : R_lo ≤ y + v) (hx_hi : |u - x| ≤ δ * R_lo) (hup : (y + v) + |u - x| ≤ R_up) :
    (R_lo ≤ (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
      |(Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
        δ * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
          (uhpCoord (y, x) - star (uhpCoord (v, u)))).re) ∧
    ‖Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
      (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ R_up := by
  have hrot : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
      (uhpCoord (y, x) - star (uhpCoord (v, u))) =
      ((y + v : ℝ) : ℂ) + ((u - x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]; push_cast
    rw [Complex.exp_pi_div_two_mul_I, inv_I, uhpCoord_def, uhpCoord_def, star_def]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]
  rw [hrot]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  refine ⟨⟨hy_lo, hx_hi.trans (mul_le_mul_of_nonneg_left hy_lo hδ0)⟩, ?_⟩
  calc ‖((y + v : ℝ) : ℂ) + ((u - x : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((y + v : ℝ) : ℂ)‖ + ‖((u - x : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |y + v| + |u - x| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one]; rfl
    _ ≤ R_up := by rw [abs_of_nonneg (hRlo.trans hy_lo)]; exact hup

lemma cone_geom_pi {δ R_lo R_up y x v u : ℝ} (hδ0 : 0 ≤ δ) (hRlo : 0 ≤ R_lo)
    (hux : R_lo ≤ u - x) (hyv0 : 0 < y + v) (hyv_le : y + v ≤ δ * R_lo)
    (hup : (u - x) + (y + v) ≤ R_up) :
    (R_lo ≤ (Complex.exp ((-Real.pi : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
      |(Complex.exp ((-Real.pi : ℝ) * Complex.I) *
        (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
        δ * (Complex.exp ((-Real.pi : ℝ) * Complex.I) *
          (uhpCoord (y, x) - star (uhpCoord (v, u)))).re) ∧
    (Complex.exp ((-Real.pi : ℝ) * Complex.I) *
      (uhpCoord (y, x) - star (uhpCoord (v, u)))).im ≤ 0 ∧
    ‖Complex.exp ((-Real.pi : ℝ) * Complex.I) *
      (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ R_up := by
  have hrot : Complex.exp ((-Real.pi : ℝ) * Complex.I) *
      (uhpCoord (y, x) - star (uhpCoord (v, u))) =
      ((u - x : ℝ) : ℂ) + ((-(y + v) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]; push_cast
    rw [Complex.exp_pi_mul_I, inv_neg, inv_one, uhpCoord_def, uhpCoord_def, star_def]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hrot]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  refine ⟨⟨hux, by
    rw [abs_neg, abs_of_pos hyv0]; exact hyv_le.trans (mul_le_mul_of_nonneg_left hux hδ0)⟩,
    by linarith, ?_⟩
  calc ‖((u - x : ℝ) : ℂ) + ((-(y + v) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((u - x : ℝ) : ℂ)‖ + ‖((-(y + v) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = (u - x) + (y + v) := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one]
        change |u - x| + |-(y + v)| = _
        rw [abs_of_nonneg (hRlo.trans hux), abs_neg, abs_of_pos hyv0]
    _ ≤ R_up := hup

lemma weightOmega_rpow_sq_bound {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (ε : Bool × Bool) (r t : ℝ),
      0 < r → r < 1 → r ^ 2 ≤ t → t ≤ r →
      M⁻¹ * weightOmega Φ ε r ≤ weightOmega Φ ε t ∧ weightOmega Φ ε t ≤ M * weightOmega Φ ε r := by
  obtain ⟨C₀, hC₀, p₀, hp₀, hup⟩ := hΦ.exists_upper_bound
  obtain ⟨c₀, hc₀, a₀, ha₀, hlow⟩ := hΦ.exists_lower_power_bound
  let M : ℝ := 1 + Real.log C₀ + p₀ * a₀⁻¹ * (1 + |Real.log c₀|) + max (Real.log (Φ 1)) 0
  have hlogC₀ : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hM1 : 1 ≤ M := by
    dsimp [M]; have : 0 ≤ p₀ * a₀⁻¹ * (1 + |Real.log c₀|) := by positivity
    linarith [le_max_right (Real.log (Φ 1)) 0]
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨M, hM1, fun ε r t hr hr1 ht_lo ht_hi ↦ ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hr) ht_lo
  have ht1 : t < 1 := lt_of_le_of_lt ht_hi hr1
  have hr_inv1 : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr1
  have hinv_sq : t⁻¹ ≤ r⁻¹ * r⁻¹ :=
    (inv_anti₀ (sq_pos_of_pos hr) ht_lo).trans_eq (by rw [sq, mul_inv])
  have hmono_inv : max (Real.log (Φ r⁻¹)) 0 ≤ max (Real.log (Φ t⁻¹)) 0 :=
    max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr hr))
      (hΦ.isGrowthFunction.monotoneOn (inv_nonneg.mpr hr.le) (inv_nonneg.mpr ht.le)
        (inv_anti₀ ht ht_hi)))
  have hr_le1 : max (Real.log (Φ r)) 0 ≤ max (Real.log (Φ 1)) 0 :=
    max_le_max_right 0 (Real.log_le_log (hΦ.pos hr)
      (hΦ.isGrowthFunction.monotoneOn hr.le zero_le_one hr1.le))
  have ht_le1 : max (Real.log (Φ t)) 0 ≤ max (Real.log (Φ 1)) 0 :=
    max_le_max_right 0 (Real.log_le_log (hΦ.pos ht)
      (hΦ.isGrowthFunction.monotoneOn ht.le zero_le_one ht1.le))
  have hup_t : Real.log (Φ t⁻¹) ≤ Real.log C₀ + p₀ * Real.log r⁻¹ + Real.log (Φ r⁻¹) := by
    have h1 := Real.log_le_log (hΦ.pos (inv_pos.mpr ht))
      ((hΦ.isGrowthFunction.monotoneOn (inv_nonneg.mpr ht.le)
        (mul_nonneg (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hr.le)) hinv_sq).trans
        (hup r⁻¹ (inv_pos.mpr hr) r⁻¹ hr_inv1.le))
    rwa [Real.log_mul (by positivity) (hΦ.pos (inv_pos.mpr hr)).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (inv_pos.mpr hr) p₀] at h1
  have hlow_r :
      Real.log r⁻¹ ≤ a₀⁻¹ * (1 + |Real.log c₀|) * (1 + max (Real.log (Φ r⁻¹)) 0) := by
    have h1 := Real.log_le_log (mul_pos hc₀ (Real.rpow_pos_of_pos (inv_pos.mpr hr) a₀))
      (hlow r⁻¹ hr_inv1.le)
    rw [Real.log_mul hc₀.ne' (by positivity), Real.log_rpow (inv_pos.mpr hr) a₀] at h1
    have h2 : a₀ * Real.log r⁻¹ ≤ (1 + |Real.log c₀|) * (1 + max (Real.log (Φ r⁻¹)) 0) := by
      nlinarith [le_max_left (Real.log (Φ r⁻¹)) 0, le_max_right (Real.log (Φ r⁻¹)) 0,
        neg_abs_le (Real.log c₀),
        mul_nonneg (abs_nonneg (Real.log c₀)) (le_max_right (Real.log (Φ r⁻¹)) 0)]
    calc Real.log r⁻¹ = a₀⁻¹ * (a₀ * Real.log r⁻¹) := by field_simp [ha₀.ne']
      _ ≤ a₀⁻¹ * ((1 + |Real.log c₀|) * (1 + max (Real.log (Φ r⁻¹)) 0)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha₀.le)
      _ = _ := by ring
  have h1M : 1 + max (Real.log (Φ 1)) 0 ≤ M := by
    dsimp [M]; have : 0 ≤ p₀ * a₀⁻¹ * (1 + |Real.log c₀|) := by positivity
    linarith [le_max_right (Real.log (Φ 1)) 0]
  have h0r : 0 ≤ max (Real.log (Φ r)) 0 := le_max_right _ _
  have h0t : 0 ≤ max (Real.log (Φ t)) 0 := le_max_right _ _
  have h0ri : 0 ≤ max (Real.log (Φ r⁻¹)) 0 := le_max_right _ _
  have h0ti : 0 ≤ max (Real.log (Φ t⁻¹)) 0 := le_max_right _ _
  have hmax_up : 1 + max (Real.log (Φ t⁻¹)) 0 + max (Real.log (Φ 1)) 0 ≤
      M * (1 + max (Real.log (Φ r⁻¹)) 0) := by
    have h3 : 1 + Real.log (Φ t⁻¹) + max (Real.log (Φ 1)) 0 ≤
        M * (1 + max (Real.log (Φ r⁻¹)) 0) := by
      dsimp [M]; nlinarith [le_max_left (Real.log (Φ r⁻¹)) 0, le_max_right (Real.log (Φ r⁻¹)) 0,
        le_max_right (Real.log (Φ 1)) 0, mul_le_mul_of_nonneg_left hlow_r (zero_le_one.trans hp₀)]
    rcases le_total (Real.log (Φ t⁻¹)) 0 with ht_neg | ht_pos
    · rw [max_eq_right ht_neg, add_zero]
      nlinarith [h1M, h0ri]
    · rw [max_eq_left ht_pos]
      exact h3
  have hmax_dn : 1 + max (Real.log (Φ r⁻¹)) 0 + max (Real.log (Φ 1)) 0 ≤
      M * (1 + max (Real.log (Φ t⁻¹)) 0) := by
    nlinarith [hM1, h1M, hmono_inv, h0ti]
  rcases ε with ⟨_ | _, _ | _⟩ <;>
    simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero]
  · exact ⟨(inv_mul_le_iff₀ hM0).mpr (by linarith), by linarith⟩
  · exact ⟨(inv_mul_le_iff₀ hM0).mpr (by nlinarith), by nlinarith⟩
  · exact ⟨(inv_mul_le_iff₀ hM0).mpr (by linarith), by linarith [le_max_right (Real.log (Φ 1)) 0]⟩
  · exact ⟨(inv_mul_le_iff₀ hM0).mpr (by nlinarith), by nlinarith⟩

lemma lintegral_inv_Ioo_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ u in Set.Ioo a b, ENNReal.ofReal u⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  rcases le_or_gt b a with hba | hab
  · rw [Set.Ioo_eq_empty_of_le hba, Measure.restrict_empty,
      MeasureTheory.lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one ha).mpr hba))]
  · have hint : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo a b) :=
      (continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc a b) ↦
        (ha.trans_le hu.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u (hu : u ∈ Set.Ioo a b) ↦
        inv_nonneg.mpr (ha.trans hu.1).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      integral_inv_of_pos ha hb]

lemma exists_nat_rpow_gt_div {A B s : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) :
    ∃ N : ℕ, 1 ≤ N ∧ A < (N : ℝ) ^ s * B := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((A / B) ^ s⁻¹ + 2)
  have hN1 : 1 ≤ N := by
    by_contra h0; push Not at h0; interval_cases N
    have : 0 < (A / B) ^ s⁻¹ + 2 := by positivity
    linarith
  have hN' : (A / B) ^ s⁻¹ < (N : ℝ) := by linarith
  refine ⟨N, hN1, (div_lt_iff₀ hB).mp (lt_of_eq_of_lt ?_
    (Real.rpow_lt_rpow (by positivity) hN' hs))⟩
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne', Real.rpow_one]

lemma lintegral_weightOmega_Ioo_ge {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α a b w_min : ℝ}
    (ha : 0 < a) (hab : a < b) (hα : -1 < α) (hw : 0 ≤ w_min)
    (hbound : ∀ y ∈ Set.Ioo a b, w_min ≤ (weightOmega Φ ε y) ^ k) :
    ENNReal.ofReal (w_min * ((b ^ (α + 1) - a ^ (α + 1)) / (α + 1))) ≤
      ∫⁻ y in Set.Ioo a b, ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) := by
  refine le_trans (le_of_eq ?_) (setLIntegral_mono_ae' measurableSet_Ioo
    (Eventually.of_forall fun y (hy : y ∈ Set.Ioo a b) ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hbound y hy) (Real.rpow_nonneg (ha.trans hy.1).le α))))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((intervalIntegral.intervalIntegrable_rpow' hα).1.mono_set
      Set.Ioo_subset_Ioc_self).const_mul w_min)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y (hy : y ∈ Set.Ioo a b) ↦
      mul_nonneg hw (Real.rpow_nonneg (ha.trans hy.1).le α))),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le, integral_rpow (Or.inl hα)]

lemma weightOmega_le_of_Ioo_one_two {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (ε : Bool × Bool) {y : ℝ} (hy1 : 1 < y) (hy2 : y < 2) :
    weightOmega Φ ε y ≤ 1 + max (Real.log (Φ 1)) 0 + max (Real.log (Φ 2)) 0 := by
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have h1 : max (Real.log (Φ y⁻¹)) 0 ≤ max (Real.log (Φ 1)) 0 :=
    max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr hy0))
      (hΦ.isGrowthFunction.monotoneOn (inv_nonneg.mpr hy0.le) zero_le_one
        (inv_le_one_of_one_le₀ hy1.le)))
  have h2 : max (Real.log (Φ y)) 0 ≤ max (Real.log (Φ 2)) 0 :=
    max_le_max_right 0 (Real.log_le_log (hΦ.pos hy0)
      (hΦ.isGrowthFunction.monotoneOn hy0.le zero_le_two hy2.le))
  rw [weightOmega_apply]; split_ifs <;>
    linarith [le_max_right (Real.log (Φ 1)) 0, le_max_right (Real.log (Φ 2)) 0]

lemma weightOmega_le_of_Ioo_zero_one_false {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} (hε : ε.1 = false) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    weightOmega Φ ε y ≤ 1 + max (Real.log (Φ 1)) 0 := by
  rw [weightOmega_apply, hε]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  split_ifs
  · linarith [max_le_max_right 0 (Real.log_le_log (hΦ.pos hy0)
      (hΦ.isGrowthFunction.monotoneOn hy0.le zero_le_one hy1.le))]
  · linarith [le_max_right (Real.log (Φ 1)) 0]

theorem param_lt_of_isBergmanProjBounded_case1 {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {β : ℝ} (hβ : -1 < β) {ε : Bool × Bool} {k α p q C : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hα : -1 < α) (hC0 : 0 < C)
    (hC : ∀ f : ℂ → ℂ,
      MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p)
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
      eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) ≤
        ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f)
    (hcase1 : q * (β + 1) < α + 1 ∨ (q = 1 ∧ β = α ∧ k < 0 ∧ ε.1 = true)) : False := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hβ1 : 0 < β + 1 := by linarith
  let δ : ℝ := min (1 / 2) (1 / (5 * (2 + β)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr (by linarith))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨_, c₂, hc₁, hc₁₂, hIoo_eq⟩ := integral_weightOmega_rpow_mul_rpow_Ioo_equiv hΦ hα ε k
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hint12 : IntegrableOn (fun y : ℝ ↦ (weightOmega Φ ε y) ^ k * y ^ α) (Set.Ioo 1 2) :=
    (integrableOn_weightOmega_rpow_mul_rpow_Ioo hΦ hα ε k (by norm_num)).mono_set
      (Set.Ioo_subset_Ioo_left zero_le_one)
  have hnn12 : ∀ y ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ (weightOmega Φ ε y) ^ k * y ^ α := fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le k)
      (Real.rpow_nonneg (zero_lt_one.trans hy.1).le α)
  have hIv'_pos : 0 < ∫ y in Set.Ioo (1 : ℝ) 2, (weightOmega Φ ε y) ^ k * y ^ α := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn12)) hint12]
    refine lt_of_lt_of_le
      (by rw [Real.volume_Ioo]; norm_num : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2))
      (measure_mono fun y hy ↦ ?_)
    exact ⟨ne_of_gt (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) k)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hy.1) α)), hy⟩
  let I'_v : ℝ := ∫ y in Set.Ioo (1 : ℝ) 2, (weightOmega Φ ε y) ^ k * y ^ α
  let c_L : ℝ := ‖bergmanConst β‖ * ((1 / 2) * (4 : ℝ) ^ (-(2 + β))) *
    (1 / (β + 1)) * δ * I'_v ^ (1 / q)
  let C_R : ℝ := C * c₂ ^ (1 / q)
  have hcL_pos : 0 < c_L := by dsimp [c_L]; have := bergmanConst_ne_zero hβ; positivity
  have hCR_pos : 0 < C_R := mul_pos hC0 (Real.rpow_pos_of_pos hc₂ _)
  have hbox_r : ∀ r : ℝ, 0 < r → r < 1 →
      c_L * r ^ (β + 1) ≤ C_R * ((weightOmega Φ ε r) ^ k * r ^ (1 + α)) ^ (1 / q) := by
    intro r hr hr1
    let S_u := Set.Ioo (-(δ / 2)) (δ / 2)
    have hSu_vol : volume S_u = ENNReal.ofReal δ := by
      dsimp [S_u]; rw [Real.volume_Ioo]; congr 1; ring
    have hIv_le : (∫⁻ v in Set.Ioo 0 r,
        ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) * ENNReal.ofReal (1 : ℝ) ^ q) ≤
        ENNReal.ofReal (c₂ * ((weightOmega Φ ε r) ^ k * r ^ (1 + α))) := by
      simp only [ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_weightOmega_rpow_mul_rpow_Ioo hΦ hα ε k hr)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv ↦
          mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε v).le k)
            (Real.rpow_nonneg hv.1.le α)))]
      exact ENNReal.ofReal_le_ofReal ((hIoo_eq r hr).2)
    have hcg : ∀ y ∈ Set.Ioo (1 : ℝ) 2, ∀ x ∈ S_u, ∀ v ∈ Set.Ioo 0 r, ∀ u ∈ S_u,
        (1 ≤ (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
            (uhpCoord (y, x) - star (uhpCoord (v, u)))).re ∧
          |(Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
            (uhpCoord (y, x) - star (uhpCoord (v, u)))).im| ≤
            δ * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
              (uhpCoord (y, x) - star (uhpCoord (v, u)))).re) ∧
        ‖Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
          (uhpCoord (y, x) - star (uhpCoord (v, u)))‖ ≤ 4 :=
      fun y hy x hx v hv u hu ↦ cone_geom_pi2 hδ0.le zero_le_one (by linarith [hy.1, hv.1])
        (by rw [abs_le, mul_one]; constructor <;> linarith [hx.1, hx.2, hu.1, hu.2])
        (by have : |u - x| ≤ δ := abs_le.mpr ⟨by linarith [hx.2, hu.1], by linarith [hx.1, hu.2]⟩
            linarith [hy.2, hv.2])
    have hb := bergmanProj_box_bound hβ hΦ.isGrowthFunction (ε := ε) (k := k) (α := α)
      hp hq hC (S_v := Set.Ioo 0 r) (S_u := S_u) (T_u := S_u)
      (S'_v := Set.Ioo 1 2) (S'_u := S_u) (R_up := 4)
      measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo Subset.rfl
      measurableSet_Ioo measurableSet_Ioo Set.Ioo_subset_Ioi_self
      (fun _ hy ↦ zero_lt_one.trans hy.1) (hSu_vol ▸ ENNReal.ofReal_ne_top)
      measurable_const measurable_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (by simpa using integrableOn_rpow_Ioo hβ hr)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (by simp [hSu_vol])
      (lt_of_le_of_lt hIv_le ENNReal.ofReal_lt_top).ne (Or.inl rfl) zero_lt_one
      (fun y hy x hx v hv u hu ↦ (hcg y hy x hx v hv u hu).1)
      (fun hπ ↦ absurd hπ (by linarith [Real.pi_pos]))
      (fun y hy x hx v hv u hu ↦ (hcg y hy x hx v hv u hu).2)
    simp only [one_mul] at hb
    rw [integral_rpow_Ioo hβ hr, setIntegral_const, Measure.real, hSu_vol,
      ENNReal.toReal_ofReal hδ0.le, smul_eq_mul, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal hint12
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn12))] at hb
    have hIv_nn : 0 ≤ c₂ * ((weightOmega Φ ε r) ^ k * r ^ (1 + α)) :=
      mul_nonneg hc₂.le (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k)
        (Real.rpow_nonneg hr.le _))
    have hrhs_le := hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((ENNReal.rpow_le_rpow hIv_le (one_div_nonneg.mpr hq0.le)).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg hIv_nn (one_div_nonneg.mpr hq0.le))) bot_le) bot_le)
    simp only [ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, Set.univ_inter, one_mul, hSu_vol] at hrhs_le
    have h1β : 0 < 1 + β := by linarith
    have hL_nn : 0 ≤ ‖bergmanConst β‖ * ((1 / 2) * (4 : ℝ) ^ (-(2 + β))) *
        (r ^ (1 + β) / (1 + β)) * δ := by have := bergmanConst_ne_zero hβ; positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hIv'_pos.le (one_div_nonneg.mpr hq0.le),
      mul_left_comm _ (ENNReal.ofReal δ ^ (1 / p)), ← ENNReal.ofReal_mul hL_nn,
      mul_left_comm _ (ENNReal.ofReal δ ^ (1 / p)), ← ENNReal.ofReal_mul hC0.le]
      at hrhs_le
    have hrhs_le' := (ENNReal.mul_le_mul_iff_right
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ0) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp0.le) ENNReal.ofReal_ne_top)).mp
      hrhs_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrhs_le'
    rw [Real.mul_rpow hc₂.le (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k)
      (Real.rpow_nonneg hr.le _))] at hreal
    calc c_L * r ^ (β + 1)
        ≤ ‖bergmanConst β‖ * ((1 / 2) * (4 : ℝ) ^ (-(2 + β))) *
            (r ^ (1 + β) / (1 + β)) * δ * I'_v ^ (1 / q) := by
          dsimp [c_L]; ring_nf; exact le_rfl
      _ ≤ C_R * ((weightOmega Φ ε r) ^ k * r ^ (1 + α)) ^ (1 / q) :=
          hreal.trans_eq (by dsimp [C_R]; ring)
  rcases hcase1 with hstrict | ⟨rfl, rfl, hk, hε1⟩
  · let Δ : ℝ := ((α + 1) - q * (β + 1)) / 2
    have hΔ : 0 < Δ := by dsimp [Δ]; linarith
    obtain ⟨C₀, hC₀, p₀, hp₀, hup⟩ := hΦ.exists_upper_bound
    have hwk_bound : ∃ M_k : ℝ, 0 < M_k ∧ ∀ r : ℝ, 0 < r → r < 1 →
        (weightOmega Φ ε r) ^ k * r ^ (1 + α) ≤ M_k * r ^ (1 + α - Δ) := by
      rcases le_or_gt k 0 with hk0 | hk0
      · refine ⟨1, zero_lt_one, fun r hr hr1 ↦ ?_⟩
        calc (weightOmega Φ ε r) ^ k * r ^ (1 + α)
            ≤ 1 * r ^ (1 + α) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_one_of_one_le_of_nonpos (one_le_weightOmega Φ ε r) hk0)
              (Real.rpow_nonneg hr.le _)
          _ ≤ 1 * r ^ (1 + α - Δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)) zero_le_one
      · let σ : ℝ := Δ / k
        have hσ : 0 < σ := div_pos hΔ hk0
        let M_log : ℝ :=
          1 + max (Real.log C₀ + Real.log (Φ 1)) 0 + max (Real.log (Φ 1)) 0 + p₀ / σ
        have hMlog : 0 < M_log := by
          dsimp [M_log]
          have := le_max_right (Real.log C₀ + Real.log (Φ 1)) 0
          have := le_max_right (Real.log (Φ 1)) 0
          positivity
        refine ⟨M_log ^ k, Real.rpow_pos_of_pos hMlog k, fun r hr hr1 ↦ ?_⟩
        have hrinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1.le
        have hlogΦ : Real.log (Φ r⁻¹) ≤ Real.log C₀ + p₀ * Real.log r⁻¹ + Real.log (Φ 1) := by
          have h1 := Real.log_le_log (hΦ.pos (inv_pos.mpr hr))
            (by simpa using hup 1 zero_lt_one r⁻¹ hrinv)
          rwa [Real.log_mul (by positivity) (hΦ.pos zero_lt_one).ne',
            Real.log_mul (by positivity) (by positivity), Real.log_rpow (inv_pos.mpr hr) p₀] at h1
        have hw_le : weightOmega Φ ε r ≤ M_log * (r⁻¹) ^ σ := by
          have hΦr : max (Real.log (Φ r)) 0 ≤ max (Real.log (Φ 1)) 0 :=
            max_le_max_right 0 (Real.log_le_log (hΦ.pos hr)
              (hΦ.isGrowthFunction.monotoneOn hr.le zero_le_one hr1.le))
          have h1 : weightOmega Φ ε r ≤ 1 + max (Real.log (Φ r⁻¹)) 0 + max (Real.log (Φ 1)) 0 := by
            rcases ε with ⟨_ | _, _ | _⟩ <;>
              simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
              linarith [le_max_right (Real.log (Φ r⁻¹)) 0, le_max_right (Real.log (Φ 1)) 0]
          have hmax : max (Real.log (Φ r⁻¹)) 0 ≤
              max (Real.log C₀ + Real.log (Φ 1)) 0 + (p₀ / σ) * (r⁻¹) ^ σ := by
            refine max_le ?_ (by positivity)
            have hlp := Real.log_le_rpow_div (inv_nonneg.mpr hr.le) hσ
            have : p₀ * ((r⁻¹) ^ σ / σ) = (p₀ / σ) * (r⁻¹) ^ σ := by ring
            nlinarith [le_max_left (Real.log C₀ + Real.log (Φ 1)) 0,
              le_max_right (Real.log C₀ + Real.log (Φ 1)) 0,
              mul_le_mul_of_nonneg_left hlp (zero_le_one.trans hp₀)]
          have hrinv_ge1 : 1 ≤ (r⁻¹) ^ σ := Real.one_le_rpow hrinv hσ.le
          have hbase_nn : 0 ≤
              1 + max (Real.log C₀ + Real.log (Φ 1)) 0 + max (Real.log (Φ 1)) 0 := by
            have := le_max_right (Real.log C₀ + Real.log (Φ 1)) 0
            have := le_max_right (Real.log (Φ 1)) 0
            linarith
          calc weightOmega Φ ε r
              ≤ (1 + max (Real.log C₀ + Real.log (Φ 1)) 0 + max (Real.log (Φ 1)) 0) +
                  (p₀ / σ) * (r⁻¹) ^ σ := by linarith
            _ ≤ (1 + max (Real.log C₀ + Real.log (Φ 1)) 0 + max (Real.log (Φ 1)) 0) *
                  (r⁻¹) ^ σ + (p₀ / σ) * (r⁻¹) ^ σ :=
                add_le_add_left (le_mul_of_one_le_right hbase_nn hrinv_ge1) _
            _ = M_log * (r⁻¹) ^ σ := by dsimp [M_log]; ring
        have hwk : (weightOmega Φ ε r) ^ k ≤ M_log ^ k * r ^ (-Δ) := by
          refine (Real.rpow_le_rpow (weightOmega_pos Φ ε r).le hw_le hk0.le).trans_eq ?_
          rw [Real.mul_rpow hMlog.le (Real.rpow_nonneg (inv_nonneg.mpr hr.le) σ),
            Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
          congr 2; dsimp [σ]; field_simp [hk0.ne']
        exact (mul_le_mul_of_nonneg_right hwk (Real.rpow_nonneg hr.le _)).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add hr]; congr 2; ring)
    obtain ⟨M_k, hMk, hwk_le⟩ := hwk_bound
    let C_R' : ℝ := C_R * M_k ^ (1 / q)
    have hCR' : 0 < C_R' := mul_pos hCR_pos (Real.rpow_pos_of_pos hMk _)
    let γ : ℝ := (1 + α - Δ) / q - (β + 1)
    have hγ : 0 < γ := by dsimp [γ, Δ]; rw [sub_pos, lt_div_iff₀ hq0]; linarith
    let r : ℝ := min (1 / 2) ((c_L / (2 * C_R')) ^ γ⁻¹)
    have hr : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hwk_nn : 0 ≤ (weightOmega Φ ε r) ^ k * r ^ (1 + α) :=
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε r).le k) (Real.rpow_nonneg hr.le _)
    have hb2 := Real.rpow_le_rpow hwk_nn (hwk_le r hr hr1) (one_div_nonneg.mpr hq0.le)
    rw [Real.mul_rpow hMk.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le] at hb2
    have hb3 : c_L * r ^ (β + 1) ≤ C_R' * r ^ ((1 + α - Δ) / q) :=
      (hbox_r r hr hr1).trans ((mul_le_mul_of_nonneg_left hb2 hCR_pos.le).trans_eq
        (by dsimp [C_R', div_eq_mul_inv]; ring))
    rw [show r ^ ((1 + α - Δ) / q) = r ^ (β + 1) * r ^ γ by
      rw [← Real.rpow_add hr]; congr 1; dsimp [γ]; ring] at hb3
    have hr_pow : r ^ γ ≤ c_L / (2 * C_R') :=
      (Real.rpow_le_rpow hr.le (min_le_right _ _) hγ.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one])
    have hcontra : c_L ≤ c_L / 2 :=
      (le_of_mul_le_mul_right (hb3.trans_eq (by ring)) (Real.rpow_pos_of_pos hr _)).trans
        ((mul_le_mul_of_nonneg_left hr_pow hCR'.le).trans_eq (by field_simp [hCR'.ne']))
    linarith
  · obtain ⟨c₀, hc₀, a₀, ha₀, hlow⟩ := hΦ.exists_lower_power_bound
    let C_R' : ℝ := C_R * (a₀ / 2) ^ k
    have hCR' : 0 < C_R' := mul_pos hCR_pos (Real.rpow_pos_of_pos (by positivity) k)
    let L : ℝ := max (max 1 (2 * |Real.log c₀| / a₀ + 1)) ((c_L / (2 * C_R')) ^ k⁻¹ + 1)
    have hL0 : 0 < L := zero_lt_one.trans_le ((le_max_left 1 _).trans (le_max_left _ _))
    let r : ℝ := Real.exp (-L)
    have hr : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrinv_eq : r⁻¹ = Real.exp L := by dsimp [r]; rw [← Real.exp_neg, neg_neg]
    have hlogΦ_ge : (a₀ / 2) * L ≤ Real.log (Φ r⁻¹) := by
      have h1 := Real.log_le_log (mul_pos hc₀ (Real.rpow_pos_of_pos (inv_pos.mpr hr) a₀))
        (hlow r⁻¹ (by rw [hrinv_eq]; exact Real.one_le_exp hL0.le))
      rw [Real.log_mul hc₀.ne' (by positivity), Real.log_rpow (inv_pos.mpr hr) a₀,
        hrinv_eq, Real.log_exp] at h1
      have h2 : 2 * |Real.log c₀| / a₀ ≤ L := by
        linarith [le_max_right (1 : ℝ) (2 * |Real.log c₀| / a₀ + 1),
          le_max_left (max 1 (2 * |Real.log c₀| / a₀ + 1)) ((c_L / (2 * C_R')) ^ k⁻¹ + 1)]
      have h3 : 2 * |Real.log c₀| ≤ L * a₀ := (div_le_iff₀ ha₀).mp h2
      have h4 : a₀ * L = 2 * ((a₀ / 2) * L) := by ring
      rw [hrinv_eq]; linarith [neg_abs_le (Real.log c₀)]
    have hw_ge : (a₀ / 2) * L ≤ weightOmega Φ ε r := by
      rw [weightOmega_apply, hε1]; simp only [↓reduceIte]
      have h0_if : (0 : ℝ) ≤ if ε.2 = true then max (Real.log (Φ r)) 0 else 0 := by
        split_ifs <;> positivity
      linarith [le_max_left (Real.log (Φ r⁻¹)) 0, h0_if]
    have hb := hbox_r r hr hr1
    simp only [div_one, Real.rpow_one] at hb
    have hb1 : c_L ≤ C_R * (weightOmega Φ ε r) ^ k :=
      le_of_mul_le_mul_right (hb.trans_eq (by ring)) (Real.rpow_pos_of_pos hr (β + 1))
    have hratio_pos : 0 < c_L / (2 * C_R') := div_pos hcL_pos (mul_pos zero_lt_two hCR')
    have hL_gt : (c_L / (2 * C_R')) ^ k⁻¹ < L := by
      linarith [le_max_right (max 1 (2 * |Real.log c₀| / a₀ + 1))
        ((c_L / (2 * C_R')) ^ k⁻¹ + 1)]
    have hLk_lt : L ^ k < c_L / (2 * C_R') :=
      (Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hratio_pos k⁻¹) hL_gt hk).trans_eq
        (by rw [← Real.rpow_mul hratio_pos.le, inv_mul_cancel₀ hk.ne, Real.rpow_one])
    have hcontra : c_L < c_L / 2 :=
      hb1.trans_lt ((mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge hk.le).trans_eq
          (Real.mul_rpow (by positivity) hL0.le)) hCR_pos.le).trans_lt
        ((mul_lt_mul_of_pos_left hLk_lt hCR').trans_eq' (by dsimp [C_R']; ring)
          |>.trans_eq (by field_simp [hCR'.ne'])))
    linarith

end NecessityEstimates

end
end Papers.arxiv_2401_02507
