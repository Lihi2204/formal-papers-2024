module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Hussein Aluie, "Calculating
   Spectra by Sequential High-Pass Filtering", arXiv:2412.11891 (v1),
   https://arxiv.org/abs/2412.11891v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_11891.Asymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Energy Conservation of the High-Pass Filtering Spectrum

Formalizes Section 3.3 equations (21)–(22) of Zhao and Aluie (arXiv:2412.11891v1): finite-band
and improper-integral Fundamental Theorem of Calculus identities for
$\overline{E}'(k_\ell) = -\frac{\mathrm{d}}{\mathrm{d}k_\ell}\mathcal{E}'(k_\ell)$, orthogonal
mean/fluctuation energy decomposition on `UnitAddTorus (Fin n)`, and unconditional proofs of
large-scale and small-scale limits, differentiability, global Bochner integrability, and exact
total energy conservation for both physical-space periodic high-pass filtered fields
(`torusCumHighPassEnergy1D`) and the continuous spectral representation
(`spectralCumHighPassEnergy`).

## Main declarations

- `Papers.arxiv_2412_11891.integral_highPassSpectrum_Icc`,
  `Papers.arxiv_2412_11891.tendsto_integral_highPassSpectrum`, and
  `Papers.arxiv_2412_11891.integral_Ioi_highPassSpectrum_eq`: finite-band and improper-integral
  energy conservation for $\overline{E}'(k_\ell) = -\frac{d}{dk_\ell}\mathcal{E}'(k_\ell)$.
- `Papers.arxiv_2412_11891.half_periodicMean_normSq_decomp`: orthogonal mean/fluctuation
  decomposition $\frac{1}{2}\langle |u|^2\rangle = \frac{1}{2}|\langle u\rangle|^2 +
  \frac{1}{2}\langle |u - \langle u\rangle|^2\rangle$.
- `Papers.arxiv_2412_11891.torusCumHighPassEnergy1D`,
  `Papers.arxiv_2412_11891.tendsto_torusCumHighPassEnergy1D_zero`, and
  `Papers.arxiv_2412_11891.periodic_highPass_energy_conservation`: periodic cumulative high-pass
  energy, large-scale limit, and proved energy conservation
  $\frac{1}{2}\langle |u|^2 \rangle = \frac{1}{2}|\langle u \rangle|^2 +
  \int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell$.
- `Papers.arxiv_2412_11891.spectral_highPass_energy_conservation` and
  `Papers.arxiv_2412_11891.multiGaussianP3Kernel_cumEnergy_kolmogorov_inhabited`: continuous
  spectral energy conservation $\int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell =
  \int_0^\infty E(k)\,\mathrm{d}k$ and joint Kolmogorov $\alpha = 5/3$ non-vacuity witness.

## Source correspondence

- `ex_article.tex`, Section 3.3 equations (18)–(19) and equations (21)–(22).

## Formalization Notes

- Section 3.3 eq. (22) writes $\lim_{k_\ell \to 0}\mathcal{E}'(k_\ell) =
  \frac{1}{2}\langle |u|^2 \rangle$ (implicitly assuming zero spatial mean $\langle u \rangle = 0$);
  `tendsto_torusCumHighPassEnergy1D_zero` proves the exact general limit
  $\frac{1}{2}\langle |u - \langle u \rangle|^2 \rangle$, and
  `tendsto_torusCumHighPassEnergy1D_zero_meanZero` specializes to $\langle u \rangle = 0$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate ENNReal

namespace Papers.arxiv_2412_11891

/-- Normalized Haar probability measure on the unit circle `ℝ / ℤ`, matching
`Defs.lean` and `UnitAddTorus.hasSum_sq_mFourierCoeff`. -/
@[nolint defsWithUnderscore]
noncomputable local instance instUnitAddCircleMeasureSpace2 : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private instance instUnitAddCircleIsAddHaarMeasure2 :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private instance instUnitAddCircleIsProbabilityMeasure2 :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma periodicMean_eq_integral {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin n) → E) :
    periodicMean f = ∫ x : UnitAddTorus (Fin n), f x := by
  rw [periodicMean_def]

/-! ### Abstract FTC Identities & Orthogonal Mean-Fluctuation Decomposition -/

section EnergyConservation

/-- Finite-band Fundamental Theorem of Calculus identity for the high-pass filtering spectrum
$\overline{E}'(k_\ell) = -\frac{d}{dk_\ell}\mathcal{E}'(k_\ell)$: for $0 < a \le b$,
$$\int_a^b \overline{E}'(k)\,\mathrm{d}k = \mathcal{E}'(a) - \mathcal{E}'(b).$$ -/
theorem integral_highPassSpectrum_Icc {E_cum' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hdiff : DifferentiableOn ℝ E_cum' (Set.Ioi 0))
    (hcont : ContinuousOn (highPassSpectrum E_cum') (Set.Icc a b)) :
    ∫ k in a..b, highPassSpectrum E_cum' k = E_cum' a - E_cum' b := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun k => -E_cum' k) (highPassSpectrum E_cum' x) x := by
    intro x hx
    rw [huIcc] at hx
    have hx_pos : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le ha hx.1
    have hdx : DifferentiableAt ℝ E_cum' x :=
      (hdiff x hx_pos).differentiableAt (Ioi_mem_nhds hx_pos)
    have hneg : HasDerivAt (fun k => -E_cum' k) (-deriv E_cum' x) x :=
      hdx.hasDerivAt.neg
    simpa [highPassSpectrum_def] using hneg
  have hint : IntervalIntegrable (highPassSpectrum E_cum') volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hcont.integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Improper-integral energy conservation limit for the high-pass filtering spectrum
(Section 3.3, eqs. (21)–(22)): as $(k_{\min}, k_{\max}) \to (0^+, +\infty)$,
$$\int_{k_{\min}}^{k_{\max}} \overline{E}'(k)\,\mathrm{d}k \longrightarrow \mathcal{E}'(0^+).$$ -/
theorem tendsto_integral_highPassSpectrum {E_cum' : ℝ → ℝ} {E_zero : ℝ}
    (hdiff : DifferentiableOn ℝ E_cum' (Set.Ioi 0))
    (hcont : ContinuousOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (h0 : Tendsto E_cum' (nhdsWithin 0 (Set.Ioi 0)) (nhds E_zero))
    (hinf : Tendsto E_cum' atTop (nhds 0)) :
    Tendsto (fun p : ℝ × ℝ => ∫ k in p.1..p.2, highPassSpectrum E_cum' k)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds E_zero) := by
  have hlim : Tendsto (fun p : ℝ × ℝ => E_cum' p.1 - E_cum' p.2)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop) (nhds E_zero) := by
    simpa using (h0.comp tendsto_fst).sub (hinf.comp tendsto_snd)
  refine hlim.congr' ?_
  have ha1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hb1 : ∀ᶠ b : ℝ in atTop, (1 : ℝ) ≤ b := eventually_ge_atTop 1
  filter_upwards [ha1.prod_mk hb1] with p ⟨⟨ha0, ha1'⟩, hb1'⟩
  have hab : p.1 ≤ p.2 := le_trans ha1'.le hb1'
  have hsub : Set.Icc p.1 p.2 ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ha0 hx.1
  exact (integral_highPassSpectrum_Icc ha0 hab hdiff (hcont.mono hsub)).symm

/-- Global improper integral of the high-pass filtering spectrum over $(0, \infty)$: when
$\overline{E}' \in L^1(0, \infty)$,
$$\int_0^\infty \overline{E}'(k)\,\mathrm{d}k = \mathcal{E}'(0^+).$$ -/
theorem integral_Ioi_highPassSpectrum_eq {E_cum' : ℝ → ℝ} {E_zero : ℝ}
    (hdiff : DifferentiableOn ℝ E_cum' (Set.Ioi 0))
    (hcont : ContinuousOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (hint : IntegrableOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (h0 : Tendsto E_cum' (nhdsWithin 0 (Set.Ioi 0)) (nhds E_zero))
    (hinf : Tendsto E_cum' atTop (nhds 0)) :
    ∫ k in Set.Ioi 0, highPassSpectrum E_cum' k = E_zero := by
  let F := nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ (atTop : Filter ℝ)
  have hF_neBot : F.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have h1 := tendsto_integral_highPassSpectrum hdiff hcont h0 hinf
  have ha_pos : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a := self_mem_nhdsWithin
  have ha_lt1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hb_ge1 : ∀ᶠ b : ℝ in atTop, (1 : ℝ) ≤ b := eventually_ge_atTop 1
  have h2 : Tendsto (fun p : ℝ × ℝ => ∫ k in p.1..p.2, highPassSpectrum E_cum' k)
      F (nhds (∫ k in Set.Ioi 0, highPassSpectrum E_cum' k)) := by
    have h_eq : (fun p : ℝ × ℝ => ∫ k in p.1..p.2, highPassSpectrum E_cum' k) =ᶠ[F]
        (fun p : ℝ × ℝ => ∫ k in Set.Ioi (0 : ℝ),
          (Set.Ioc p.1 p.2).indicator (highPassSpectrum E_cum') k) := by
      filter_upwards [(ha_pos.and ha_lt1).prod_mk hb_ge1] with p ⟨⟨ha0, ha1⟩, hb1⟩
      have hab : p.1 ≤ p.2 := le_trans ha1.2.le hb1
      have hsub : Set.Ioc p.1 p.2 ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_trans ha0 hx.1
      rw [intervalIntegral.integral_of_le hab,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
    refine Tendsto.congr' h_eq.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => ‖highPassSpectrum E_cum' k‖) ?_ ?_ hint.norm ?_
    · filter_upwards with p
      exact (hint.aestronglyMeasurable.indicator measurableSet_Ioc)
    · filter_upwards with p
      refine ae_of_all _ fun k => ?_
      by_cases hk : k ∈ Set.Ioc p.1 p.2 <;> simp [hk]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
      have hlt : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ∈ Set.Ioo (0 : ℝ) k :=
        Ioo_mem_nhdsGT hk
      have hge : ∀ᶠ b : ℝ in atTop, k ≤ b := eventually_ge_atTop k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlt.prod_mk hge] with p ⟨hp1, hp2⟩
      simp [Set.mem_Ioc, hp1.2, hp2]
  exact tendsto_nhds_unique h2 h1

/-- Orthogonal mean--fluctuation energy decomposition on `UnitAddTorus (Fin n)`:
$$\frac{1}{2}\langle |u|^2 \rangle = \frac{1}{2}|\langle u \rangle|^2 +
\frac{1}{2}\langle |u - \langle u \rangle|^2 \rangle.$$ -/
theorem half_periodicMean_normSq_decomp {n : ℕ} {u : UnitAddTorus (Fin n) → ℂ}
    (hu : MemLp u 2 volume) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 +
        (1 / 2 : ℝ) * periodicMean (fun x => ‖u x - periodicMean u‖ ^ 2) := by
  set μ : ℂ := periodicMean u
  have hμ_eq : ∫ x : UnitAddTorus (Fin n), u x = μ := (periodicMean_eq_integral u).symm
  have hu_int : Integrable u volume := hu.integrable one_le_two
  have hu_sq : Integrable (fun x => ‖u x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hu.integrable_norm_rpow (by norm_num) (by norm_num)
  have hcross_int : Integrable (fun x => (u x * starRingEnd ℂ μ).re) volume :=
    (hu_int.mul_const (starRingEnd ℂ μ)).re
  have hcross_val : ∫ x : UnitAddTorus (Fin n), (u x * starRingEnd ℂ μ).re = ‖μ‖ ^ 2 := by
    have hre := Complex.reCLM.integral_comp_comm (hu_int.mul_const (starRingEnd ℂ μ))
    simp only [Complex.reCLM_apply] at hre
    rw [hre, integral_mul_const, hμ_eq]
    change (μ * starRingEnd ℂ μ).re = ‖μ‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpt : ∀ x : UnitAddTorus (Fin n),
      ‖u x - μ‖ ^ 2 = ‖u x‖ ^ 2 - 2 * (u x * starRingEnd ℂ μ).re + ‖μ‖ ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    ring
  have hmean_fluct : periodicMean (fun x => ‖u x - μ‖ ^ 2) =
      periodicMean (fun x => ‖u x‖ ^ 2) - ‖μ‖ ^ 2 := by
    rw [periodicMean_eq_integral]
    simp_rw [hpt]
    rw [integral_add (f := fun x => ‖u x‖ ^ 2 - 2 * (u x * starRingEnd ℂ μ).re)
        (g := fun _ => ‖μ‖ ^ 2) (hu_sq.sub (hcross_int.const_mul 2)) (integrable_const _),
      integral_sub hu_sq (hcross_int.const_mul 2), integral_const_mul,
      integral_const, probReal_univ, one_smul, hcross_val,
      periodicMean_eq_integral]
    ring
  rw [hmean_fluct]
  ring

/-! ### Analytic Helpers for Transfer Functions and Improper Lebesgue Integrability -/

private lemma highPassTransferFn_le_sq' (G : ℝ → ℝ) (s : ℝ) :
    highPassTransferFn G s ≤ (1 + ∫ x : ℝ, |G x|) ^ 2 := by
  rw [highPassTransferFn_def]
  have h1 : ‖(1 : ℂ) - kernelFourier1D G s‖ ≤ 1 + ∫ x : ℝ, |G x| := by
    calc ‖(1 : ℂ) - kernelFourier1D G s‖
        ≤ ‖(1 : ℂ)‖ + ‖kernelFourier1D G s‖ := norm_sub_le _ _
      _ ≤ 1 + ∫ x : ℝ, |G x| := by
          rw [norm_one]
          exact add_le_add le_rfl (norm_kernelFourier1D_le G s)
  nlinarith [norm_nonneg ((1 : ℂ) - kernelFourier1D G s)]

private theorem continuous_kernelFourier1D {G : ℝ → ℝ} (hG : Integrable G volume) :
    Continuous (kernelFourier1D G) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  refine continuousAt_of_dominated (bound := fun x : ℝ => |G x|) ?_ ?_ hG.abs ?_
  · refine Eventually.of_forall fun s => ?_
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable).mul ?_
    exact (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
      Complex.continuous_ofReal)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ae_of_all _ fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (-Complex.I * (s : ℂ) * (x : ℂ)) = (((-(s * x) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine ae_of_all _ fun x => ?_
    exact Continuous.continuousAt (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))

private theorem tendsto_kernelFourier1D_atTop (G : ℝ → ℝ) :
    Tendsto (kernelFourier1D G) atTop (nhds 0) := by
  have hrl : Tendsto (fun w : ℝ => ∫ x : ℝ, 𝐞 (-(x * w)) • (G x : ℂ))
      (cocompact ℝ) (nhds 0) :=
    Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ => (G x : ℂ))
  have hw : Tendsto (fun s : ℝ => s / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  refine (hrl.comp hw).congr fun s => ?_
  rw [kernelFourier1D_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have harg : 2 * Real.pi * -(x * (s / (2 * Real.pi))) = -(s * x) := by
    field_simp [Real.pi_ne_zero]
  rw [harg, show (-(s * x) : ℝ) = -s * x by ring, mul_comm (G x : ℂ)]
  push_cast
  ring_nf

private theorem tendsto_kernelFourier1D_atBot (G : ℝ → ℝ) :
    Tendsto (kernelFourier1D G) atBot (nhds 0) := by
  have hrl : Tendsto (fun w : ℝ => ∫ x : ℝ, 𝐞 (-(x * w)) • (G x : ℂ))
      (cocompact ℝ) (nhds 0) :=
    Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ => (G x : ℂ))
  have hw : Tendsto (fun s : ℝ => s / (2 * Real.pi)) atBot (cocompact ℝ) :=
    (tendsto_id.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  refine (hrl.comp hw).congr fun s => ?_
  rw [kernelFourier1D_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have harg : 2 * Real.pi * -(x * (s / (2 * Real.pi))) = -(s * x) := by
    field_simp [Real.pi_ne_zero]
  rw [harg, show (-(s * x) : ℝ) = -s * x by ring, mul_comm (G x : ℂ)]
  push_cast
  ring_nf

private theorem hasDerivAt_highPassTransferFn_div' {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (c : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun u : ℝ => highPassTransferFn G (c / u))
      (deriv (highPassTransferFn G) (c / κ) * (-c / κ ^ 2)) κ := by
  have hdiv : HasDerivAt (fun u : ℝ => c / u) (-c / κ ^ 2) κ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hκ).const_mul c
  exact ((contDiff_highPassTransferFn hG heven).differentiable (by simp)
    (c / κ)).hasDerivAt.comp κ hdiv

private theorem deriv_highPassTransferFn_neg' {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (s : ℝ) :
    deriv (highPassTransferFn G) (-s) = -deriv (highPassTransferFn G) s := by
  have h_out : HasDerivAt (highPassTransferFn G) (deriv (highPassTransferFn G) s) (-(-s)) := by
    rw [neg_neg]
    exact ((contDiff_highPassTransferFn hG heven).differentiable (by simp) s).hasDerivAt
  have hcomp : HasDerivAt (fun t => highPassTransferFn G (-t))
      (-deriv (highPassTransferFn G) s) (-s) :=
    (h_out.comp (-s) (hasDerivAt_neg (-s))).congr_deriv (by ring)
  have hcomp'' : HasDerivAt (highPassTransferFn G) (-deriv (highPassTransferFn G) s) (-s) :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [highPassTransferFn_def, kernelFourier1D_neg_of_even heven])
  exact hcomp''.deriv

private theorem abs_deriv_highPassTransferFn_div_eq {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    |deriv (fun u : ℝ => highPassTransferFn G (c / u)) κ| =
      |deriv (highPassTransferFn G) (|c| / κ)| * (|c| / κ ^ 2) := by
  rw [(hasDerivAt_highPassTransferFn_div' hG heven c hκ.ne').deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (sq_pos_of_pos hκ)]
  congr 1
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
  · rw [abs_of_neg hc, show c / κ = -((-c) / κ) by ring,
      deriv_highPassTransferFn_neg' hG heven, abs_neg]

private theorem integrableOn_abs_deriv_highPassTransferFn_Ioi {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ)) :
    IntegrableOn (fun s : ℝ => |deriv (highPassTransferFn G) s|) (Set.Ioi 0) := by
  obtain ⟨γ, C, hγ, hC⟩ := hTailDecay
  have hcont : Continuous (fun s : ℝ => |deriv (highPassTransferFn G) s|) := by
    rw [← iteratedDeriv_one]
    exact ((contDiff_highPassTransferFn hG heven).continuous_iteratedDeriv 1
      (WithTop.coe_le_coe.mpr le_top)).abs
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  have hpow : IntegrableOn (fun s : ℝ => C * s ^ (-γ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -γ < -1) zero_lt_one).const_mul C
  refine hpow.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact hC s hs.le

private theorem setLIntegral_abs_deriv_highPassTransferFn_div_le {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ κ in Set.Ioc a b, ENNReal.ofReal |deriv (fun u => highPassTransferFn G (c / u)) κ| ≤
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), |deriv (highPassTransferFn G) s|) := by
  let g_abs : ℝ → ℝ := fun s => |deriv (highPassTransferFn G) s|
  have hg_cont : Continuous g_abs := by
    dsimp only [g_abs]; rw [← iteratedDeriv_one]
    exact ((contDiff_highPassTransferFn hG heven).continuous_iteratedDeriv 1
      (WithTop.coe_le_coe.mpr le_top)).abs
  have hg_int := integrableOn_abs_deriv_highPassTransferFn_Ioi hG heven hTailDecay
  let I_tot : ℝ := ∫ s in Set.Ioi (0 : ℝ), g_abs s
  have hI_tot_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  have h_le : ∫ κ in a..b, |deriv (fun u => highPassTransferFn G (c / u)) κ| ≤ I_tot := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_div, deriv_const', abs_zero, intervalIntegral.integral_zero]
      exact hI_tot_nn
    · have hca : 0 < |c| := abs_pos.mpr hc
      have hb : 0 < b := lt_of_lt_of_le ha hab
      let I_fun : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g_abs t
      have hderiv : ∀ κ ∈ Set.uIcc a b,
          HasDerivAt (fun τ => -I_fun (|c| / τ))
            (|deriv (fun u => highPassTransferFn G (c / u)) κ|) κ := by
        intro κ hκ
        have hκ_pos : 0 < κ := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hκ).1
        have hI : HasDerivAt I_fun (g_abs (|c| / κ)) (|c| / κ) :=
          intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 _)
            (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
        have hdiv : HasDerivAt (fun τ : ℝ => |c| / τ) (-|c| / κ ^ 2) κ := by
          simpa [div_eq_mul_inv] using (hasDerivAt_inv hκ_pos.ne').const_mul |c|
        have hcomp := (hI.comp κ hdiv).neg
        rw [abs_deriv_highPassTransferFn_div_eq hG heven c hκ_pos]
        exact hcomp.congr_deriv (by ring)
      have hint_ab : IntervalIntegrable
          (fun κ => |deriv (fun u => highPassTransferFn G (c / u)) κ|) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        refine ContinuousOn.integrableOn_Icc ?_
        refine ((hg_cont.comp_continuousOn (continuousOn_const.div continuousOn_id
          fun κ (hκ : κ ∈ Set.Icc a b) => (lt_of_lt_of_le ha hκ.1).ne')).mul
          (continuousOn_const.div (continuousOn_id.pow 2)
            fun κ (hκ : κ ∈ Set.Icc a b) =>
              pow_ne_zero 2 (lt_of_lt_of_le ha hκ.1).ne')).congr
          fun κ (hκ : κ ∈ Set.Icc a b) =>
            abs_deriv_highPassTransferFn_div_eq hG heven c (lt_of_lt_of_le ha hκ.1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ab]
      have hIb_nn : 0 ≤ I_fun (|c| / b) :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _
      have hIa_le : I_fun (|c| / a) ≤ I_tot := by
        dsimp only [I_fun, I_tot]
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hg_int (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ ht => ht.1)
      linarith
  have hint_Ioc : IntegrableOn
      (fun κ => |deriv (fun u => highPassTransferFn G (c / u)) κ|) (Set.Ioc a b) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine ((hg_cont.comp_continuousOn (continuousOn_const.div continuousOn_id
      fun κ (hκ : κ ∈ Set.Icc a b) => (lt_of_lt_of_le ha hκ.1).ne')).mul
      (continuousOn_const.div (continuousOn_id.pow 2)
        fun κ (hκ : κ ∈ Set.Icc a b) =>
          pow_ne_zero 2 (lt_of_lt_of_le ha hκ.1).ne')).congr
      fun κ (hκ : κ ∈ Set.Icc a b) =>
        abs_deriv_highPassTransferFn_div_eq hG heven c (lt_of_lt_of_le ha hκ.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc (ae_of_all _ fun _ => abs_nonneg _),
    ← intervalIntegral.integral_of_le hab]
  exact ENNReal.ofReal_le_ofReal h_le

private lemma hasFiniteIntegral_Ioi_of_uniform_Ioc {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) {C_top : ℝ≥0∞} (hC_top : C_top < ⊤)
    (h_bound : ∀ n : ℕ, ∫⁻ κ in Set.Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ), ‖f κ‖ₑ ≤ C_top) :
    HasFiniteIntegral f (volume.restrict (Set.Ioi 0)) := by
  let S : ℕ → Set ℝ := fun n => Set.Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)
  have hS_sub : ∀ n, S n ⊆ Set.Ioi (0 : ℝ) := fun n κ hκ => lt_trans (by positivity) hκ.1
  have hS_mono : Monotone S := fun m n hmn κ hκ =>
    ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hκ.1,
      hκ.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩
  have hS_union : ⋃ n : ℕ, S n = Set.Ioi (0 : ℝ) := by
    refine Set.Subset.antisymm (Set.iUnion_subset hS_sub) fun κ hκ => ?_
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hκ
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt κ
    refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_⟩
    exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)) hn₁,
      hn₂.le.trans (by exact_mod_cast (by omega : n₂ ≤ max n₁ n₂ + 1))⟩
  let F_en : ℕ → ℝ → ℝ≥0∞ := fun n κ => (S n).indicator (fun t => ‖f t‖ₑ) κ
  have h_eq_fn : ∀ κ : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t => ‖f t‖ₑ) κ = ⨆ n : ℕ, F_en n κ := by
    intro κ
    rw [← hS_union]
    by_cases hκ : κ ∈ ⋃ n : ℕ, S n
    · rw [Set.indicator_of_mem hκ]
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hκ
      refine le_antisymm ?_ (iSup_le fun n => by by_cases hn : κ ∈ S n <;> simp [F_en, hn])
      exact le_iSup_of_le n₀ (by simp [F_en, hn₀])
    · rw [Set.indicator_of_notMem hκ]
      refine le_antisymm zero_le (iSup_le fun n => ?_)
      have hn : κ ∉ S n := fun h => hκ (Set.mem_iUnion.mpr ⟨n, h⟩)
      simp [F_en, hn]
  have h_iSup : ∫⁻ κ in Set.Ioi (0 : ℝ), ‖f κ‖ₑ = ⨆ n : ℕ, ∫⁻ κ in S n, ‖f κ‖ₑ := by
    rw [← lintegral_indicator measurableSet_Ioi]
    simp_rw [h_eq_fn]
    refine (lintegral_iSup' (fun n => ?_) (ae_of_all _ fun κ m n hmn => ?_)).trans ?_
    · have hcont_n : ContinuousOn (fun κ => ‖f κ‖ₑ) (S n) :=
        continuous_eNorm.comp_continuousOn (hf_cont.mono (hS_sub n))
      exact (aemeasurable_indicator_iff measurableSet_Ioc).mpr
        (hcont_n.aestronglyMeasurable measurableSet_Ioc).aemeasurable
    · by_cases hm : κ ∈ S m
      · simp [F_en, hm, hS_mono hmn hm]
      · simp [F_en, hm]
    · congr 1; ext n; dsimp only [S]; rw [lintegral_indicator measurableSet_Ioc]
  rw [HasFiniteIntegral, h_iSup]
  exact lt_of_le_of_lt (iSup_le h_bound) hC_top

/-! ### Periodic High-Pass Filtered Energy Conservation (Section 3.3, eqs. 21–22) -/

private theorem continuous_torusLowPassFilter1D {G : ℝ → ℝ} (hG : Integrable G volume)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Continuous (torusLowPassFilter1D G ℓ u) := by
  let f : ℝ → ℂ :=
    fun x => torusLowPassFilter1D G ℓ u (fun _ : Fin 1 => (x : UnitAddCircle))
  have hper : Function.Periodic f 1 := by
    intro x
    have hx : ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero]
    dsimp only [f]
    rw [hx]
  have hf_cont : Continuous f := continuous_torusLowPassFilter1D_lift hG hℓ u
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : Fact ((0 : ℝ) < 0 + 1) := ⟨by norm_num⟩
  have hlift_eq : ∀ q : UnitAddCircle,
      torusLowPassFilter1D G ℓ u (fun _ => q) = AddCircle.liftIco (1 : ℝ) 0 f q := by
    intro q
    obtain ⟨t, ht, rfl⟩ := by
      simpa only [Set.mem_image] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ Set.mem_univ q
    rw [zero_add] at ht
    rw [AddCircle.liftIco_zero_coe_apply ht]
  have hcirc : Continuous (fun q : UnitAddCircle => torusLowPassFilter1D G ℓ u (fun _ => q)) := by
    simpa only [hlift_eq] using AddCircle.liftIco_zero_continuous
      (by simpa using (hper 0).symm) hf_cont.continuousOn
  have heq : torusLowPassFilter1D G ℓ u =
      fun y : UnitAddTorus (Fin 1) => torusLowPassFilter1D G ℓ u (fun _ => y 0) :=
    funext fun y => congrArg _ (funext fun i => by rw [Subsingleton.elim i 0])
  rw [heq]
  exact hcirc.comp (continuous_apply 0)

private theorem continuous_torusHighPassFilter1D {G : ℝ → ℝ} (hG : Integrable G volume)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Continuous (torusHighPassFilter1D G ℓ u) :=
  u.continuous.sub (continuous_torusLowPassFilter1D hG hℓ u)

private noncomputable def torusHighPassFilter1DCMap {G : ℝ → ℝ} (hG : Integrable G volume)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : C(UnitAddTorus (Fin 1), ℂ)) : C(UnitAddTorus (Fin 1), ℂ) where
  toFun := torusHighPassFilter1D G ℓ u
  continuous_toFun := continuous_torusHighPassFilter1D hG hℓ u

/-- Cumulative high-pass energy $\mathcal{E}'(k_\ell) = \frac{1}{2}\langle |u'_\ell|^2 \rangle$
for a continuous periodic field $u \in C(\mathbb{T}^1, \mathbb{C})$ filtered with kernel $G$ at
filtering wavenumber $k_\ell = 1/\ell$ ($L = 1$, Section 3.3, eqs. (18), (22)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def torusCumHighPassEnergy1D (G : ℝ → ℝ)
    (u : C(UnitAddTorus (Fin 1), ℂ)) (kℓ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * periodicMean (fun x => ‖torusHighPassFilter1D G (1 / kℓ) u x‖ ^ 2)

theorem torusCumHighPassEnergy1D_def (G : ℝ → ℝ)
    (u : C(UnitAddTorus (Fin 1), ℂ)) (kℓ : ℝ) :
    torusCumHighPassEnergy1D G u kℓ =
      (1 / 2 : ℝ) * periodicMean (fun x => ‖torusHighPassFilter1D G (1 / kℓ) u x‖ ^ 2) :=
  rfl

/-- Parseval expansion of `torusCumHighPassEnergy1D` in terms of the high-pass transfer function
$|1 - \widehat{G}(2\pi m / k_\ell)|^2$ and the Fourier energy of $u$ (Section 3.3, eqs. (19),
(22)). -/
theorem hasSum_torusCumHighPassEnergy1D {G : ℝ → ℝ} (hG : Integrable G volume)
    (u : C(UnitAddTorus (Fin 1), ℂ)) {kℓ : ℝ} (hkℓ : 0 < kℓ) :
    HasSum (fun m : ℤ =>
        highPassTransferFn G (2 * Real.pi * m / kℓ) *
          ((1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2))
      (torusCumHighPassEnergy1D G u kℓ) := by
  have hℓ : 0 < (1 / kℓ) := one_div_pos.mpr hkℓ
  let f_hp := torusHighPassFilter1DCMap hG hℓ u
  let u_hp := f_hp.toLp (E := ℂ) 2 volume ℂ
  have hparseval := (UnitAddTorus.hasSum_sq_mFourierCoeff u_hp).mul_left (1 / 2 : ℝ)
  have hint_eq : (1 / 2 : ℝ) * ∫ t : UnitAddTorus (Fin 1), ‖u_hp t‖ ^ 2 =
      torusCumHighPassEnergy1D G u kℓ := by
    rw [torusCumHighPassEnergy1D_def, periodicMean_eq_integral]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f_hp] with t ht
    rw [ht]
    rfl
  rw [hint_eq] at hparseval
  have h_reidx := ((Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff).mpr hparseval
  refine h_reidx.congr_fun fun m => ?_
  have hk_eq : (Equiv.funUnique (Fin 1) ℤ).symm m = ![m] := by ext i; fin_cases i; rfl
  dsimp only [Function.comp_apply]
  rw [hk_eq, UnitAddTorus.mFourierCoeff_toLp f_hp ![m]]
  dsimp only [f_hp, torusHighPassFilter1DCMap, ContinuousMap.coe_mk]
  rw [mFourierCoeff_torusHighPassFilter1D hG hℓ u m, filteringWavenumber_def,
    one_div_one_div, norm_mul, mul_pow, highPassTransferFn_def]
  ring

theorem torusCumHighPassEnergy1D_eq_tsum {G : ℝ → ℝ} (hG : Integrable G volume)
    (u : C(UnitAddTorus (Fin 1), ℂ)) {kℓ : ℝ} (hkℓ : 0 < kℓ) :
    torusCumHighPassEnergy1D G u kℓ =
      ∑' m : ℤ, highPassTransferFn G (2 * Real.pi * m / kℓ) *
        ((1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2) :=
  (hasSum_torusCumHighPassEnergy1D hG u hkℓ).tsum_eq.symm

private lemma summable_half_mFourierCoeff_sq (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Summable (fun m : ℤ => (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2) := by
  have h := ((Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff).mpr
    ((UnitAddTorus.hasSum_sq_mFourierCoeff (u.toLp (E := ℂ) 2 volume ℂ)).mul_left (1 / 2 : ℝ))
  refine h.summable.congr fun m => ?_
  have hk_eq : (Equiv.funUnique (Fin 1) ℤ).symm m = ![m] := by ext i; fin_cases i; rfl
  dsimp only [Function.comp_apply]
  rw [hk_eq, UnitAddTorus.mFourierCoeff_toLp u ![m]]

private lemma mFourierCoeff_sub_const_eq (u : C(UnitAddTorus (Fin 1), ℂ)) (c : ℂ) (m : ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => u x - c) ![m] =
      UnitAddTorus.mFourierCoeff u ![m] - (if m = 0 then c else 0) := by
  let u_sub : C(UnitAddTorus (Fin 1), ℂ) := ⟨fun x => u x - c, u.continuous.sub continuous_const⟩
  have h_int_of_cont : ∀ (f : UnitAddTorus (Fin 1) → ℂ), Continuous f → Integrable f volume :=
    fun f hf =>
      (ContinuousMap.memLp (p := 1) volume ℂ ⟨f, hf⟩).integrable le_rfl
  have h1 : UnitAddTorus.mFourierCoeff u_sub ![m] =
      UnitAddTorus.mFourierCoeff u ![m] - UnitAddTorus.mFourierCoeff (fun _ => c) ![m] := by
    simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul, mul_sub, u_sub, ContinuousMap.coe_mk]
    refine integral_sub ?_ ?_
    · exact h_int_of_cont _ ((UnitAddTorus.mFourier (-![m])).continuous.mul u.continuous)
    · exact h_int_of_cont _ ((UnitAddTorus.mFourier (-![m])).continuous.mul continuous_const)
  have hconst : UnitAddTorus.mFourierCoeff (fun _ => c) ![m] = if m = 0 then c else 0 := by
    have heq : (fun t : UnitAddTorus (Fin 1) =>
        UnitAddTorus.mFourier (-![m]) t • c) =
        fun t => c * (UnitAddTorus.mFourier (-![m]) t •
          (UnitAddTorus.mFourier (0 : Fin 1 → ℤ)) t) := by
      ext t; simp [UnitAddTorus.mFourier_zero]; ring
    rw [UnitAddTorus.mFourierCoeff, heq, integral_const_mul]
    have hcoeff0 : ∫ t : UnitAddTorus (Fin 1),
        UnitAddTorus.mFourier (-![m]) t • (UnitAddTorus.mFourier (0 : Fin 1 → ℤ)) t =
        UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierBasis (0 : Fin 1 → ℤ)) ![m] := by
      rw [UnitAddTorus.coe_mFourierBasis, UnitAddTorus.mFourierBasis_repr]
      refine integral_congr_ae ?_
      filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 1) 2 0] with t ht
      rw [ht]
    rw [hcoeff0, UnitAddTorus.mFourierBasis.repr_self]
    by_cases hm : m = 0
    · subst hm
      have h0 : (![(0 : ℤ)] : Fin 1 → ℤ) = 0 := by ext i; fin_cases i; rfl
      simp [h0]
    · have hne : ![m] ≠ (0 : Fin 1 → ℤ) := fun h => hm (congrFun h 0)
      simp [hm, hne, lp.single_apply]
  rw [← hconst]; exact h1

private theorem tsum_half_normSq_sub_periodicMean (u : C(UnitAddTorus (Fin 1), ℂ)) :
    (∑' m : ℤ, if m = 0 then (0 : ℝ) else
        (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2) =
      (1 / 2 : ℝ) * periodicMean (fun x => ‖u x - periodicMean u‖ ^ 2) := by
  let μ := periodicMean u
  let u_fluct : C(UnitAddTorus (Fin 1), ℂ) := ⟨fun x => u x - μ, u.continuous.sub continuous_const⟩
  have hp := ((Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff).mpr
    ((UnitAddTorus.hasSum_sq_mFourierCoeff (u_fluct.toLp (E := ℂ) 2 volume ℂ)).mul_left (1 / 2 : ℝ))
  have hint_eq : (1 / 2 : ℝ) * ∫ t : UnitAddTorus (Fin 1), ‖(u_fluct.toLp 2 volume ℂ) t‖ ^ 2 =
      (1 / 2 : ℝ) * periodicMean (fun x => ‖u x - μ‖ ^ 2) := by
    rw [periodicMean_eq_integral]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume u_fluct] with t ht
    rw [ht]
    rfl
  rw [hint_eq] at hp
  rw [← hp.tsum_eq]
  refine tsum_congr fun m => ?_
  have hk_eq : (Equiv.funUnique (Fin 1) ℤ).symm m = ![m] := by ext i; fin_cases i; rfl
  dsimp only [Function.comp_apply]
  rw [hk_eq, UnitAddTorus.mFourierCoeff_toLp u_fluct ![m]]
  change (if m = 0 then 0 else (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2) =
    (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff (fun x => u x - μ) ![m]‖ ^ 2
  rw [mFourierCoeff_sub_const_eq]
  by_cases hm : m = 0
  · subst hm
    have h0 : (![(0 : ℤ)] : Fin 1 → ℤ) = 0 := by ext i; fin_cases i; rfl
    simp [h0, mFourierCoeff_zero_eq_periodicMean, μ]
  · simp [hm]

/-- **Large-scale limit of cumulative high-pass energy** (Section 3.3, eq. (22)): for any
normalized integrable kernel $G \in L^1(\mathbb{R})$ and continuous periodic field $u$,
$$\lim_{k_\ell \to 0^+} \mathcal{E}'(k_\ell) =
\frac{1}{2}\langle |u - \langle u \rangle|^2 \rangle.$$ -/
theorem tendsto_torusCumHighPassEnergy1D_zero {G : ℝ → ℝ} (hG : Integrable G volume)
    (hnorm : ∫ x : ℝ, G x = 1) (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Tendsto (torusCumHighPassEnergy1D G u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x - periodicMean u‖ ^ 2))) := by
  let coeff : ℤ → ℝ := fun m => (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2
  let M_G : ℝ := (1 + ∫ x : ℝ, |G x|) ^ 2
  have hsum_bound : Summable (fun m : ℤ => M_G * coeff m) :=
    (summable_half_mFourierCoeff_sq u).mul_left M_G
  have h_tendsto : Tendsto (fun kℓ : ℝ => ∑' m : ℤ,
      highPassTransferFn G (2 * Real.pi * m / kℓ) * coeff m)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑' m : ℤ, if m = 0 then (0 : ℝ) else coeff m)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_
    · intro m
      by_cases hm : m = 0
      · subst hm
        simp only [Int.cast_zero, mul_zero, zero_div, ↓reduceIte]
        have h0 : highPassTransferFn G 0 = 0 := by
          simp [highPassTransferFn_def, kernelFourier1D_zero, hnorm]
        simp [h0]
      · simp only [hm, ↓reduceIte]
        have harg : Tendsto (fun kℓ : ℝ => 2 * Real.pi * m / kℓ)
            (nhdsWithin 0 (Set.Ioi 0)) atTop ∨
            Tendsto (fun kℓ : ℝ => 2 * Real.pi * m / kℓ)
              (nhdsWithin 0 (Set.Ioi 0)) atBot := by
          rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0) with hm_lt | hm_gt
          · right
            have hneg : 0 < -(2 * Real.pi * m) := by nlinarith [Real.pi_pos]
            have hinv : Tendsto (fun kℓ : ℝ => (-(2 * Real.pi * m)) * kℓ⁻¹)
                (nhdsWithin 0 (Set.Ioi 0)) atTop :=
              tendsto_inv_nhdsGT_zero.const_mul_atTop hneg
            simpa [div_eq_mul_inv, neg_mul] using
              (tendsto_neg_atBot_iff.mpr hinv : Tendsto (fun kℓ : ℝ =>
                -(-(2 * Real.pi * m) * kℓ⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) atBot)
          · left
            have hpos : 0 < 2 * Real.pi * m := by nlinarith [Real.pi_pos]
            simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hpos
        have hkf : Tendsto (fun kℓ : ℝ => kernelFourier1D G (2 * Real.pi * m / kℓ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          rcases harg with h_top | h_bot
          · exact (tendsto_kernelFourier1D_atTop G).comp h_top
          · exact (tendsto_kernelFourier1D_atBot G).comp h_bot
        have htf : Tendsto (fun kℓ : ℝ => highPassTransferFn G (2 * Real.pi * m / kℓ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have hsub : Tendsto (fun kℓ : ℝ => (1 : ℂ) - kernelFourier1D G (2 * Real.pi * m / kℓ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            simpa using tendsto_const_nhds.sub hkf
          simpa [highPassTransferFn_def] using (hsub.norm.pow 2)
        simpa using htf.mul_const (coeff m)
    · filter_upwards [self_mem_nhdsWithin] with kℓ _ m
      rw [Real.norm_of_nonneg (mul_nonneg (highPassTransferFn_nonneg _ _)
        (by dsimp [coeff]; positivity))]
      exact mul_le_mul_of_nonneg_right (highPassTransferFn_le_sq' G _)
        (by dsimp [coeff]; positivity)
  rw [← tsum_half_normSq_sub_periodicMean u]
  refine h_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with kℓ hkℓ
  exact (torusCumHighPassEnergy1D_eq_tsum hG u hkℓ).symm

/-- Zero-mean specialization of `tendsto_torusCumHighPassEnergy1D_zero` (Section 3.3, eq. (22)):
when $\langle u \rangle = 0$, $\lim_{k_\ell \to 0^+} \mathcal{E}'(k_\ell) =
\frac{1}{2}\langle |u|^2 \rangle$. -/
theorem tendsto_torusCumHighPassEnergy1D_zero_meanZero {G : ℝ → ℝ} (hG : Integrable G volume)
    (hnorm : ∫ x : ℝ, G x = 1) {u : C(UnitAddTorus (Fin 1), ℂ)} (hmean : periodicMean u = 0) :
    Tendsto (torusCumHighPassEnergy1D G u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2))) := by
  simpa [hmean] using tendsto_torusCumHighPassEnergy1D_zero hG hnorm u

/-- Small-scale limit of cumulative high-pass energy (Section 3.3, eqs. (21)–(22)):
$\lim_{k_\ell \to \infty} \mathcal{E}'(k_\ell) = 0$. -/
theorem tendsto_torusCumHighPassEnergy1D_atTop {G : ℝ → ℝ} (hG : Integrable G volume)
    (hnorm : ∫ x : ℝ, G x = 1) (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Tendsto (torusCumHighPassEnergy1D G u) atTop (nhds 0) := by
  let coeff : ℤ → ℝ := fun m => (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2
  let M_G : ℝ := (1 + ∫ x : ℝ, |G x|) ^ 2
  have hsum_bound : Summable (fun m : ℤ => M_G * coeff m) :=
    (summable_half_mFourierCoeff_sq u).mul_left M_G
  have h_tendsto : Tendsto (fun kℓ : ℝ => ∑' m : ℤ,
      highPassTransferFn G (2 * Real.pi * m / kℓ) * coeff m)
      atTop (nhds (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_
    · intro m
      have harg : Tendsto (fun kℓ : ℝ => 2 * Real.pi * m / kℓ) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have htf : Tendsto (fun kℓ : ℝ => highPassTransferFn G (2 * Real.pi * m / kℓ))
          atTop (nhds (highPassTransferFn G 0)) := by
        have hcont : Continuous (highPassTransferFn G) := by
          rw [show highPassTransferFn G = fun s : ℝ => ‖(1 : ℂ) - kernelFourier1D G s‖ ^ 2 from
            funext (highPassTransferFn_def G)]
          exact (continuous_const.sub (continuous_kernelFourier1D hG)).norm.pow 2
        exact (hcont.continuousAt.tendsto).comp harg
      have h0 : highPassTransferFn G 0 = 0 := by
        simp [highPassTransferFn_def, kernelFourier1D_zero, hnorm]
      rw [h0] at htf
      simpa using htf.mul_const (coeff m)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ _ m
      rw [Real.norm_of_nonneg (mul_nonneg (highPassTransferFn_nonneg _ _)
        (by dsimp [coeff]; positivity))]
      exact mul_le_mul_of_nonneg_right (highPassTransferFn_le_sq' G _)
        (by dsimp [coeff]; positivity)
  rw [tsum_zero] at h_tendsto
  refine h_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ hkℓ
  exact (torusCumHighPassEnergy1D_eq_tsum hG u hkℓ).symm

/-- Term-by-term differentiation of `torusCumHighPassEnergy1D` on $(0, \infty)$ under $O(s^{-1})$
transfer-derivative tail decay. -/
theorem hasDerivAt_torusCumHighPassEnergy1D {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (u : C(UnitAddTorus (Fin 1), ℂ)) {kℓ : ℝ} (hkℓ : 0 < kℓ) :
    HasDerivAt (torusCumHighPassEnergy1D G u)
      (∑' m : ℤ, deriv (fun κ => highPassTransferFn G (2 * Real.pi * m / κ)) kℓ *
        ((1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2)) kℓ := by
  obtain ⟨M, _, hM⟩ := abs_mul_deriv_highPassTransferFn_le hG heven hTailDecay
  let coeff : ℤ → ℝ := fun m => (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2
  let F : ℝ → ℤ → ℝ := fun κ m => highPassTransferFn G (2 * Real.pi * m / κ) * coeff m
  have h_summable : ∀ κ : ℝ, Summable (F κ) := fun κ =>
    ((summable_half_mFourierCoeff_sq u).mul_left ((1 + ∫ x : ℝ, |G x|) ^ 2)).of_nonneg_of_le
      (fun m => mul_nonneg (highPassTransferFn_nonneg _ _) (by dsimp [coeff]; positivity))
      (fun m => mul_le_mul_of_nonneg_right (highPassTransferFn_le_sq' G _)
        (by dsimp [coeff]; positivity))
  rw [hasDerivAt_iff_tendsto_slope]
  have hsum_bound : Summable (fun m : ℤ => (2 * M / kℓ) * coeff m) :=
    (summable_half_mFourierCoeff_sq u).mul_left (2 * M / kℓ)
  have h_tendsto : Tendsto (fun κ : ℝ => ∑' m : ℤ,
      ((κ - kℓ)⁻¹ * (highPassTransferFn G (2 * Real.pi * m / κ) -
        highPassTransferFn G (2 * Real.pi * m / kℓ)) * coeff m))
      (nhdsWithin kℓ {kℓ}ᶜ)
      (nhds (∑' m : ℤ, deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) kℓ *
        coeff m)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_
    · intro m
      have hd := (hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m)
        hkℓ.ne').tendsto_slope
      have hd' : Tendsto (fun κ : ℝ =>
          (κ - kℓ)⁻¹ * (highPassTransferFn G (2 * Real.pi * m / κ) -
            highPassTransferFn G (2 * Real.pi * m / kℓ)))
          (nhdsWithin kℓ {kℓ}ᶜ)
          (nhds (deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) kℓ)) := by
        rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m) hkℓ.ne').deriv]
        exact hd.congr fun κ => by rw [slope_def_field]; ring
      exact hd'.mul_const (coeff m)
    · have hnhds : Set.Ioo (kℓ / 2) (2 * kℓ) ∩ {kℓ}ᶜ ∈ nhdsWithin kℓ ({kℓ}ᶜ) :=
        Set.inter_comm _ _ ▸
          inter_mem_nhdsWithin {kℓ}ᶜ (Ioo_mem_nhds (half_lt_self hkℓ) (lt_two_mul_self hkℓ))
      filter_upwards [hnhds] with κ ⟨hκ_Ioo, hκ_ne⟩ m
      have hkℓ_Ioo : kℓ ∈ Set.Ioo (kℓ / 2) (2 * kℓ) := ⟨half_lt_self hkℓ, lt_two_mul_self hkℓ⟩
      have h_mvt : |highPassTransferFn G (2 * Real.pi * m / κ) -
          highPassTransferFn G (2 * Real.pi * m / kℓ)| ≤ (2 * M / kℓ) * |κ - kℓ| := by
        refine (convex_Ioo (kℓ / 2) (2 * kℓ)).norm_image_sub_le_of_norm_deriv_le
          (f := fun τ : ℝ => highPassTransferFn G (2 * Real.pi * m / τ)) ?_ ?_
          hkℓ_Ioo hκ_Ioo
        · intro t ht
          have ht_pos : 0 < t := lt_trans (half_pos hkℓ) ht.1
          exact (hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m)
            ht_pos.ne').differentiableAt
        · intro t ht
          have ht_pos : 0 < t := lt_trans (half_pos hkℓ) ht.1
          rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m) ht_pos.ne').deriv,
            Real.norm_eq_abs, show deriv (highPassTransferFn G) (2 * Real.pi * m / t) *
              (-(2 * Real.pi * m) / t ^ 2) =
              -(t⁻¹ * ((2 * Real.pi * m / t) * deriv (highPassTransferFn G)
                (2 * Real.pi * m / t))) by field_simp [ht_pos.ne'],
            abs_neg, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
          have hinv : t⁻¹ ≤ 2 / kℓ := by
            rw [← one_div, div_le_div_iff₀ ht_pos hkℓ]; linarith [ht.1]
          exact (mul_le_mul hinv (hM _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hκ_sub_pos : 0 < |κ - kℓ| := abs_pos.mpr (sub_ne_zero.mpr hκ_ne)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ coeff m by dsimp [coeff]; positivity),
        abs_mul, abs_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by dsimp [coeff]; positivity)
      calc |κ - kℓ|⁻¹ * |highPassTransferFn G (2 * Real.pi * m / κ) -
            highPassTransferFn G (2 * Real.pi * m / kℓ)|
          ≤ |κ - kℓ|⁻¹ * ((2 * M / kℓ) * |κ - kℓ|) :=
            mul_le_mul_of_nonneg_left h_mvt (inv_nonneg.mpr hκ_sub_pos.le)
        _ = 2 * M / kℓ := by field_simp [hκ_sub_pos.ne']
  refine h_tendsto.congr' ?_
  have hnhds : Set.Ioo (kℓ / 2) (2 * kℓ) ∈ nhdsWithin kℓ ({kℓ}ᶜ) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (half_lt_self hkℓ) (lt_two_mul_self hkℓ))
  filter_upwards [hnhds] with κ hκ
  have hκ_pos : 0 < κ := lt_trans (half_pos hkℓ) hκ.1
  rw [slope_def_module, torusCumHighPassEnergy1D_eq_tsum hG.integrable u hκ_pos,
    torusCumHighPassEnergy1D_eq_tsum hG.integrable u hkℓ, smul_eq_mul,
    ← (h_summable κ).tsum_sub (h_summable kℓ), ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  dsimp only [F]
  ring

/-- Continuity of `highPassSpectrum (torusCumHighPassEnergy1D G u)` on $(0, \infty)$ under
$O(s^{-1})$ transfer-derivative tail decay. -/
theorem continuousOn_highPassSpectrum_torusCumHighPassEnergy1D {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (u : C(UnitAddTorus (Fin 1), ℂ)) :
    ContinuousOn (highPassSpectrum (torusCumHighPassEnergy1D G u)) (Set.Ioi 0) := by
  obtain ⟨M, _, hM⟩ := abs_mul_deriv_highPassTransferFn_le hG heven hTailDecay
  let coeff : ℤ → ℝ := fun m => (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2
  have hcont_deriv : Continuous (deriv (highPassTransferFn G)) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_highPassTransferFn hG heven).continuous_iteratedDeriv 1
      (WithTop.coe_le_coe.mpr le_top)
  refine ContinuousOn.congr (f := fun κ : ℝ => -∑' m : ℤ,
      deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ * coeff m) ?_ ?_
  · intro kℓ (hkℓ : 0 < kℓ)
    have h_tendsto : Tendsto (fun κ : ℝ => -∑' m : ℤ,
        deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ * coeff m)
        (nhds kℓ)
        (nhds (-∑' m : ℤ, deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) kℓ *
          coeff m)) := by
      refine Tendsto.neg (tendsto_tsum_of_dominated_convergence
        ((summable_half_mFourierCoeff_sq u).mul_left (2 * M / kℓ)) ?_ ?_)
      · intro m
        have heq : (fun κ : ℝ =>
            deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ * coeff m) =ᶠ[nhds kℓ]
            (fun κ : ℝ => deriv (highPassTransferFn G) (2 * Real.pi * m / κ) *
              (-(2 * Real.pi * m) / κ ^ 2) * coeff m) := by
          filter_upwards [Ioi_mem_nhds hkℓ] with κ (hκ : 0 < κ)
          rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m) hκ.ne').deriv]
        refine Tendsto.congr' heq.symm ?_
        rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m) hkℓ.ne').deriv]
        exact (((hcont_deriv.continuousAt.comp
          ((continuousAt_const.div continuousAt_id hkℓ.ne'))).mul
          (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hkℓ.ne'))).mul
          continuousAt_const)
      · filter_upwards [Ioo_mem_nhds (half_lt_self hkℓ) (lt_two_mul_self hkℓ)] with κ hκ m
        have hκ_pos : 0 < κ := lt_trans (half_pos hkℓ) hκ.1
        have hrewrite : deriv (highPassTransferFn G) (2 * Real.pi * m / κ) *
            (-(2 * Real.pi * m) / κ ^ 2) =
            -(κ⁻¹ * ((2 * Real.pi * m / κ) * deriv (highPassTransferFn G)
              (2 * Real.pi * m / κ))) := by field_simp [hκ_pos.ne']
        rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m) hκ_pos.ne').deriv,
          Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ coeff m by dsimp [coeff]; positivity),
          hrewrite, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
        have hinv : κ⁻¹ ≤ 2 / kℓ := by
          rw [← one_div, div_le_div_iff₀ hκ_pos hkℓ]; linarith [hκ.1]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hinv (hM _) (abs_nonneg _) (by positivity)).trans_eq (by ring))
          (by dsimp [coeff]; positivity)
    exact ContinuousAt.continuousWithinAt h_tendsto
  · intro κ (hκ : 0 < κ)
    rw [highPassSpectrum_def, (hasDerivAt_torusCumHighPassEnergy1D hG heven hTailDecay u hκ).deriv]

/-- Improper-integral energy conservation for a periodic high-pass filtered field under $O(s^{-1})$
transfer-derivative tail decay (covering the top-hat kernel $H_1$ as well as Gaussian kernels,
Section 3.3, eqs. (21)–(22)). -/
theorem periodic_highPass_energy_conservation_tendsto {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x) (hnorm : ∫ x : ℝ, G x = 1)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Tendsto (fun p : ℝ × ℝ =>
        (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 +
          ∫ k in p.1..p.2, highPassSpectrum (torusCumHighPassEnergy1D G u) k)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop)
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2))) := by
  have hu_mem : MemLp u 2 volume := ContinuousMap.memLp (p := 2) volume ℂ u
  rw [half_periodicMean_normSq_decomp hu_mem]
  refine tendsto_const_nhds.add (tendsto_integral_highPassSpectrum ?_ ?_ ?_ ?_)
  · intro k hk
    exact (hasDerivAt_torusCumHighPassEnergy1D hG heven hTailDecay u
      hk).differentiableAt.differentiableWithinAt
  · exact continuousOn_highPassSpectrum_torusCumHighPassEnergy1D hG heven hTailDecay u
  · exact tendsto_torusCumHighPassEnergy1D_zero hG.integrable hnorm u
  · exact tendsto_torusCumHighPassEnergy1D_atTop hG.integrable hnorm u

/-- Global Bochner integrability of `highPassSpectrum (torusCumHighPassEnergy1D G u)` on
$(0, \infty)$ when the transfer-function derivative decays as $O(s^{-\gamma})$ ($\gamma > 1$). -/
theorem integrableOn_highPassSpectrum_torusCumHighPassEnergy1D {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (u : C(UnitAddTorus (Fin 1), ℂ)) :
    IntegrableOn (highPassSpectrum (torusCumHighPassEnergy1D G u)) (Set.Ioi 0) := by
  obtain ⟨γ, C, hγ, hC⟩ := hTailDecay
  have hTail1 : ∃ (γ' C' : ℝ), 1 ≤ γ' ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C' * s ^ (-γ') := ⟨γ, C, hγ.le, hC⟩
  have hcont := continuousOn_highPassSpectrum_torusCumHighPassEnergy1D hG heven hTail1 u
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  let coeff : ℤ → ℝ := fun m => (1 / 2 : ℝ) * ‖UnitAddTorus.mFourierCoeff u ![m]‖ ^ 2
  let I_tot : ℝ := ∫ s in Set.Ioi (0 : ℝ), |deriv (highPassTransferFn G) s|
  have hI_tot_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  refine hasFiniteIntegral_Ioi_of_uniform_Ioc hcont
    (C_top := ENNReal.ofReal (I_tot * ∑' m : ℤ, coeff m))
    ENNReal.ofReal_lt_top fun n => ?_
  let S_n : Set ℝ := Set.Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)
  have hS_sub : S_n ⊆ Set.Ioi (0 : ℝ) := fun κ hκ => lt_trans (by positivity) hκ.1
  have h_pt : ∀ κ ∈ S_n, ‖highPassSpectrum (torusCumHighPassEnergy1D G u) κ‖ₑ ≤
      ∑' m : ℤ, ENNReal.ofReal
        (|deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m) := by
    intro κ hκ
    have hκ_pos : 0 < κ := hS_sub hκ
    rw [highPassSpectrum_def, (hasDerivAt_torusCumHighPassEnergy1D hG heven hTail1 u hκ_pos).deriv,
      eNorm_neg, Real.eNorm_eq_ofReal_abs]
    have hsum_abs : Summable (fun m : ℤ =>
        |deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m) := by
      obtain ⟨M, _, hM⟩ := abs_mul_deriv_highPassTransferFn_le hG heven hTail1
      refine ((summable_half_mFourierCoeff_sq u).mul_left (M / κ)).of_nonneg_of_le
        (fun m => mul_nonneg (abs_nonneg _) (by dsimp [coeff]; positivity)) (fun m => ?_)
      rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m) hκ_pos.ne').deriv,
        show deriv (highPassTransferFn G) (2 * Real.pi * m / κ) * (-(2 * Real.pi * m) / κ ^ 2) =
          -(κ⁻¹ * ((2 * Real.pi * m / κ) * deriv (highPassTransferFn G)
            (2 * Real.pi * m / κ))) by field_simp [hκ_pos.ne'],
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hM _) (inv_pos.mpr hκ_pos).le).trans_eq (by ring))
        (by dsimp [coeff]; positivity)
    have h_norm : |∑' m : ℤ, deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ *
          coeff m| ≤
        ∑' m : ℤ, |deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun m => ?_)
      · exact hsum_abs.congr fun m => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (show 0 ≤ coeff m by dsimp [coeff]; positivity)]
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ coeff m by dsimp [coeff]; positivity)]
    calc ENNReal.ofReal |∑' m : ℤ,
          deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ * coeff m|
        ≤ ENNReal.ofReal (∑' m : ℤ,
            |deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m) :=
          ENNReal.ofReal_le_ofReal h_norm
      _ = ∑' m : ℤ, ENNReal.ofReal
            (|deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m) :=
          ENNReal.ofReal_tsum_of_nonneg
            (fun m => mul_nonneg (abs_nonneg _) (by dsimp [coeff]; positivity)) hsum_abs
  have h_meas_abs : ∀ m : ℤ, AEMeasurable (fun κ : ℝ =>
      ENNReal.ofReal |deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ|)
      (volume.restrict S_n) := by
    intro m
    have hcont_m : ContinuousOn (fun κ : ℝ =>
        |deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ|) S_n := by
      have hcont_d : Continuous (deriv (highPassTransferFn G)) := by
        rw [← iteratedDeriv_one]
        exact (contDiff_highPassTransferFn hG heven).continuous_iteratedDeriv 1
          (WithTop.coe_le_coe.mpr le_top)
      refine ContinuousOn.congr (f := fun κ : ℝ =>
          |deriv (highPassTransferFn G) (2 * Real.pi * m / κ) *
            (-(2 * Real.pi * m) / κ ^ 2)|) ?_ ?_
      · exact ((hcont_d.comp_continuousOn
          ((continuousOn_const (c := (2 * Real.pi * m : ℝ))).div continuousOn_id
            fun κ (hκ : κ ∈ S_n) => (hS_sub hκ).ne')).mul
          ((continuousOn_const (c := -(2 * Real.pi * m : ℝ))).div
            (continuousOn_id.pow 2) fun κ (hκ : κ ∈ S_n) =>
              pow_ne_zero 2 (hS_sub hκ).ne')).abs
      · intro κ hκ
        dsimp only
        rw [(hasDerivAt_highPassTransferFn_div' hG heven (2 * Real.pi * m)
          (hS_sub hκ).ne').deriv]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_m).aemeasurable measurableSet_Ioc
  have h_meas : ∀ m : ℤ, AEMeasurable (fun κ : ℝ => ENNReal.ofReal
      (|deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m))
      (volume.restrict S_n) := fun m => by
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact (h_meas_abs m).mul_const _
  calc ∫⁻ κ in S_n, ‖highPassSpectrum (torusCumHighPassEnergy1D G u) κ‖ₑ
      ≤ ∫⁻ κ in S_n, ∑' m : ℤ, ENNReal.ofReal
          (|deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m) :=
        setLIntegral_mono' measurableSet_Ioc h_pt
    _ = ∑' m : ℤ, ∫⁻ κ in S_n, ENNReal.ofReal
          (|deriv (fun τ => highPassTransferFn G (2 * Real.pi * m / τ)) κ| * coeff m) :=
        lintegral_tsum h_meas
    _ ≤ ∑' m : ℤ, ENNReal.ofReal I_tot * ENNReal.ofReal (coeff m) := by
        refine tsum_le_tsum fun m => ?_
        simp_rw [ENNReal.ofReal_mul (abs_nonneg _), lintegral_mul_const'' _ (h_meas_abs m)]
        gcongr
        exact setLIntegral_abs_deriv_highPassTransferFn_div_le hG heven ⟨γ, C, hγ, hC⟩
          (2 * Real.pi * m) (by positivity) (by
            have : (1 / (n + 1 : ℝ)) ≤ n + 1 := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
            exact this)
    _ = ENNReal.ofReal (I_tot * ∑' m : ℤ, coeff m) := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun m => by positivity) (summable_half_mFourierCoeff_sq u),
          ← ENNReal.ofReal_mul hI_tot_nn]

/-- **Energy conservation of the high-pass filtering spectrum** (Section 3.3, eqs. (21)–(22)):
for any even rapidly-decaying normalized kernel $G$ whose transfer-function derivative decays as
$O(s^{-\gamma})$ ($\gamma > 1$) and any continuous periodic field
$u \in C(\mathbb{T}^1, \mathbb{C})$,
$$\frac{1}{2}\langle |u|^2 \rangle = \frac{1}{2}|\langle u \rangle|^2 +
\int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell,$$
where $\overline{E}'(k_\ell) = -\frac{\mathrm{d}}{\mathrm{d}k_\ell}\mathcal{E}'(k_\ell)$ is the
high-pass filtering spectrum of $\mathcal{E}'(k_\ell) = \frac{1}{2}\langle |u'_\ell|^2 \rangle$.
(Eq. (22) states $\frac{1}{2}\langle |u|^2\rangle$ implicitly assuming $\langle u\rangle = 0$;
for general $u$, $\lim_{k_\ell\to 0^+}\mathcal{E}'(k_\ell) =
\frac{1}{2}\langle |u - \langle u\rangle|^2\rangle$.) -/
theorem periodic_highPass_energy_conservation {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x) (hnorm : ∫ x : ℝ, G x = 1)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (u : C(UnitAddTorus (Fin 1), ℂ)) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 +
        ∫ k in Set.Ioi 0, highPassSpectrum (torusCumHighPassEnergy1D G u) k := by
  obtain ⟨γ, C, hγ, hC⟩ := hTailDecay
  have hTail1 : ∃ (γ' C' : ℝ), 1 ≤ γ' ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C' * s ^ (-γ') := ⟨γ, C, hγ.le, hC⟩
  have hu_mem : MemLp u 2 volume := ContinuousMap.memLp (p := 2) volume ℂ u
  rw [half_periodicMean_normSq_decomp hu_mem]
  congr 1
  refine (integral_Ioi_highPassSpectrum_eq ?_ ?_ ?_ ?_ ?_).symm
  · intro k hk
    exact (hasDerivAt_torusCumHighPassEnergy1D hG heven hTail1 u
      hk).differentiableAt.differentiableWithinAt
  · exact continuousOn_highPassSpectrum_torusCumHighPassEnergy1D hG heven hTail1 u
  · exact integrableOn_highPassSpectrum_torusCumHighPassEnergy1D hG heven ⟨γ, C, hγ, hC⟩ u
  · exact tendsto_torusCumHighPassEnergy1D_zero hG.integrable hnorm u
  · exact tendsto_torusCumHighPassEnergy1D_atTop hG.integrable hnorm u

/-- Energy conservation for a zero-mean periodic field $\langle u \rangle = 0$ (Section 3.3,
eqs. (21)–(22)):
$\frac{1}{2}\langle |u|^2 \rangle = \int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell$. -/
theorem periodic_highPass_energy_conservation_meanZero {G : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x) (hnorm : ∫ x : ℝ, G x = 1)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    {u : C(UnitAddTorus (Fin 1), ℂ)} (hmean : periodicMean u = 0) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      ∫ k in Set.Ioi 0, highPassSpectrum (torusCumHighPassEnergy1D G u) k := by
  simpa [hmean] using periodic_highPass_energy_conservation hG heven hnorm hTailDecay u

/-- Energy conservation for the unit 1D Gaussian kernel $G_1$ ($p = 1$, Section 3.3). -/
theorem gaussianKernel1D_one_periodic_energy_conservation (u : C(UnitAddTorus (Fin 1), ℂ)) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 +
        ∫ k in Set.Ioi 0, highPassSpectrum (torusCumHighPassEnergy1D (gaussianKernel1D 1) u) k := by
  obtain ⟨γ, C, hγ, hC⟩ := gaussianKernel1D_one_tail_decay_rpow 0
  exact periodic_highPass_energy_conservation (hasRapidDecay1D_gaussianKernel1D 1)
    (gaussianKernel1D_neg 1) (integral_gaussianKernel1D zero_lt_one)
    ⟨γ, C, by linarith, hC⟩ u

/-- Energy conservation for the 3rd-order multi-Gaussian kernel $G^{\mathrm{p3}}_\ell$ ($p = 3$,
Section 3.3). -/
theorem multiGaussianP3Kernel_periodic_energy_conservation {ℓ ℓ' c : ℝ}
    (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (u : C(UnitAddTorus (Fin 1), ℂ)) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 +
        ∫ k in Set.Ioi 0,
          highPassSpectrum (torusCumHighPassEnergy1D (multiGaussianP3Kernel ℓ ℓ' c) u) k := by
  obtain ⟨γ, C, hγ, hC⟩ := multiGaussianP3Kernel_tail_decay_rpow hℓ hℓ' 0
  exact periodic_highPass_energy_conservation (hasRapidDecay1D_multiGaussianP3Kernel ℓ ℓ' c)
    (multiGaussianP3Kernel_neg ℓ ℓ' c) (integral_multiGaussianP3Kernel hℓ hℓ')
    ⟨γ, C, by linarith, hC⟩ u

/-- Improper-integral energy conservation for the unit top-hat kernel $H_1$ ($p = 1$,
Section 3.3). -/
theorem topHatKernel_one_periodic_energy_conservation_tendsto (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Tendsto (fun p : ℝ × ℝ =>
        (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 +
          ∫ k in p.1..p.2, highPassSpectrum (torusCumHighPassEnergy1D (topHatKernel 1) u) k)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop)
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2))) := by
  have hTail : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn (topHatKernel 1)) s| ≤ C * s ^ (-γ) := by
    refine ⟨1, 2 * (1 + ∫ x : ℝ, |topHatKernel 1 x|) * 3, le_rfl, fun s hs => ?_⟩
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd_re_val : HasDerivAt (fun t => (kernelFourier1D (topHatKernel 1) t).re)
        ((Real.cos (s / 2) * (1 / 2) * (s / 2) - Real.sin (s / 2) * (1 / 2)) / (s / 2) ^ 2) s := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ (by
        filter_upwards [Ioi_mem_nhds hs_pos] with t (ht : 0 < t)
        rw [kernelFourier1D_topHatKernel_one ht.ne', Complex.ofReal_re])
      have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const 2
      exact ((Real.hasDerivAt_sin (s / 2)).comp s hhalf).div hhalf (by positivity)
    have hd_re_bound : |deriv (fun t => (kernelFourier1D (topHatKernel 1) t).re) s| ≤ 3 * s⁻¹ := by
      rw [hd_re_val.deriv, abs_div, abs_of_pos (sq_pos_of_pos (half_pos hs_pos)),
        div_le_iff₀ (sq_pos_of_pos (half_pos hs_pos)),
        show 3 * s⁻¹ * (s / 2) ^ 2 = (3 / 4) * s by field_simp [hs_pos.ne']; ring]
      have hb1 : |Real.cos (s / 2) * (1 / 2) * (s / 2)| ≤ s / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (half_pos hs_pos)]; nlinarith [Real.abs_cos_le_one (s / 2)]
      have hb2 : |Real.sin (s / 2) * (1 / 2)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [Real.abs_sin_le_one (s / 2)]
      exact (abs_sub _ _).trans (by linarith)
    rw [deriv_highPassTransferFn_eq (hasRapidDecay1D_topHatKernel 1) (topHatKernel_neg 1) s,
      Real.rpow_neg_one, abs_mul, abs_mul, abs_neg, abs_two]
    have h1 : |1 - (kernelFourier1D (topHatKernel 1) s).re| ≤ 1 + ∫ x : ℝ, |topHatKernel 1 x| := by
      calc |1 - (kernelFourier1D (topHatKernel 1) s).re|
          ≤ |(1 : ℝ)| + |(kernelFourier1D (topHatKernel 1) s).re| := abs_sub _ _
        _ ≤ 1 + ‖kernelFourier1D (topHatKernel 1) s‖ := by
            rw [abs_one]; exact add_le_add le_rfl (Complex.abs_re_le_norm _)
        _ ≤ 1 + ∫ x : ℝ, |topHatKernel 1 x| :=
            add_le_add le_rfl (norm_kernelFourier1D_le (topHatKernel 1) s)
    calc 2 * |1 - (kernelFourier1D (topHatKernel 1) s).re| *
          |deriv (fun t => (kernelFourier1D (topHatKernel 1) t).re) s|
        ≤ 2 * (1 + ∫ x : ℝ, |topHatKernel 1 x|) * (3 * s⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hd_re_bound (abs_nonneg _)
            (by positivity)
      _ = 2 * (1 + ∫ x : ℝ, |topHatKernel 1 x|) * 3 * s⁻¹ := by ring
  exact periodic_highPass_energy_conservation_tendsto (hasRapidDecay1D_topHatKernel 1)
    (topHatKernel_neg 1) isPthOrderKernel_topHatKernel_one.integral_eq_one hTail u

/-! ### Continuous Spectral High-Pass Energy Conservation (Section 3.3, eqs. 19, 21–22) -/

/-- Large-scale limit of `spectralCumHighPassEnergy G E`: as $k_\ell \to 0^+$,
$\mathcal{E}'(k_\ell) \to \int_0^\infty E(k)\,\mathrm{d}k$ (Section 3.3, eqs. (19), (22)). -/
theorem tendsto_spectralCumHighPassEnergy_zero {G E : ℝ → ℝ} (hG : Integrable G volume)
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    Tendsto (spectralCumHighPassEnergy G E) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ k in Set.Ioi (0 : ℝ), E k)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => (1 + ∫ x : ℝ, |G x|) ^ 2 * ‖E k‖) ?_ ?_ (hE_int.norm.const_mul _) ?_
  · refine Eventually.of_forall fun kℓ => ?_
    have hcont_tf : Continuous (fun k : ℝ => highPassTransferFn G (k / kℓ)) := by
      have h0 : Continuous (highPassTransferFn G) :=
        (continuous_const.sub (continuous_kernelFourier1D hG)).norm.pow 2
      exact h0.comp (continuous_id.div_const kℓ)
    exact (hE_int.bdd_mul (c := (1 + ∫ x : ℝ, |G x|) ^ 2) hcont_tf.aestronglyMeasurable
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (highPassTransferFn_nonneg _ _)]
        exact highPassTransferFn_le_sq' G _)).aestronglyMeasurable
  · refine Eventually.of_forall fun kℓ => ae_of_all _ fun k => ?_
    rw [norm_mul, Real.norm_of_nonneg (highPassTransferFn_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (highPassTransferFn_le_sq' G _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
    have harg : Tendsto (fun kℓ : ℝ => k / kℓ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hk
    have hkf : Tendsto (fun kℓ : ℝ => kernelFourier1D G (k / kℓ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (tendsto_kernelFourier1D_atTop G).comp harg
    have htf : Tendsto (fun kℓ : ℝ => highPassTransferFn G (k / kℓ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hsub : Tendsto (fun kℓ : ℝ => (1 : ℂ) - kernelFourier1D G (k / kℓ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using tendsto_const_nhds.sub hkf
      simpa [highPassTransferFn_def] using (hsub.norm.pow 2)
    simpa using htf.mul_const (E k)

/-- Small-scale limit of `spectralCumHighPassEnergy G E`: as $k_\ell \to \infty$,
$\mathcal{E}'(k_\ell) \to 0$ (Section 3.3, eqs. (19), (21)). -/
theorem tendsto_spectralCumHighPassEnergy_atTop {G E : ℝ → ℝ} (hG : Integrable G volume)
    (hnorm : ∫ x : ℝ, G x = 1) (hE_int : IntegrableOn E (Set.Ioi 0)) :
    Tendsto (spectralCumHighPassEnergy G E) atTop (nhds 0) := by
  have h_res : Tendsto (spectralCumHighPassEnergy G E) atTop
      (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => (1 + ∫ x : ℝ, |G x|) ^ 2 * ‖E k‖) ?_ ?_ (hE_int.norm.const_mul _) ?_
    · refine Eventually.of_forall fun kℓ => ?_
      have hcont_tf : Continuous (fun k : ℝ => highPassTransferFn G (k / kℓ)) := by
        have h0 : Continuous (highPassTransferFn G) := by
          rw [show highPassTransferFn G = fun s : ℝ => ‖(1 : ℂ) - kernelFourier1D G s‖ ^ 2 from
            funext (highPassTransferFn_def G)]
          exact (continuous_const.sub (continuous_kernelFourier1D hG)).norm.pow 2
        exact h0.comp (continuous_id.div_const kℓ)
      exact (hE_int.bdd_mul (c := (1 + ∫ x : ℝ, |G x|) ^ 2) hcont_tf.aestronglyMeasurable
        (ae_of_all _ fun k => by
          rw [Real.norm_of_nonneg (highPassTransferFn_nonneg _ _)]
          exact highPassTransferFn_le_sq' G _)).aestronglyMeasurable
    · refine Eventually.of_forall fun kℓ => ae_of_all _ fun k => ?_
      rw [norm_mul, Real.norm_of_nonneg (highPassTransferFn_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (highPassTransferFn_le_sq' G _) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
      have harg : Tendsto (fun kℓ : ℝ => k / kℓ) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hcont : Continuous (highPassTransferFn G) := by
        rw [show highPassTransferFn G = fun s : ℝ => ‖(1 : ℂ) - kernelFourier1D G s‖ ^ 2 from
          funext (highPassTransferFn_def G)]
        exact (continuous_const.sub (continuous_kernelFourier1D hG)).norm.pow 2
      have htf : Tendsto (fun kℓ : ℝ => highPassTransferFn G (k / kℓ))
          atTop (nhds (highPassTransferFn G 0)) :=
        (hcont.continuousAt.tendsto).comp harg
      have h0 : highPassTransferFn G 0 = 0 := by
        simp [highPassTransferFn_def, kernelFourier1D_zero, hnorm]
      rw [h0] at htf
      simpa using htf.mul_const (E k)
  simpa using h_res

/-- Continuity of `spectralHighPassSpectrum G E` on $(0, \infty)$ under $O(s^{-1})$
transfer-derivative tail decay. -/
theorem continuousOn_spectralHighPassSpectrum {G E : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    ContinuousOn (spectralHighPassSpectrum G E) (Set.Ioi 0) := by
  obtain ⟨M, _, hM⟩ := abs_mul_deriv_highPassTransferFn_le hG heven hTailDecay
  have hcont_deriv : Continuous (deriv (highPassTransferFn G)) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_highPassTransferFn hG heven).continuous_iteratedDeriv 1
      (WithTop.coe_le_coe.mpr le_top)
  intro kℓ (hkℓ : 0 < kℓ)
  have h_int_tendsto : ContinuousAt (fun κ : ℝ =>
      ∫ k in Set.Ioi (0 : ℝ), deriv (fun u => highPassTransferFn G (k / u)) κ * E k) kℓ := by
    refine continuousAt_of_dominated (bound := fun k => (2 * M / kℓ) * ‖E k‖) ?_ ?_
      (hE_int.norm.const_mul _) ?_
    · filter_upwards [Ioi_mem_nhds hkℓ] with κ (hκ : 0 < κ)
      exact ((((hcont_deriv.comp (continuous_id.div_const κ)).mul
        (continuous_id.neg.div_const (κ ^ 2))).aestronglyMeasurable).mul
        hE_int.aestronglyMeasurable).congr (ae_of_all _ fun k => by
          dsimp; rw [(hasDerivAt_highPassTransferFn_div' hG heven k hκ.ne').deriv])
    · filter_upwards [Ioo_mem_nhds (half_lt_self hkℓ) (lt_two_mul_self hkℓ)] with κ hκ
      refine ae_of_all _ fun k => ?_
      have hκ_pos : 0 < κ := lt_trans (half_pos hkℓ) hκ.1
      rw [(hasDerivAt_highPassTransferFn_div' hG heven k hκ_pos.ne').deriv, norm_mul,
        Real.norm_eq_abs, show deriv (highPassTransferFn G) (k / κ) * (-k / κ ^ 2) =
          -(κ⁻¹ * ((k / κ) * deriv (highPassTransferFn G) (k / κ))) by field_simp [hκ_pos.ne'],
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
      have hinv : κ⁻¹ ≤ 2 / kℓ := by
        rw [← one_div, div_le_div_iff₀ hκ_pos hkℓ]; linarith [hκ.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hinv (hM _) (abs_nonneg _)
        (by positivity)) (norm_nonneg _)).trans_eq (by ring)
    · refine ae_of_all _ fun k => ?_
      have heq : (fun κ : ℝ => deriv (fun u => highPassTransferFn G (k / u)) κ * E k) =ᶠ[nhds kℓ]
          (fun κ : ℝ => deriv (highPassTransferFn G) (k / κ) * (-k / κ ^ 2) * E k) := by
        filter_upwards [Ioi_mem_nhds hkℓ] with κ (hκ : 0 < κ)
        rw [(hasDerivAt_highPassTransferFn_div' hG heven k hκ.ne').deriv]
      refine ContinuousAt.congr ?_ heq.symm
      exact (((hcont_deriv.continuousAt.comp
        (continuousAt_const.div continuousAt_id hkℓ.ne')).mul
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hkℓ.ne'))).mul
        continuousAt_const)
  exact h_int_tendsto.neg.continuousWithinAt

/-- Improper-integral spectral energy conservation under $O(s^{-1})$ transfer-derivative tail decay
(Section 3.3, eqs. (19), (21)–(22)). -/
theorem tendsto_integral_spectralHighPassSpectrum {G E : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x) (hnorm : ∫ x : ℝ, G x = 1)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    Tendsto (fun p : ℝ × ℝ =>
        ∫ k in p.1..p.2, highPassSpectrum (spectralCumHighPassEnergy G E) k)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ atTop)
      (nhds (∫ k in Set.Ioi (0 : ℝ), E k)) := by
  refine tendsto_integral_highPassSpectrum
    (fun k hk =>
      (hasDerivAt_spectralCumHighPassEnergy hk hG heven
        hTailDecay hE_int).differentiableAt.differentiableWithinAt)
    ((continuousOn_spectralHighPassSpectrum hG heven hTailDecay hE_int).congr fun k hk =>
      highPassSpectrum_spectralCumHighPassEnergy hk hG heven hTailDecay hE_int)
    (tendsto_spectralCumHighPassEnergy_zero hG.integrable hE_int)
    (tendsto_spectralCumHighPassEnergy_atTop hG.integrable hnorm hE_int)

/-- Global Bochner integrability of `spectralHighPassSpectrum G E` on $(0, \infty)$ under
$O(s^{-\gamma})$ ($\gamma > 1$) transfer-derivative tail decay. -/
theorem integrableOn_spectralHighPassSpectrum {G E : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    IntegrableOn (spectralHighPassSpectrum G E) (Set.Ioi 0) := by
  obtain ⟨γ, C, hγ, hC⟩ := hTailDecay
  have hTail1 : ∃ (γ' C' : ℝ), 1 ≤ γ' ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C' * s ^ (-γ') := ⟨γ, C, hγ.le, hC⟩
  have hcont := continuousOn_spectralHighPassSpectrum hG heven hTail1 hE_int
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  let I_tot : ℝ := ∫ s in Set.Ioi (0 : ℝ), |deriv (highPassTransferFn G) s|
  refine hasFiniteIntegral_Ioi_of_uniform_Ioc hcont
    (C_top := ENNReal.ofReal I_tot * ∫⁻ k in Set.Ioi (0 : ℝ), ‖E k‖ₑ)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_int.hasFiniteIntegral) fun n => ?_
  let S_n : Set ℝ := Set.Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)
  have hS_sub : S_n ⊆ Set.Ioi (0 : ℝ) := fun κ hκ => lt_trans (by positivity) hκ.1
  have ha_nn : (1 / (n + 1 : ℝ)) ≤ n + 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcont_d : Continuous (deriv (highPassTransferFn G)) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_highPassTransferFn hG heven).continuous_iteratedDeriv 1
      (WithTop.coe_le_coe.mpr le_top)
  let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |deriv (fun τ => highPassTransferFn G (p.2 / τ)) p.1| * ‖E p.2‖ₑ
  have hK_meas : AEMeasurable K ((volume.restrict S_n).prod (volume.restrict (Set.Ioi 0))) := by
    have h1_ae : AEMeasurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal |deriv (fun τ => highPassTransferFn G (p.2 / τ)) p.1|)
        ((volume.restrict S_n).prod (volume.restrict (Set.Ioi 0))) := by
      have h_cont_prod : ContinuousOn (fun p : ℝ × ℝ =>
          |deriv (highPassTransferFn G) (p.2 / p.1)| * (|p.2| / p.1 ^ 2))
          (S_n ×ˢ Set.Ioi 0) := by
        refine ((hcont_d.comp_continuousOn (continuousOn_snd.div continuousOn_fst
          fun p (hp : p ∈ S_n ×ˢ Set.Ioi 0) => (hS_sub hp.1).ne')).abs).mul ?_
        exact (continuousOn_snd.abs).div (continuousOn_fst.pow 2)
          fun p (hp : p ∈ S_n ×ˢ Set.Ioi 0) => pow_ne_zero 2 (hS_sub hp.1).ne'
      have h_ae : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal
          (|deriv (highPassTransferFn G) (p.2 / p.1)| * (|p.2| / p.1 ^ 2)))
          ((volume.prod volume).restrict (S_n ×ˢ Set.Ioi 0)) :=
        (ENNReal.continuous_ofReal.comp_continuousOn h_cont_prod).aemeasurable
          (measurableSet_Ioc.prod measurableSet_Ioi)
      have h_ae' : AEMeasurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal |deriv (fun τ => highPassTransferFn G (p.2 / τ)) p.1|)
          ((volume.prod volume).restrict (S_n ×ˢ Set.Ioi 0)) := by
        refine h_ae.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
        rw [abs_deriv_highPassTransferFn_div_eq hG heven p.2 (hS_sub hp.1),
          abs_of_pos (hp.2 : 0 < p.2)]
      rwa [← Measure.prod_restrict] at h_ae'
    exact h1_ae.mul (hE_int.aestronglyMeasurable.eNorm.comp_snd)
  have h_pt : ∀ κ ∈ S_n, ‖spectralHighPassSpectrum G E κ‖ₑ ≤
      ∫⁻ k in Set.Ioi (0 : ℝ), K (κ, k) := by
    intro κ hκ
    rw [spectralHighPassSpectrum_def, eNorm_neg]
    calc ‖∫ k in Set.Ioi (0 : ℝ), deriv (fun τ => highPassTransferFn G (k / τ)) κ * E k‖ₑ
        ≤ ∫⁻ k in Set.Ioi (0 : ℝ), ‖deriv (fun τ => highPassTransferFn G (k / τ)) κ * E k‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ k in Set.Ioi (0 : ℝ), K (κ, k) := by
          refine lintegral_congr_ae (ae_of_all _ fun k => ?_)
          dsimp only [K]
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
  have hK_meas' : AEMeasurable K ((volume.prod volume).restrict (S_n ×ˢ Set.Ioi 0)) := by
    rwa [← Measure.prod_restrict]
  calc ∫⁻ κ in S_n, ‖spectralHighPassSpectrum G E κ‖ₑ
      ≤ ∫⁻ κ in S_n, ∫⁻ k in Set.Ioi (0 : ℝ), K (κ, k) :=
        setLIntegral_mono' measurableSet_Ioc h_pt
    _ = ∫⁻ p in S_n ×ˢ Set.Ioi (0 : ℝ), K p ∂(volume.prod volume) :=
        (setLIntegral_prod K hK_meas').symm
    _ = ∫⁻ k in Set.Ioi (0 : ℝ), ∫⁻ κ in S_n, K (κ, k) :=
        setLIntegral_prod_symm K hK_meas'
    _ ≤ ∫⁻ k in Set.Ioi (0 : ℝ), ENNReal.ofReal I_tot * ‖E k‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioi fun k _ => ?_
        dsimp only [K]
        have hk_ae : AEMeasurable (fun κ => ENNReal.ofReal
            |deriv (fun τ => highPassTransferFn G (k / τ)) κ|) (volume.restrict S_n) := by
          have h_cont_k : ContinuousOn (fun κ =>
              |deriv (fun τ => highPassTransferFn G (k / τ)) κ|) S_n := by
            refine ContinuousOn.congr (f := fun κ : ℝ =>
                |deriv (highPassTransferFn G) (k / κ) * (-k / κ ^ 2)|) ?_ ?_
            · exact ((hcont_d.comp_continuousOn
                ((continuousOn_const (c := k)).div continuousOn_id
                  fun κ (hκ : κ ∈ S_n) => (hS_sub hκ).ne')).mul
                ((continuousOn_const (c := -k)).div (continuousOn_id.pow 2)
                  fun κ (hκ : κ ∈ S_n) => pow_ne_zero 2 (hS_sub hκ).ne')).abs
            · intro κ hκ
              dsimp only
              rw [(hasDerivAt_highPassTransferFn_div' hG heven k (hS_sub hκ).ne').deriv]
          exact (ENNReal.continuous_ofReal.comp_continuousOn h_cont_k).aemeasurable
            measurableSet_Ioc
        rw [lintegral_mul_const'' _ hk_ae]
        gcongr
        exact setLIntegral_abs_deriv_highPassTransferFn_div_le hG heven ⟨γ, C, hγ, hC⟩ k
          (by positivity) ha_nn
    _ = ENNReal.ofReal I_tot * ∫⁻ k in Set.Ioi (0 : ℝ), ‖E k‖ₑ :=
        lintegral_const_mul'' _ hE_int.aestronglyMeasurable.eNorm

/-- **Continuous spectral energy conservation** (Section 3.3, eqs. (19), (21)–(22)):
for any even rapidly-decaying normalized kernel $G$ whose transfer-function derivative decays as
$O(s^{-\gamma})$ ($\gamma > 1$) and any $E \in L^1(0, \infty)$,
$$\int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell = \int_0^\infty E(k)\,\mathrm{d}k$$
for $\overline{E}'(k_\ell) = -\frac{\mathrm{d}}{\mathrm{d}k_\ell}\mathcal{E}'(k_\ell)$ with
$\mathcal{E}' = \text{spectralCumHighPassEnergy } G\, E$. -/
theorem spectral_highPass_energy_conservation {G E : ℝ → ℝ}
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x) (hnorm : ∫ x : ℝ, G x = 1)
    (hTailDecay : ∃ (γ C : ℝ), 1 < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    ∫ k in Set.Ioi 0, highPassSpectrum (spectralCumHighPassEnergy G E) k =
      ∫ k in Set.Ioi 0, E k := by
  obtain ⟨γ, C, hγ, hC⟩ := hTailDecay
  have hTail1 : ∃ (γ' C' : ℝ), 1 ≤ γ' ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C' * s ^ (-γ') := ⟨γ, C, hγ.le, hC⟩
  have h_eq : Set.EqOn (highPassSpectrum (spectralCumHighPassEnergy G E))
      (spectralHighPassSpectrum G E) (Set.Ioi 0) := fun k hk =>
    highPassSpectrum_spectralCumHighPassEnergy hk hG heven hTail1 hE_int
  have hint_hps : IntegrableOn (highPassSpectrum (spectralCumHighPassEnergy G E)) (Set.Ioi 0) :=
    (integrableOn_spectralHighPassSpectrum hG heven ⟨γ, C, hγ, hC⟩ hE_int).congr_fun
      (fun k hk => (h_eq hk).symm) measurableSet_Ioi
  exact integral_Ioi_highPassSpectrum_eq
    (fun k hk =>
      (hasDerivAt_spectralCumHighPassEnergy hk hG heven
        hTail1 hE_int).differentiableAt.differentiableWithinAt)
    ((continuousOn_spectralHighPassSpectrum hG heven hTail1 hE_int).congr h_eq)
    hint_hps
    (tendsto_spectralCumHighPassEnergy_zero hG.integrable hE_int)
    (tendsto_spectralCumHighPassEnergy_atTop hG.integrable hnorm hE_int)

/-- Joint non-vacuity witness for `highPassSpectrum (spectralCumHighPassEnergy G E)`: for
$G^{\mathrm{p3}}_1$ ($p = 3$, $c = 1.1$, $\ell/\ell' = 2$) and the Kolmogorov spectrum
$E(k) = \mathbf{1}_{k \le 1} + k^{-5/3}\mathbf{1}_{k > 1}$, the cumulative high-pass energy
spectrum simultaneously captures the $k_\ell^{-5/3}$ inertial scaling (with strictly positive
constant) and satisfies exact total energy conservation
$\int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell = \int_0^\infty E(k)\,\mathrm{d}k$. -/
theorem multiGaussianP3Kernel_cumEnergy_kolmogorov_inhabited :
    let G := multiGaussianP3Kernel 1 (1 / 2) (11 / 10)
    let E : ℝ → ℝ := fun k => if k ≤ 1 then 1 else k ^ (-(5 / 3 : ℝ))
    (0 < ∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - (5 / 3 : ℝ))) ∧
    Tendsto (fun kℓ => kℓ ^ (5 / 3 : ℝ) * highPassSpectrum (spectralCumHighPassEnergy G E) kℓ)
      atTop
      (nhds (∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - (5 / 3 : ℝ)))) ∧
    ∫ k in Set.Ioi (0 : ℝ), highPassSpectrum (spectralCumHighPassEnergy G E) k =
      ∫ k in Set.Ioi (0 : ℝ), E k := by
  intro G E
  have hGp3 : IsPthOrderKernel G 3 :=
    isPthOrderKernel_multiGaussianP3Kernel_paper_params zero_lt_one
  obtain ⟨γ, C, hγ, hC⟩ := multiGaussianP3Kernel_tail_decay_rpow zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) 0
  have hE_loc : IntegrableOn E (Set.Ioc 0 1) :=
    ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun k hk => by simp [E, hk.2]) measurableSet_Ioc
  have hE_tail : ∀ k ∈ Set.Ioi (1 : ℝ), E k = 1 * k ^ (-(5 / 3 : ℝ)) := fun k hk => by
    simp [E, not_le.mpr hk]
  have hE_int : IntegrableOn E (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hE_loc.union
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 3 : ℝ) < -1) zero_lt_one).congr_fun
        (fun k hk => ((hE_tail k hk).trans (one_mul _)).symm) measurableSet_Ioi)
  refine ⟨?_, ?_, ?_⟩
  · simpa using highPassSpectrum_scaling_shallow_const_pos hGp3 zero_lt_one
      (by norm_num) (by norm_num) ⟨γ, C, by linarith, hC⟩
  · simpa using highPassSpectrum_cumEnergy_scaling_shallow hGp3
      ⟨γ, C, by linarith, by linarith, hC⟩ zero_lt_one (by norm_num) (by norm_num) hE_loc hE_tail
  · exact spectral_highPass_energy_conservation
      (hasRapidDecay1D_multiGaussianP3Kernel 1 (1 / 2) (11 / 10))
      (multiGaussianP3Kernel_neg 1 (1 / 2) (11 / 10))
      (integral_multiGaussianP3Kernel zero_lt_one (by norm_num))
      ⟨γ, C, by linarith, hC⟩ hE_int

end EnergyConservation

end Papers.arxiv_2412_11891
