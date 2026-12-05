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
public import Papers.arxiv_2412_11891.Defs

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Conservation, Spatial Increments, and Structure Functions

Formalizes energy conservation for the sequential high-pass filtering spectrum, the
representation of the high-pass filtered field as a local spatial average of increments, the
energy-autocorrelation-structure-function identity, the periodic Wiener--Khinchin / Parseval
expansion for the second-order structure function, and the small-scale and large-scale
asymptotic scaling regimes of the continuous Wiener--Khinchin second-order structure function.

## Main declarations

- `Papers.arxiv_2412_11891.integral_highPassSpectrum_Icc`,
  `Papers.arxiv_2412_11891.tendsto_integral_highPassSpectrum`, and
  `Papers.arxiv_2412_11891.integral_Ioi_highPassSpectrum_eq`: finite-band and improper-integral
  energy conservation for $\overline{E}'(k_\ell) = -\frac{d}{dk_\ell}\mathcal{E}'(k_\ell)$.
- `Papers.arxiv_2412_11891.half_periodicMean_normSq_decomp` and
  `Papers.arxiv_2412_11891.periodic_highPass_energy_conservation`: orthogonal mean/fluctuation
  decomposition and energy conservation $\frac{1}{2}\langle |u|^2 \rangle =
  \frac{1}{2}|\langle u \rangle|^2 + \int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell$.
- `Papers.arxiv_2412_11891.fieldIncrement` and
  `Papers.arxiv_2412_11891.highPassFilter_eq_neg_integral_increment`: exact representation
  $u'_\ell(\mathbf{x}) =
  -\int G_\ell(-\mathbf{r})\,\delta u(\mathbf{x};\mathbf{r})\,\mathrm{d}^n\mathbf{r}$.
- `Papers.arxiv_2412_11891.structureFunction2`, `Papers.arxiv_2412_11891.autocorrelation`,
  and `Papers.arxiv_2412_11891.structureFunction2_add_two_re_autocorrelation`: sum of
  second-order structure function and autocorrelation yielding total energy.
- `Papers.arxiv_2412_11891.hasSum_structureFunction2_mFourierCoeff`: periodic
  Wiener--Khinchin / Parseval expansion of $S_2(\mathbf{r})$.
- `Papers.arxiv_2412_11891.spectralStructureFunction2`,
  `Papers.arxiv_2412_11891.spectralStructureFunction2_scaling_inertial`,
  `Papers.arxiv_2412_11891.spectralStructureFunction2_scaling_steep`, and
  `Papers.arxiv_2412_11891.spectralStructureFunction2_saturation_shallow`: inertial-range
  $r^{\alpha-1}$ scaling ($1 < \alpha < 3$), steep-spectrum $r^2$ saturation ($\alpha > 3$), and
  large-scale saturation ($\alpha < 1$) of $S_2(r)$.

## Source correspondence

- `ex_article.tex`, Section 1.2 Footnote 1, Section 3.3
  equations (21)–(22),
  Section 5 equations (23)–(24), and
  Section 6 equation (25).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped FourierTransform ComplexConjugate ENNReal

namespace Papers.arxiv_2412_11891

/-- Normalized Haar probability measure on the unit circle `ℝ / ℤ`, matching
`Defs.lean` and `UnitAddTorus.hasSum_sq_mFourierCoeff`. -/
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

/-! ### Energy Conservation of the High-Pass Filtering Spectrum (Section 3.3, eqs. 19–20) -/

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

/-- **Energy conservation of the high-pass filtering spectrum** (Section 3.3, eqs. (21)–(22),
, ): when the large-scale
limit $\lim_{k_\ell \to 0^+} \mathcal{E}'(k_\ell) =
\frac{1}{2}\langle |u - \langle u \rangle|^2 \rangle$ holds,
$$\frac{1}{2}\langle |u|^2 \rangle = \frac{1}{2}|\langle u \rangle|^2 +
\int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell.$$ -/
theorem periodic_highPass_energy_conservation {n : ℕ} {u : UnitAddTorus (Fin n) → ℂ}
    (hu : MemLp u 2 volume) {E_cum' : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ E_cum' (Set.Ioi 0))
    (hcont : ContinuousOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (hint : IntegrableOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (h0 : Tendsto E_cum' (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x - periodicMean u‖ ^ 2))))
    (hinf : Tendsto E_cum' atTop (nhds 0)) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      (1 / 2 : ℝ) * ‖periodicMean u‖ ^ 2 + ∫ k in Set.Ioi 0, highPassSpectrum E_cum' k := by
  rw [half_periodicMean_normSq_decomp hu,
    integral_Ioi_highPassSpectrum_eq hdiff hcont hint h0 hinf]

/-- Energy conservation for a zero-mean periodic field $\langle u \rangle = 0$ (Section 3.3,
eqs. (21)–(22)):
$\frac{1}{2}\langle |u|^2 \rangle = \int_0^\infty \overline{E}'(k_\ell)\,\mathrm{d}k_\ell$. -/
theorem periodic_highPass_energy_conservation_meanZero {n : ℕ} {u : UnitAddTorus (Fin n) → ℂ}
    (hu : MemLp u 2 volume) (hmean : periodicMean u = 0) {E_cum' : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ E_cum' (Set.Ioi 0))
    (hcont : ContinuousOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (hint : IntegrableOn (highPassSpectrum E_cum') (Set.Ioi 0))
    (h0 : Tendsto E_cum' (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2))))
    (hinf : Tendsto E_cum' atTop (nhds 0)) :
    (1 / 2 : ℝ) * periodicMean (fun x => ‖u x‖ ^ 2) =
      ∫ k in Set.Ioi 0, highPassSpectrum E_cum' k := by
  have h0' : Tendsto E_cum' (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * periodicMean (fun x => ‖u x - periodicMean u‖ ^ 2))) := by
    simpa [hmean] using h0
  have hcons := periodic_highPass_energy_conservation hu hdiff hcont hint h0' hinf
  simpa [hmean] using hcons

end EnergyConservation

/-! ### High-Pass Filtered Field as Local Average of Increments (Section 5 eq. 22, Section 6 eq. 23)
-/

section HighPassIncrements

/-- Spatial increment $\delta u(\mathbf{x};\mathbf{r}) = u(\mathbf{x} + \mathbf{r}) - u(\mathbf{x})$
of separation $\mathbf{r}$ (Section 5, eq. (24), ). -/
def fieldIncrement {G E : Type*} [Add G] [Sub E] (u : G → E) (x r : G) : E :=
  u (x + r) - u x

theorem fieldIncrement_def {G E : Type*} [Add G] [Sub E] (u : G → E) (x r : G) :
    fieldIncrement u x r = u (x + r) - u x :=
  rfl

@[simp]
theorem fieldIncrement_apply {G E : Type*} [Add G] [Sub E] (u : G → E) (x r : G) :
    fieldIncrement u x r = u (x + r) - u x :=
  rfl

private theorem integrable_dilatedKernel {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsNormalizedEvenKernel G) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (dilatedKernel G ℓ) volume := by
  have hsmul : Integrable (fun r : Fin n → ℝ => G (ℓ⁻¹ • r)) volume :=
    hG.integrable.comp_smul (inv_ne_zero hℓ.ne')
  rw [show dilatedKernel G ℓ = fun r => ℓ ^ (-(n : ℝ)) * G (ℓ⁻¹ • r) from rfl]
  exact hsmul.const_mul (ℓ ^ (-(n : ℝ)))

/-- **High-pass filtered field as local spatial average of increments** (Section 6, eq. (25),
): for any normalized symmetric parent kernel $G$ and scale
$\ell > 0$,
$$u'_\ell(\mathbf{x}) = u(\mathbf{x}) - \overline{u}_\ell(\mathbf{x}) =
-\int_{\mathbb{R}^n} G_\ell(-\mathbf{r})\,\delta u(\mathbf{x};\mathbf{r})\,\mathrm{d}^n\mathbf{r}.$$
-/
theorem highPassFilter_eq_neg_integral_increment {n : ℕ}
    {G : (Fin n → ℝ) → ℝ} (hG : IsNormalizedEvenKernel G)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : Integrable (fun r => dilatedKernel G ℓ (x - r) * u r)) :
    highPassFilter G ℓ u x =
      -∫ r : Fin n → ℝ, dilatedKernel G ℓ (-r) * fieldIncrement u x r := by
  have h1_eq : (fun r : Fin n → ℝ => dilatedKernel G ℓ (-r) * u (x + r)) =
      (fun y : Fin n → ℝ => dilatedKernel G ℓ (x - y) * u y) ∘ (fun r => x + r) := by
    ext r
    simp
  have h1_int : Integrable (fun r : Fin n → ℝ => dilatedKernel G ℓ (-r) * u (x + r)) volume := by
    rw [h1_eq]
    exact hu.comp_add_left x
  have h1_val : ∫ r : Fin n → ℝ, dilatedKernel G ℓ (-r) * u (x + r) = lowPassFilter G ℓ u x := by
    simpa [lowPassFilter_def] using
      integral_add_left_eq_self (fun y : Fin n → ℝ => dilatedKernel G ℓ (x - y) * u y) x
  have h2_int : Integrable (fun r : Fin n → ℝ => dilatedKernel G ℓ (-r) * u x) volume :=
    ((integrable_dilatedKernel hG hℓ).comp_neg).mul_const (u x)
  have h2_val : ∫ r : Fin n → ℝ, dilatedKernel G ℓ (-r) * u x = u x := by
    rw [integral_mul_const, integral_neg_eq_self, integral_dilatedKernel hG hℓ, one_mul]
  have hdiff_eq : (fun r : Fin n → ℝ => dilatedKernel G ℓ (-r) * fieldIncrement u x r) =
      (fun r => dilatedKernel G ℓ (-r) * u (x + r) - dilatedKernel G ℓ (-r) * u x) := by
    ext r
    simp [fieldIncrement, mul_sub]
  rw [hdiff_eq, integral_sub h1_int h2_int, h1_val, h2_val, highPassFilter_apply]
  ring

/-- Symmetric form of `highPassFilter_eq_neg_integral_increment` using $G_\ell(-\mathbf{r}) =
G_\ell(\mathbf{r})$:
$$u'_\ell(\mathbf{x}) =
-\int_{\mathbb{R}^n} G_\ell(\mathbf{r})\,\delta u(\mathbf{x};\mathbf{r})\,\mathrm{d}^n\mathbf{r}.$$
-/
theorem highPassFilter_eq_neg_integral_increment_symm {n : ℕ}
    {G : (Fin n → ℝ) → ℝ} (hG : IsNormalizedEvenKernel G)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : Integrable (fun r => dilatedKernel G ℓ (x - r) * u r)) :
    highPassFilter G ℓ u x =
      -∫ r : Fin n → ℝ, dilatedKernel G ℓ r * fieldIncrement u x r := by
  rw [highPassFilter_eq_neg_integral_increment hG hℓ hu]
  simp_rw [dilatedKernel_neg hG ℓ]

/-- One-dimensional high-pass filtered field as local average of spatial increments
(Section 6, eq. (25)):
$$u'_\ell(x) = -\int_{-\infty}^\infty G_\ell(-r)\,\delta u(x;r)\,\mathrm{d}r.$$ -/
theorem highPassFilter1D_eq_neg_integral_increment
    {G : ℝ → ℝ} (hG_int : Integrable G volume) (hG_norm : ∫ r : ℝ, G r = 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {x : ℝ}
    (hu : Integrable (fun r => dilatedKernel1D G ℓ (x - r) * u r)) :
    highPassFilter1D G ℓ u x =
      -∫ r : ℝ, dilatedKernel1D G ℓ (-r) * fieldIncrement u x r := by
  have hdil_int : Integrable (dilatedKernel1D G ℓ) volume := by
    have hdiv : Integrable (fun r : ℝ => G (r / ℓ)) volume :=
      hG_int.comp_div hℓ.ne'
    rw [show dilatedKernel1D G ℓ = fun r => ℓ⁻¹ * G (r / ℓ) from rfl]
    exact hdiv.const_mul ℓ⁻¹
  have h1_eq : (fun r : ℝ => dilatedKernel1D G ℓ (-r) * u (x + r)) =
      (fun y : ℝ => dilatedKernel1D G ℓ (x - y) * u y) ∘ (fun r => x + r) := by
    ext r
    simp
  have h1_int : Integrable (fun r : ℝ => dilatedKernel1D G ℓ (-r) * u (x + r)) volume := by
    rw [h1_eq]
    exact hu.comp_add_left x
  have h1_val : ∫ r : ℝ, dilatedKernel1D G ℓ (-r) * u (x + r) = lowPassFilter1D G ℓ u x := by
    simpa [lowPassFilter1D_def] using
      integral_add_left_eq_self (fun y : ℝ => dilatedKernel1D G ℓ (x - y) * u y) x
  have h2_int : Integrable (fun r : ℝ => dilatedKernel1D G ℓ (-r) * u x) volume :=
    (hdil_int.comp_neg).mul_const (u x)
  have h2_val : ∫ r : ℝ, dilatedKernel1D G ℓ (-r) * u x = u x := by
    rw [integral_mul_const, integral_neg_eq_self, integral_dilatedKernel1D hG_norm hℓ, one_mul]
  have hdiff_eq : (fun r : ℝ => dilatedKernel1D G ℓ (-r) * fieldIncrement u x r) =
      (fun r => dilatedKernel1D G ℓ (-r) * u (x + r) - dilatedKernel1D G ℓ (-r) * u x) := by
    ext r
    simp [fieldIncrement, mul_sub]
  rw [hdiff_eq, integral_sub h1_int h2_int, h1_val, h2_val, highPassFilter1D_apply]
  ring

/-- Symmetric one-dimensional version of `highPassFilter1D_eq_neg_integral_increment` when
$G(-r) = G(r)$. -/
theorem highPassFilter1D_eq_neg_integral_increment_symm
    {G : ℝ → ℝ} (hG_int : Integrable G volume) (hG_norm : ∫ r : ℝ, G r = 1)
    (hG_even : ∀ r, G (-r) = G r)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {x : ℝ}
    (hu : Integrable (fun r => dilatedKernel1D G ℓ (x - r) * u r)) :
    highPassFilter1D G ℓ u x =
      -∫ r : ℝ, dilatedKernel1D G ℓ r * fieldIncrement u x r := by
  rw [highPassFilter1D_eq_neg_integral_increment hG_int hG_norm hℓ hu]
  have hdil_even : ∀ r, dilatedKernel1D G ℓ (-r) = dilatedKernel1D G ℓ r := by
    intro r
    simp only [dilatedKernel1D_def, neg_div, hG_even]
  simp_rw [hdil_even]

end HighPassIncrements

/-! ### 2nd-Order Structure Function, Autocorrelation, and Wiener–Khinchin Scaling -/

section StructureFunctions

/-- Second-order structure function
$S_2(\mathbf{r}) = \langle |\delta u(\mathbf{x};\mathbf{r})|^2 \rangle$ on the $n$-dimensional
periodic torus `UnitAddTorus (Fin n)` (Section 5, eq. (23), ). -/
noncomputable def structureFunction2 {n : ℕ} (u : UnitAddTorus (Fin n) → ℂ)
    (r : UnitAddTorus (Fin n)) : ℝ :=
  periodicMean (fun x => ‖fieldIncrement u x r‖ ^ 2)

theorem structureFunction2_def {n : ℕ} (u : UnitAddTorus (Fin n) → ℂ)
    (r : UnitAddTorus (Fin n)) :
    structureFunction2 u r = periodicMean (fun x => ‖fieldIncrement u x r‖ ^ 2) :=
  rfl

theorem structureFunction2_nonneg {n : ℕ} (u : UnitAddTorus (Fin n) → ℂ)
    (r : UnitAddTorus (Fin n)) :
    0 ≤ structureFunction2 u r := by
  rw [structureFunction2_def, periodicMean_eq_integral]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Spatial autocorrelation
$R(\mathbf{r}) = \langle u(\mathbf{x} + \mathbf{r})\,\overline{u(\mathbf{x})} \rangle$ on the
$n$-dimensional periodic torus `UnitAddTorus (Fin n)` (Section 1.2, Footnote 1). -/
noncomputable def autocorrelation {n : ℕ} (u : UnitAddTorus (Fin n) → ℂ)
    (r : UnitAddTorus (Fin n)) : ℂ :=
  periodicMean (fun x => u (x + r) * starRingEnd ℂ (u x))

theorem autocorrelation_def {n : ℕ} (u : UnitAddTorus (Fin n) → ℂ)
    (r : UnitAddTorus (Fin n)) :
    autocorrelation u r = periodicMean (fun x => u (x + r) * starRingEnd ℂ (u x)) :=
  rfl

/-- **Structure Function + Autocorrelation Total Energy Identity** (Section 1.2, Footnote 1):
for any square-integrable field $u \in L^2(\mathbb{T}^n)$ and separation
$\mathbf{r} \in \mathbb{T}^n$,
$$S_2(\mathbf{r}) + 2\,\mathrm{Re}\,
\langle u(\mathbf{x}+\mathbf{r})\,\overline{u(\mathbf{x})}\rangle
= 2\,\langle |u|^2 \rangle.$$ -/
theorem structureFunction2_add_two_re_autocorrelation {n : ℕ}
    {u : UnitAddTorus (Fin n) → ℂ} (hu : MemLp u 2 volume)
    (r : UnitAddTorus (Fin n)) :
    structureFunction2 u r + 2 * (autocorrelation u r).re =
      2 * periodicMean (fun x => ‖u x‖ ^ 2) := by
  have hr_mp : MeasurePreserving (fun x : UnitAddTorus (Fin n) => x + r) volume volume :=
    measurePreserving_add_right volume r
  have hu_shift : MemLp (fun x => u (x + r)) 2 volume := hu.comp_measurePreserving hr_mp
  have hu_conj : MemLp (fun x => starRingEnd ℂ (u x)) 2 volume := hu.star
  have hu_sq : Integrable (fun x => ‖u x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hu.integrable_norm_rpow (by norm_num) (by norm_num)
  have hu_shift_sq : Integrable (fun x => ‖u (x + r)‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hu_shift.integrable_norm_rpow (by norm_num) (by norm_num)
  have hprod_int : Integrable (fun x => u (x + r) * starRingEnd ℂ (u x)) volume :=
    hu_shift.integrable_mul hu_conj
  have hre_int : Integrable (fun x => (u (x + r) * starRingEnd ℂ (u x)).re) volume :=
    hprod_int.re
  have hre_val : ∫ x : UnitAddTorus (Fin n), (u (x + r) * starRingEnd ℂ (u x)).re =
      (autocorrelation u r).re := by
    have hre := Complex.reCLM.integral_comp_comm hprod_int
    simp only [Complex.reCLM_apply] at hre
    rw [hre, autocorrelation_def, periodicMean_eq_integral]
  have hshift_val : ∫ x : UnitAddTorus (Fin n), ‖u (x + r)‖ ^ 2 =
      ∫ x : UnitAddTorus (Fin n), ‖u x‖ ^ 2 :=
    integral_add_right_eq_self (fun x : UnitAddTorus (Fin n) => ‖u x‖ ^ 2) r
  have hpt : ∀ x : UnitAddTorus (Fin n),
      ‖fieldIncrement u x r‖ ^ 2 =
        ‖u (x + r)‖ ^ 2 - 2 * (u (x + r) * starRingEnd ℂ (u x)).re + ‖u x‖ ^ 2 := by
    intro x
    simp only [fieldIncrement_apply]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    ring
  rw [structureFunction2_def, periodicMean_eq_integral]
  simp_rw [hpt]
  rw [integral_add (f := fun x => ‖u (x + r)‖ ^ 2 - 2 * (u (x + r) * starRingEnd ℂ (u x)).re)
      (g := fun x => ‖u x‖ ^ 2) (hu_shift_sq.sub (hre_int.const_mul 2)) hu_sq,
    integral_sub hu_shift_sq (hre_int.const_mul 2), integral_const_mul,
    hshift_val, hre_val, periodicMean_eq_integral]
  ring

private lemma mFourier_sub_right {n : ℕ} (kvec : Fin n → ℤ) (y r : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier (-kvec) (y - r) =
      UnitAddTorus.mFourier kvec r * UnitAddTorus.mFourier (-kvec) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, Pi.sub_apply,
    ← Finset.prod_mul_distrib, fourier_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have harg : (-kvec i) • (y i - r i) = (kvec i) • r i + (-kvec i) • y i := by
    simp only [smul_sub, neg_smul]
    abel
  rw [harg, AddCircle.toCircle_add, Circle.coe_mul]

private lemma normSq_mFourier_sub_one {n : ℕ} (kvec : Fin n → ℤ) (r : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier kvec r - 1‖ ^ 2 =
      2 * (1 - (UnitAddTorus.mFourier kvec r).re) := by
  set z : ℂ := UnitAddTorus.mFourier kvec r
  have hz_norm : ‖z‖ = 1 := by
    simp only [z, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
      Circle.norm_coe, Finset.prod_const_one]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_add_mul_I z.re z.im
    rw [Complex.re_add_im, Complex.normSq_eq_norm_sq, hz_norm, one_pow] at this
    linarith [sq_nonneg z.im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

/-- **Periodic Wiener--Khinchin / Parseval Expansion for $S_2(\mathbf{r})$** (Section 1.2,
Footnote 1 & Section 5, eq. (23)): for any $u \in L^2(\mathbb{T}^n)$ and
$\mathbf{r} \in \mathbb{T}^n$,
$$S_2(\mathbf{r}) = \sum_{\mathbf{k}\in\mathbb{Z}^n}
2\bigl(1 - \mathrm{Re}\,e^{2\pi i \mathbf{k}\cdot\mathbf{r}}\bigr)\,|\hat{u}(\mathbf{k})|^2.$$ -/
theorem hasSum_structureFunction2_mFourierCoeff {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))))
    (r : UnitAddTorus (Fin n)) :
    HasSum (fun kvec : Fin n → ℤ =>
        2 * (1 - (UnitAddTorus.mFourier kvec r).re) *
          ‖UnitAddTorus.mFourierCoeff u kvec‖ ^ 2)
      (structureFunction2 u r) := by
  have hr_mp : MeasurePreserving (fun x : UnitAddTorus (Fin n) => x + r) volume volume :=
    measurePreserving_add_right volume r
  have hu_mem : MemLp (fun x => u (x + r)) 2 volume :=
    (Lp.memLp u).comp_measurePreserving hr_mp
  let u_shift : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    hu_mem.toLp (fun x => u (x + r))
  have hshift_ae : (u_shift : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] fun x => u (x + r) :=
    MemLp.coeFn_toLp hu_mem
  have hdiff_ae : ((u_shift - u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
      UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] fun x => fieldIncrement u x r := by
    filter_upwards [Lp.coeFn_sub u_shift u, hshift_ae] with x hx1 hx2
    dsimp only [Pi.sub_apply] at hx1
    rw [hx1, hx2, fieldIncrement_apply]
  have hcoeff : ∀ kvec : Fin n → ℤ,
      UnitAddTorus.mFourierCoeff (u_shift - u) kvec =
        (UnitAddTorus.mFourier kvec r - 1) * UnitAddTorus.mFourierCoeff u kvec := by
    intro kvec
    simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul]
    have h_int_eq : ∫ t : UnitAddTorus (Fin n),
        UnitAddTorus.mFourier (-kvec) t * ((u_shift - u) t) =
        ∫ t : UnitAddTorus (Fin n),
          UnitAddTorus.mFourier (-kvec) t * u (t + r) -
            UnitAddTorus.mFourier (-kvec) t * u t := by
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with t ht
      rw [ht, fieldIncrement_apply, mul_sub]
    have hm_int : Integrable (fun t : UnitAddTorus (Fin n) =>
        UnitAddTorus.mFourier (-kvec) t * u t) volume := by
      have hcont : Continuous (fun t : UnitAddTorus (Fin n) => UnitAddTorus.mFourier (-kvec) t) :=
        (UnitAddTorus.mFourier (-kvec)).continuous
      exact ((Lp.memLp u).integrable one_le_two).bdd_mul (c := 1) hcont.aestronglyMeasurable
        (ae_of_all _ fun t => by
          simpa using (UnitAddTorus.mFourier (-kvec)).norm_coe_le_norm t |>.trans
            (le_of_eq (UnitAddTorus.mFourier_norm (n := -kvec))))
    have hm_shift_int : Integrable (fun t : UnitAddTorus (Fin n) =>
        UnitAddTorus.mFourier (-kvec) t * u (t + r)) volume := by
      have h_eq : (fun t : UnitAddTorus (Fin n) =>
          UnitAddTorus.mFourier (-kvec) t * u (t + r)) =
          (fun y : UnitAddTorus (Fin n) =>
            UnitAddTorus.mFourier (-kvec) (y - r) * u y) ∘ (fun t => t + r) := by
        ext t
        simp
      rw [h_eq]
      refine hr_mp.integrable_comp_emb (Homeomorph.addRight r).measurableEmbedding |>.mpr ?_
      have h_eq2 : (fun y : UnitAddTorus (Fin n) =>
          UnitAddTorus.mFourier (-kvec) (y - r) * u y) =
          fun y => UnitAddTorus.mFourier kvec r * (UnitAddTorus.mFourier (-kvec) y * u y) := by
        ext y
        rw [mFourier_sub_right]
        ring
      rw [h_eq2]
      exact hm_int.const_mul _
    rw [h_int_eq, integral_sub hm_shift_int hm_int]
    have hshift_int : ∫ t : UnitAddTorus (Fin n),
        UnitAddTorus.mFourier (-kvec) t * u (t + r) =
        UnitAddTorus.mFourier kvec r * ∫ y : UnitAddTorus (Fin n),
          UnitAddTorus.mFourier (-kvec) y * u y := by
      have h1 := integral_add_right_eq_self (μ := volume)
        (fun y : UnitAddTorus (Fin n) => UnitAddTorus.mFourier (-kvec) (y - r) * u y) r
      simp only [add_sub_cancel_right] at h1
      rw [h1]
      simp_rw [mFourier_sub_right, mul_assoc]
      rw [integral_const_mul]
    rw [hshift_int]
    ring
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (u_shift - u)
  have hint_eq : ∫ t : UnitAddTorus (Fin n), ‖(u_shift - u) t‖ ^ 2 = structureFunction2 u r := by
    rw [structureFunction2_def, periodicMean_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ae] with t ht
    rw [ht]
  rw [hint_eq] at hparseval
  refine hparseval.congr_fun fun kvec => ?_
  rw [hcoeff, norm_mul, mul_pow, normSq_mFourier_sub_one]

/-- One-dimensional Periodic Wiener--Khinchin / Parseval expansion for $S_2(r)$ indexed over
$k \in \mathbb{Z}$. -/
theorem hasSum_structureFunction2_mFourierCoeff_1D
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))))
    (r : UnitAddTorus (Fin 1)) :
    HasSum (fun k : ℤ =>
        2 * (1 - (UnitAddTorus.mFourier (fun _ : Fin 1 => k) r).re) *
          ‖UnitAddTorus.mFourierCoeff u (fun _ : Fin 1 => k)‖ ^ 2)
      (structureFunction2 u r) := by
  exact ((Equiv.funUnique (Fin 1) ℤ).symm.hasSum_iff).mpr
    (hasSum_structureFunction2_mFourierCoeff u r)

/-- Continuous Wiener--Khinchin representation of the second-order structure function
$$S_2(r) = 2 \int_0^\infty \bigl(1 - \cos(k r)\bigr)\, E(k)\,\mathrm{d}k$$
in terms of the wavenumber energy spectrum $E(k)$ (Section 1.2, Footnote 1). -/
noncomputable def spectralStructureFunction2 (E : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * ∫ k in Set.Ioi (0 : ℝ), (1 - Real.cos (k * r)) * E k

theorem spectralStructureFunction2_def (E : ℝ → ℝ) (r : ℝ) :
    spectralStructureFunction2 E r =
      2 * ∫ k in Set.Ioi (0 : ℝ), (1 - Real.cos (k * r)) * E k :=
  rfl

private lemma one_sub_cos_nonneg (s : ℝ) : 0 ≤ 1 - Real.cos s :=
  sub_nonneg.mpr (Real.cos_le_one s)

private lemma one_sub_cos_le_half_sq (s : ℝ) : 1 - Real.cos s ≤ s ^ 2 / 2 := by
  have h1 : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have htwo : Real.cos s = Real.cos (2 * (s / 2)) := by ring_nf
    rw [htwo, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (s / 2)]
  have h2 : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
    have habs : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
    nlinarith [abs_nonneg (Real.sin (s / 2)), abs_nonneg (s / 2), sq_abs (Real.sin (s / 2)),
      sq_abs (s / 2)]
  linarith

private lemma integrableOn_Ioi_of_tail {E : ℝ → ℝ} {C₀ k_a α : ℝ}
    (hk_a : 0 < k_a) (hα : 1 < α)
    (hE_loc : IntegrableOn E (Set.Ioc 0 k_a))
    (hE_tail : ∀ k ∈ Set.Ioi k_a, E k = C₀ * k ^ (-α)) :
    IntegrableOn E (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hk_a.le]
  refine hE_loc.union ?_
  have hpow : IntegrableOn (fun k : ℝ => C₀ * k ^ (-α)) (Set.Ioi k_a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hk_a).const_mul C₀
  exact hpow.congr_fun (fun k hk => (hE_tail k hk).symm) measurableSet_Ioi

private lemma integrableOn_inertial_kernel {α : ℝ} (hα1 : 1 < α) (hα3 : α < 3) :
    IntegrableOn (fun s : ℝ => (1 - Real.cos s) * s ^ (-α)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h_dom : IntegrableOn (fun s : ℝ => (1 / 2 : ℝ) * s ^ (2 - α)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 - α)).const_mul _
    refine h_dom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    rw [Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg s) (Real.rpow_nonneg hs_pos.le _))]
    calc
      (1 - Real.cos s) * s ^ (-α) ≤ (s ^ 2 / 2) * s ^ (-α) :=
        mul_le_mul_of_nonneg_right (one_sub_cos_le_half_sq s) (Real.rpow_nonneg hs_pos.le _)
      _ = (1 / 2 : ℝ) * (s ^ (2 : ℝ) * s ^ (-α)) := by
        rw [Real.rpow_two]
        ring
      _ = (1 / 2 : ℝ) * s ^ (2 - α) := by
        rw [← Real.rpow_add hs_pos, sub_eq_add_neg]
  · have h_dom : IntegrableOn (fun s : ℝ => (2 : ℝ) * s ^ (-α)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul 2
    refine h_dom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg s) (Real.rpow_nonneg hs_pos.le _))]
    have hcos : 1 - Real.cos s ≤ 2 := by linarith [Real.neg_one_le_cos s]
    exact mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg hs_pos.le _)

/-- **Inertial-range scaling of the 2nd-order structure function** (Section 5, line 314): when
$E(k) = C_0 k^{-\alpha}$ for $k > k_a$ with $1 < \alpha < 3$,
$$\lim_{r \to 0^+} \frac{S_2(r)}{r^{\alpha - 1}} =
2 C_0 \int_0^\infty (1 - \cos s)\, s^{-\alpha}\,\mathrm{d}s > 0,$$
recovering $S_2(r) \sim r^{\alpha - 1}$. -/
theorem spectralStructureFunction2_scaling_inertial
    {E : ℝ → ℝ} {C₀ k_a α : ℝ}
    (hC₀ : 0 < C₀) (hk_a : 0 < k_a) (hα1 : 1 < α) (hα3 : α < 3)
    (hE_nonneg : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ E k)
    (hE_loc : IntegrableOn E (Set.Ioc 0 k_a))
    (hE_tail : ∀ k ∈ Set.Ioi k_a, E k = C₀ * k ^ (-α)) :
    Tendsto (fun r => spectralStructureFunction2 E r / r ^ (α - 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * C₀ * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) * s ^ (-α))) ∧
    0 < 2 * C₀ * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) * s ^ (-α) := by
  have hE_int := integrableOn_Ioi_of_tail hk_a hα1 hE_loc hE_tail
  have hker_int := integrableOn_inertial_kernel hα1 hα3
  have hker_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) * s ^ (-α) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        mul_nonneg (one_sub_cos_nonneg s) (Real.rpow_nonneg hs.le _))
      hker_int]
    have hcont : ContinuousOn (fun s : ℝ => (1 - Real.cos s) * s ^ (-α)) (Set.Ioi 0) :=
      (continuous_const.sub Real.continuous_cos).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl hs.ne')
    have hsub_open : IsOpen {s : Set.Ioi (0 : ℝ) | (1 - Real.cos s.1) * s.1 ^ (-α) ≠ 0} :=
      isOpen_ne.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
    have himg_open : IsOpen (Subtype.val ''
        {s : Set.Ioi (0 : ℝ) | (1 - Real.cos s.1) * s.1 ^ (-α) ≠ 0}) :=
      (isOpen_Ioi.isOpenMap_subtype_val) _ hsub_open
    have himg_eq : Subtype.val ''
        {s : Set.Ioi (0 : ℝ) | (1 - Real.cos s.1) * s.1 ^ (-α) ≠ 0} =
        Function.support (fun s : ℝ => (1 - Real.cos s) * s ^ (-α)) ∩ Set.Ioi (0 : ℝ) := by
      ext s
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [Measure.restrict_apply' measurableSet_Ioi, ← himg_eq]
    refine himg_open.measure_pos volume ⟨Real.pi / 2,
      ⟨Subtype.mk (Real.pi / 2) Real.pi_div_two_pos, ?_, rfl⟩⟩
    simp [Real.cos_pi_div_two, (Real.rpow_pos_of_pos Real.pi_div_two_pos _).ne']
  refine ⟨?_, by positivity⟩
  have hlow_tendsto : Tendsto (fun r : ℝ =>
      (∫ k in Set.Ioc 0 k_a, (1 - Real.cos (k * r)) * E k) / r ^ (α - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hdom_tendsto : Tendsto (fun r : ℝ =>
        ((k_a ^ 2 / 2) * ∫ k in Set.Ioc 0 k_a, E k) * r ^ (3 - α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont_rpow : Continuous (fun r : ℝ => r ^ (3 - α)) :=
        Real.continuous_rpow_const (by linarith)
      have h0_val : (0 : ℝ) ^ (3 - α) = 0 := Real.zero_rpow (by linarith)
      have hrpow : Tendsto (fun r : ℝ => r ^ (3 - α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Tendsto (fun r : ℝ => r ^ (3 - α)) (nhds 0) (nhds 0) := by
          simpa [h0_val] using (hcont_rpow.continuousAt (x := 0)).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      simpa using hrpow.const_mul ((k_a ^ 2 / 2) * ∫ k in Set.Ioc 0 k_a, E k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_tendsto ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      refine div_nonneg (setIntegral_nonneg measurableSet_Ioc fun k hk =>
        mul_nonneg (one_sub_cos_nonneg _) (hE_nonneg k hk.1)) (Real.rpow_nonneg hr.le _)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hint_lhs : IntegrableOn (fun k => (1 - Real.cos (k * r)) * E k) (Set.Ioc 0 k_a) :=
        hE_loc.bdd_mul (c := 2) ((continuous_const.sub (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable)
          (ae_of_all _ fun k => by
            rw [Real.norm_of_nonneg (one_sub_cos_nonneg _)]
            linarith [Real.neg_one_le_cos (k * r)])
      have hint_rhs : IntegrableOn (fun k => ((k_a ^ 2 / 2) * r ^ 2) * E k) (Set.Ioc 0 k_a) :=
        hE_loc.const_mul _
      have hle : ∫ k in Set.Ioc 0 k_a, (1 - Real.cos (k * r)) * E k ≤
          ((k_a ^ 2 / 2) * r ^ 2) * ∫ k in Set.Ioc 0 k_a, E k := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun k hk => ?_
        have h1 : 1 - Real.cos (k * r) ≤ (k * r) ^ 2 / 2 := one_sub_cos_le_half_sq _
        have h2 : (k * r) ^ 2 / 2 ≤ (k_a ^ 2 / 2) * r ^ 2 := by
          have hk_sq : k ^ 2 ≤ k_a ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos hk.1, abs_of_pos hk_a]; exact hk.2)
          nlinarith [sq_nonneg r]
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (hE_nonneg k hk.1)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
      have hr_one : r ^ (1 - α) * r ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hr, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      have hr_three : r ^ (2 : ℝ) * r ^ (1 - α) = r ^ (3 - α) := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
      calc
        ∫ k in Set.Ioc 0 k_a, (1 - Real.cos (k * r)) * E k
          ≤ ((k_a ^ 2 / 2) * r ^ 2) * ∫ k in Set.Ioc 0 k_a, E k := hle
        _ = ((k_a ^ 2 / 2) * ∫ k in Set.Ioc 0 k_a, E k) *
              (r ^ (2 : ℝ) * (r ^ (1 - α) * r ^ (α - 1))) := by
          rw [← Real.rpow_two r, hr_one, mul_one]
          ring
        _ = ((k_a ^ 2 / 2) * ∫ k in Set.Ioc 0 k_a, E k) * r ^ (3 - α) * r ^ (α - 1) := by
          rw [← mul_assoc (r ^ 2), hr_three]
          ring
  have htail_eq : ∀ r > 0,
      (∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * E k) / r ^ (α - 1) =
        C₀ * ∫ s in Set.Ioi (k_a * r), (1 - Real.cos s) * s ^ (-α) := by
    intro r hr
    have hcongr : ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * E k =
        ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * (C₀ * k ^ (-α)) :=
      setIntegral_congr_fun measurableSet_Ioi fun k hk => by rw [hE_tail k hk]
    rw [hcongr]
    let f_ker : ℝ → ℝ := fun s => (1 - Real.cos s) * s ^ (-α)
    have hsmul : ∫ s in Set.Ioi (k_a * r), f_ker s =
        r * ∫ k in Set.Ioi k_a, f_ker (r * k) := by
      have hcomp := (Measure.integral_comp_mul_left
        (fun s => (Set.Ioi (k_a * r)).indicator f_ker s) r).symm
      rw [abs_inv, abs_of_pos hr, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hr.ne'] at hcomp
      calc
        ∫ s in Set.Ioi (k_a * r), f_ker s
          = ∫ s : ℝ, (Set.Ioi (k_a * r)).indicator f_ker s :=
              (integral_indicator measurableSet_Ioi).symm
        _ = r * ∫ k : ℝ, (Set.Ioi (k_a * r)).indicator f_ker (r * k) := hcomp
        _ = r * ∫ k : ℝ, (Set.Ioi k_a).indicator (fun k => f_ker (r * k)) k := by
              congr 1
              refine integral_congr_ae (ae_of_all _ fun k => ?_)
              by_cases hk : k_a < k
              · have hkr : k_a * r < r * k := by nlinarith
                simp [Set.mem_Ioi, hk, hkr]
              · have hkr : ¬ k_a * r < r * k := by nlinarith
                simp [Set.mem_Ioi, hk, hkr]
        _ = r * ∫ k in Set.Ioi k_a, f_ker (r * k) := by
              rw [integral_indicator measurableSet_Ioi]
    have hinside : ∫ k in Set.Ioi k_a, f_ker (r * k) =
        r ^ (-α) * ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * k ^ (-α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk => ?_
      have hk_pos : 0 < k := lt_trans hk_a hk
      simp only [f_ker]
      rw [mul_comm r k, Real.mul_rpow hk_pos.le hr.le]
      ring
    have hconst : ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * (C₀ * k ^ (-α)) =
        C₀ * ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * k ^ (-α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ => by ring
    rw [hconst, div_eq_iff (Real.rpow_pos_of_pos hr _).ne']
    have hr1 : r * (r ^ (-α) * r ^ (α - 1)) = 1 := by
      calc
        r * (r ^ (-α) * r ^ (α - 1))
          = r ^ (1 : ℝ) * (r ^ (-α) * r ^ (α - 1)) := by rw [Real.rpow_one]
        _ = r ^ ((1 : ℝ) + (-α + (α - 1))) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        _ = 1 := by
          have : (1 : ℝ) + (-α + (α - 1)) = 0 := by ring
          rw [this, Real.rpow_zero]
    calc
      C₀ * ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * k ^ (-α)
        = C₀ * ((r * (r ^ (-α) * r ^ (α - 1))) *
            ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * k ^ (-α)) := by
        rw [hr1, one_mul]
      _ = C₀ * (r * (r ^ (-α) * ∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * k ^ (-α))) *
            r ^ (α - 1) := by ring
      _ = C₀ * (∫ s in Set.Ioi (k_a * r), f_ker s) * r ^ (α - 1) := by
        rw [hsmul, hinside]
  have htail_tendsto : Tendsto (fun r : ℝ =>
      (∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * E k) / r ^ (α - 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) * s ^ (-α))) := by
    have h_eq : (fun r : ℝ => (∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * E k) / r ^ (α - 1)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
        (fun r : ℝ => C₀ * ∫ s in Set.Ioi (k_a * r), (1 - Real.cos s) * s ^ (-α)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact htail_eq r hr
    refine Tendsto.congr' h_eq.symm (Tendsto.const_mul C₀ ?_)
    have h_ind_eq : (fun r : ℝ => ∫ s in Set.Ioi (k_a * r), (1 - Real.cos s) * s ^ (-α)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
        (fun r : ℝ => ∫ s in Set.Ioi (0 : ℝ),
          (Set.Ioi (k_a * r)).indicator (fun s => (1 - Real.cos s) * s ^ (-α)) s) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hsub : Set.Ioi (k_a * r) ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioi_subset_Ioi (mul_pos hk_a hr).le
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
    refine Tendsto.congr' h_ind_eq.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖(1 - Real.cos s) * s ^ (-α)‖) ?_ ?_ hker_int.norm ?_
    · filter_upwards with r
      exact hker_int.aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards with r
      refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Set.Ioi (k_a * r)
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) (s / k_a) :=
        Ioo_mem_nhdsGT (div_pos hs hk_a)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlt] with r hr
      have hkr : k_a * r < s := by linarith [(lt_div_iff₀ hk_a).mp hr.2]
      simp [Set.mem_Ioi, hkr]
  have hsplit : (fun r : ℝ => spectralStructureFunction2 E r / r ^ (α - 1)) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun r : ℝ => 2 * ((∫ k in Set.Ioc 0 k_a, (1 - Real.cos (k * r)) * E k) / r ^ (α - 1) +
        (∫ k in Set.Ioi k_a, (1 - Real.cos (k * r)) * E k) / r ^ (α - 1))) := by
    filter_upwards [self_mem_nhdsWithin] with r _
    have hint_r : IntegrableOn (fun k => (1 - Real.cos (k * r)) * E k) (Set.Ioi 0) :=
      hE_int.bdd_mul (c := 2) ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_id.mul continuous_const))).aestronglyMeasurable)
        (ae_of_all _ fun k => by
          rw [Real.norm_of_nonneg (one_sub_cos_nonneg _)]
          linarith [Real.neg_one_le_cos (k * r)])
    rw [spectralStructureFunction2_def, ← Set.Ioc_union_Ioi_eq_Ioi hk_a.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_r.mono_set Set.Ioc_subset_Ioi_self) (hint_r.mono_set (Set.Ioi_subset_Ioi hk_a.le))]
    ring
  refine Tendsto.congr' hsplit.symm ?_
  simpa [mul_add, mul_assoc] using (hlow_tendsto.add htail_tendsto).const_mul 2

/-- **Steep-spectrum saturation of the 2nd-order structure function** (Section 5, line 314): when
$E(k) = C_0 k^{-\alpha}$ for $k > k_a$ with $\alpha > 3$,
$$\lim_{r \to 0^+} \frac{S_2(r)}{r^2} = \int_0^\infty k^2 E(k)\,\mathrm{d}k,$$
so $S_2(r)$ locks onto $r^2$ scaling and becomes insensitive to spectral slopes steeper than
$k^{-3}$. -/
theorem spectralStructureFunction2_scaling_steep
    {E : ℝ → ℝ} {C₀ k_a α : ℝ}
    (hk_a : 0 < k_a) (hα3 : 3 < α)
    (hE_nonneg : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ E k)
    (hE_loc : IntegrableOn E (Set.Ioc 0 k_a))
    (hE_tail : ∀ k ∈ Set.Ioi k_a, E k = C₀ * k ^ (-α)) :
    Tendsto (fun r => spectralStructureFunction2 E r / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ k in Set.Ioi (0 : ℝ), k ^ 2 * E k)) := by
  have hk2E_int : IntegrableOn (fun k => k ^ 2 * E k) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hk_a.le]
    refine IntegrableOn.union ?_ ?_
    · refine (hE_loc.const_mul (k_a ^ 2)).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hE_loc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg k) (hE_nonneg k hk.1))]
      have hk_sq : k ^ 2 ≤ k_a ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hk.1, abs_of_pos hk_a]; exact hk.2)
      exact mul_le_mul_of_nonneg_right hk_sq (hE_nonneg k hk.1)
    · have hpow : IntegrableOn (fun k : ℝ => C₀ * k ^ (2 - α)) (Set.Ioi k_a) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - α < -1) hk_a).const_mul C₀
      refine hpow.congr_fun (fun k hk => ?_) measurableSet_Ioi
      dsimp only
      have hk_pos : 0 < k := lt_trans hk_a hk
      rw [hE_tail k hk, ← Real.rpow_two k, sub_eq_add_neg, Real.rpow_add hk_pos]
      ring
  have hE_int := integrableOn_Ioi_of_tail hk_a (by linarith : 1 < α) hE_loc hE_tail
  have h_eq : (fun r => spectralStructureFunction2 E r / r ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun r => ∫ k in Set.Ioi (0 : ℝ), 2 * ((1 - Real.cos (k * r)) / r ^ 2) * E k) := by
    filter_upwards [self_mem_nhdsWithin] with r _
    rw [spectralStructureFunction2_def, div_eq_inv_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ => by ring
  refine Tendsto.congr' h_eq.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => k ^ 2 * E k) ?_ ?_ hk2E_int ?_
  · filter_upwards with r
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hE_int.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (one_sub_cos_nonneg _) (sq_nonneg r))) (hE_nonneg k hk))]
    have h1 : 1 - Real.cos (k * r) ≤ (k * r) ^ 2 / 2 := one_sub_cos_le_half_sq _
    have h2 : 2 * ((1 - Real.cos (k * r)) / r ^ 2) ≤ k ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hr)]
      have : 2 * (1 - Real.cos (k * r)) ≤ (k * r) ^ 2 := by linarith
      linarith [show (k * r) ^ 2 = k ^ 2 * r ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h2 (hE_nonneg k hk)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
    have h_rewrite : (fun r : ℝ => 2 * ((1 - Real.cos (k * r)) / r ^ 2) * E k) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
        (fun r : ℝ => k ^ 2 * (Real.sin (k * r / 2) / (k * r / 2)) ^ 2 * E k) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hkr2 : k * r / 2 ≠ 0 := by positivity
      have hcos : 1 - Real.cos (k * r) = 2 * Real.sin (k * r / 2) ^ 2 := by
        have htwo : Real.cos (k * r) = Real.cos (2 * (k * r / 2)) := by ring_nf
        rw [htwo, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (k * r / 2)]
      rw [hcos]
      field_simp [hr.ne', hk.ne']
    refine Tendsto.congr' h_rewrite.symm ?_
    have harg : Tendsto (fun r : ℝ => k * r / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 ({0}ᶜ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun r : ℝ => k * r / 2) (nhds 0) (nhds (k * 0 / 2)) :=
          (tendsto_id.const_mul k).div_const 2
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        positivity
    have hsin : Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [div_eq_inv_mul] using hd
    have hlim : Tendsto (fun r : ℝ => k ^ 2 * (Real.sin (k * r / 2) / (k * r / 2)) ^ 2 * E k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (k ^ 2 * 1 ^ 2 * E k)) :=
      (((hsin.comp harg).pow 2).const_mul (k ^ 2)).mul_const (E k)
    simpa using hlim

/-- **Large-scale saturation of the 2nd-order structure function for shallow spectra**
(Section 5, line 314): whenever $E \in L^1(0, \infty)$ (such as a spectrum with shallow slope
$E(k) \sim k^{-\alpha}$, $\alpha < 1$, over an intermediate range or around a spectral peak),
$$\lim_{r \to \infty} S_2(r) = 2 \int_0^\infty E(k)\,\mathrm{d}k,$$
so $S_2(r)$ saturates at large scales and cannot detect shallow spectral slopes or spectral
peaks. -/
theorem spectralStructureFunction2_saturation_shallow
    {E : ℝ → ℝ} (hE_int : IntegrableOn E (Set.Ioi 0)) :
    Tendsto (spectralStructureFunction2 E) atTop
      (nhds (2 * ∫ k in Set.Ioi (0 : ℝ), E k)) := by
  have hcos_tendsto : Tendsto (fun r : ℝ => ∫ k in Set.Ioi (0 : ℝ), Real.cos (k * r) * E k)
      atTop (nhds 0) := by
    let g : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun k => (E k : ℂ))
    have hg_int : Integrable g volume :=
      (hE_int.ofReal).integrable_indicator measurableSet_Ioi
    have hrl : Tendsto (fun r : ℝ => (∫ k : ℝ, 𝐞 (-(k * (r / (2 * Real.pi)))) • g k).re)
        atTop (nhds 0) := by
      have hw : Tendsto (fun r : ℝ => r / (2 * Real.pi)) atTop (cocompact ℝ) :=
        (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
      have h0 : (0 : ℂ).re = 0 := rfl
      rw [← h0]
      exact (Complex.reCLM.continuous.continuousAt.tendsto).comp
        ((Real.tendsto_integral_exp_smul_cocompact g).comp hw)
    refine hrl.congr fun r => ?_
    have hchar_meas : AEStronglyMeasurable
        (fun k : ℝ => (𝐞 (-(k * (r / (2 * Real.pi)))) : ℂ)) volume :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
    have hprod_int : Integrable (fun k : ℝ => 𝐞 (-(k * (r / (2 * Real.pi)))) • g k) volume := by
      simp_rw [Circle.smul_def]
      exact hg_int.bdd_mul (c := 1) hchar_meas
        (ae_of_all _ fun k => by simp only [Circle.norm_coe, le_rfl])
    have hre := Complex.reCLM.integral_comp_comm hprod_int
    simp only [Complex.reCLM_apply] at hre
    rw [← hre, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    by_cases hk : k ∈ Set.Ioi (0 : ℝ)
    · simp only [g, Set.indicator_of_mem hk, Circle.smul_def, Real.fourierChar_apply]
      have harg : 2 * Real.pi * -(k * (r / (2 * Real.pi))) = -(k * r) := by
        field_simp [Real.pi_ne_zero]
      rw [smul_eq_mul, harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg]
      ring
    · simp only [g, Set.indicator_of_notMem hk, smul_zero, Complex.zero_re]
  have hsplit : spectralStructureFunction2 E =
      fun r : ℝ => 2 * (∫ k in Set.Ioi (0 : ℝ), E k) -
        2 * ∫ k in Set.Ioi (0 : ℝ), Real.cos (k * r) * E k := by
    ext r
    have hcosE : IntegrableOn (fun k => Real.cos (k * r) * E k) (Set.Ioi 0) :=
      hE_int.bdd_mul (c := 1) ((Real.continuous_cos.comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable)
        (ae_of_all _ fun k => Real.abs_cos_le_one (k * r))
    have hsub : (fun k => (1 - Real.cos (k * r)) * E k) =
        fun k => E k - Real.cos (k * r) * E k := by
      ext k
      ring
    rw [spectralStructureFunction2_def, hsub, integral_sub hE_int hcosE]
    ring
  rw [hsplit]
  simpa using tendsto_const_nhds.sub (hcos_tendsto.const_mul 2)

end StructureFunctions

end Papers.arxiv_2412_11891
