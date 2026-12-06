module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import PaperLib.Analysis.Fourier.RadialTruncatedPower.Askey
import PaperLib.Analysis.Fourier.RadialTruncatedPower.EuclidHat
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2406_05121.ConvergenceRates
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.SmoothWavelets
import Papers.arxiv_2406_05121.WaveletFrame
import Papers.arxiv_2406_05121.WeightCriteria
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Scattering Applications to Uniform Frequency Concentration and Wavelet Filter Banks

Formalization of Section 4 of `arXiv:2406.05121v2` under standard Lean axioms: exact depth-1
remainder (`energyRemainder_one_eq_norm_sq_sub_conv`), repaired explicit exponential bound and
squared-exponential asymptotic convergence rate for uniform frequency concentration (UFC) filter
banks (`energyRemainder_le_ufc`, `energyRemainder_order_ufc`, Corollary 4.2), strict
Fourier-weighted to decomposition-space inclusions at $\omega(t) = \sqrt{t}$ and $\omega(t) = t$
(Remark 4.3), cone-annulus localization and decay rates for directional wavelet filter banks
(`isConeAnnulusLocalized_wavelet`, Corollary 4.7, Remark 4.8), and density of infinite mixed
$(\ell^1, L^2)$ scattering norm versus finiteness on $H^s_{\log}$ for $s > 1$ (Remark 4.9).

## Main declarations

* `Papers.arxiv_2406_05121.energyRemainder_one_eq_norm_sq_sub_conv`,
  `Papers.arxiv_2406_05121.energyRemainder_le_ufc`,
  `Papers.arxiv_2406_05121.energyRemainder_order_ufc`: depth-1 equality, repaired $N \ge 2$
  explicit bound, and $\mathcal{O}(\alpha^{2N})$ asymptotic rate under UFC (Corollary 4.2).
* `Papers.arxiv_2406_05121.decompSpace_eq_univ_of_hasUniformFreqConcentration`,
  `Papers.arxiv_2406_05121.fourierWeightedL2_ssubset_univ_of_sqrt_le`,
  `Papers.arxiv_2406_05121.fourierWeightedL2_ssubset_decompSpace_sqrt`,
  `Papers.arxiv_2406_05121.fourierWeightedL2_ssubset_decompSpace_id`: strict inclusion
  $\mathcal{F}L^2_\omega(\mathbb{R}^d) \subsetneq L^2(\mathbb{R}^d) = \mathcal{D}_\omega(\Psi;
  L^2(\mathbb{R}^d))$ (Remark 4.3).
* `Papers.arxiv_2406_05121.isConeAnnulusLocalized_wavelet`,
  `Papers.arxiv_2406_05121.decayFactor_wavelet_eq`,
  `Papers.arxiv_2406_05121.wavelet_energyRemainder_order_of_isWeaklyDomWeight`,
  `Papers.arxiv_2406_05121.wavelet_energyRemainder_order_sobolevH`,
  `Papers.arxiv_2406_05121.wavelet_energyRemainder_order_logSobolevH`: directional wavelet
  convergence rates (Corollary 4.7) and 1D specialization (Remark 4.8).
* `Papers.arxiv_2406_05121.dense_not_hasFiniteMixedScatteringNorm_of_isWaveletGenerated`,
  `Papers.arxiv_2406_05121.hasFiniteMixedScatteringNorm_of_logSobolevH`,
  `Papers.arxiv_2406_05121.wavelet_hasFiniteMixedScatteringNorm_of_logSobolevH`: density of
  divergent mixed $(\ell^1, L^2)$ scattering norm vs. finiteness on $H^s_{\log}$ for $s > 1$
  (Remark 4.9).

## Source correspondence

* Section 4.1 (`ACHA_FuGe25.tex`, lines 1573–1600): Corollary 4.2 and Remark 4.3.
* Section 4.2 (`ACHA_FuGe25.tex`, lines 1672–1713): Corollary 4.7, Remark 4.8, and Remark 4.9.

## Formalization notes

* Corollary 4.2 (`ACHA_FuGe25.tex`, line 1577): at $N = 1$,
  $W_1[\Psi](f) = \|f\|_2^2 - \|f * \chi\|_2^2$ (`energyRemainder_one_eq_norm_sq_sub_conv`)
  cannot satisfy a multiplicative bound proportional to $D_\Psi$ when $D_\Psi$ is small
  (`not_cor_4_2_N1` in `Cor42Counterexample.lean`), while for $N \ge 2$ the shifted Step-1 bound
  invokes Theorem 3.5 at depth $N - 1$, introducing $\alpha^{N-2}$ and requiring $\alpha^2 r_1$
  instead of $\alpha r_1$ in the denominator (`not_cor_4_2_N2`, repaired in
  `energyRemainder_le_ufc`). Moreover, the proof's invocation of Theorem 3.9 with
  $\omega(t) = \sqrt{t}$ ($k = 1$) and $\omega(t) = t$ ($k = 2$) is repaired directly via
  Theorem 3.5 (`not_isWeaklyDomWeight_one_sqrt` and `not_isWeaklyDomWeight_two_id` in
  `WeightCriteria.lean`).
* Section 4.2 (`ACHA_FuGe25.tex`, lines 1629–1636): under the set-based filter bank
  $\mathrm{Wav}(\psi, a, G, J)$, `IsScatteringFilterBank` holds iff $\lambda \mapsto \psi_\lambda$
  is injective on $\Lambda(a, G, J)$ (`isScatteringFilterBank_wavelet_iff` in `WaveletFrame.lean`);
  `isConeAnnulusLocalized_wavelet` assumes `[IsScatteringFilterBank ...]` to guarantee
  pairwise disjointness of the scale partition.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal

/-! ### Shared Localization and Kernel Helpers -/

private lemma tsupport_subset_closedBall_of_loc {d : ℕ} {Ψ : Set (FilterFun d)} {κ : ℕ}
    {r : ℕ → ℝ} {γ ρ : ℝ} (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {ψ : FilterFun d}
    (hψ : ψ ∈ Ψ) :
    ∃ j ≥ 1, tsupport (𝓕 (⇑ψ.1)) ⊆ Metric.closedBall (0 : Eucl d) (r (j + κ)) := by
  rw [isConeAnnulusLocalized_def] at hloc
  rcases hloc with ⟨-, -, -, -, -, -, -, Ψpart, -, hΨ_eq, hsupp⟩
  rw [hΨ_eq, mem_iUnion₂] at hψ
  rcases hψ with ⟨j, hj, hψj⟩
  have hj1 : 1 ≤ j := mem_Ici.mp hj
  rcases hsupp j hj1 ψ hψj with ⟨A, hA⟩
  refine ⟨j, hj1, fun ξ hξ ↦ ?_⟩
  have hmem := (hA hξ).2
  rw [mem_sphericalShell_zero_iff] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hmem.2

private lemma floor_half_add_one_eq_nat (d : ℕ) :
    (⌊(d : ℝ) / 2⌋ : ℝ) + 1 = ((d / 2 + 1 : ℕ) : ℝ) := by
  have hfl : ⌊(d : ℝ) / 2⌋ = ((d / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2)).mpr
        (by exact_mod_cast (by omega : d / 2 * 2 ≤ d))
    · exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2)).mpr
        (by exact_mod_cast (by omega : d < (d / 2 + 1) * 2))
  rw [hfl, Int.cast_natCast, Nat.cast_add, Nat.cast_one]

private lemma one_sub_radialTruncatedPower_sq_le_norm (d : ℕ) (ξ : Eucl d) :
    1 - (FourierAnalysis.radialTruncatedPower (Eucl d) ((d / 2 + 1 : ℕ) : ℝ) ξ) ^ 2 ≤
      2 * ((d / 2 + 1 : ℕ) : ℝ) * ‖ξ‖ := by
  let ℓ : ℕ := d / 2 + 1
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  by_cases h1 : 1 ≤ ‖ξ‖
  · rw [FourierAnalysis.radialTruncatedPower_of_one_le_norm hℓ_pos h1,
      zero_pow two_ne_zero, sub_zero]
    have h2ℓ : (1 : ℝ) ≤ 2 * (ℓ : ℝ) := by
      have : (1 : ℕ) ≤ ℓ := by dsimp only [ℓ]; omega
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  · push Not at h1
    rw [FourierAnalysis.radialTruncatedPower_of_norm_le_one (ℓ : ℝ) h1.le]
    have hnorm_nn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hpow_eq : ((1 - ‖ξ‖) ^ (ℓ : ℝ)) ^ 2 = (1 - ‖ξ‖) ^ (2 * ℓ) := by
      rw [Real.rpow_natCast (1 - ‖ξ‖) ℓ, ← pow_mul, mul_comm ℓ 2]
    have hbern : 1 - ((2 * ℓ : ℕ) : ℝ) * ‖ξ‖ ≤ (1 - ‖ξ‖) ^ (2 * ℓ) := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -‖ξ‖) (2 * ℓ)
      simpa only [← sub_eq_add_neg, mul_neg] using h
    rw [hpow_eq]
    push_cast at hbern
    linarith

private lemma radialTruncatedPower_ae_gap_le_chi {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) :
    let ℓ : ℕ := d / 2 + 1
    ∀ᵐ ξ : Eucl d ∂volume,
      (FourierAnalysis.radialTruncatedPower (Eucl d) (ℓ : ℝ) ((r 1)⁻¹ • ξ)) ^ 2 ≤
        ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
  intro ℓ
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hr₁ : 0 < r 1 := by
    rw [isConeAnnulusLocalized_def] at hloc
    exact hloc.2.2.2.1 1 le_rfl
  filter_upwards [(frequencyGap_ae_vanish χ Ψ hloc).2] with ξ hξ_ball
  by_cases hmem : ξ ∈ Metric.ball (0 : Eucl d) (r 1)
  · rw [hξ_ball hmem]
    exact pow_le_one₀ (FourierAnalysis.radialTruncatedPower_nonneg _ _ _)
      (FourierAnalysis.radialTruncatedPower_le_one hℓ_pos.le _)
  · have hle : r 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hnorm1 : 1 ≤ ‖(r 1)⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le), ← div_eq_inv_mul,
        one_le_div hr₁]
      exact hle
    rw [FourierAnalysis.radialTruncatedPower_of_one_le_norm hℓ_pos hnorm1,
      zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma scaleKernel_fourier_self {d : ℕ} (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0) {c : ℝ} (hc : 0 < c) :
    let ϑc : Eucl d → ℂ := fun x ↦ ((c ^ (-(d : ℤ)) : ℝ) : ℂ) * ϑ (c⁻¹ • x)
    Integrable ϑc volume ∧ (∀ x : Eucl d, 0 ≤ (ϑc x).re ∧ (ϑc x).im = 0) ∧
      ∀ ξ : Eucl d, 𝓕 ϑc ξ = 𝓕 ϑ (c • ξ) := by
  intro ϑc
  refine ⟨(hϑ_int.comp_smul (inv_ne_zero hc.ne')).const_mul _, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · dsimp only [ϑc]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, (hϑ_nn _).2,
      mul_zero]
    exact ⟨mul_nonneg (zpow_pos hc _).le (hϑ_nn _).1, rfl⟩
  · rw [Real.fourier_eq, Real.fourier_eq]
    have hfun : (fun x : Eucl d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • ϑc x) =
        fun x : Eucl d ↦ ((c ^ (-(d : ℤ)) : ℝ) : ℂ) *
          (𝐞 (-⟪c⁻¹ • x, c • ξ⟫_ℝ) • ϑ (c⁻¹ • x)) := by
      ext x
      have hinner : ⟪c⁻¹ • x, c • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul]
      rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
      dsimp only [ϑc]
      ring
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul volume (fun y : Eucl d ↦ 𝐞 (-⟪y, c • ξ⟫_ℝ) • ϑ y) c⁻¹]
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hc d), zpow_neg,
      zpow_natCast, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos hc d).ne', Complex.ofReal_one, one_mul]

private lemma step_sum_le_ufc_const {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] (ϑ : Eucl d → ℂ)
    (hϑ_int : Integrable ϑ volume) (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0)
    {c_N K : ℝ} (hcN : 0 < c_N) (ξ_ψ : Ψ → Eucl d)
    (hpt : ∀ ψ : Ψ, ∀ ξ ∈ tsupport (𝓕 (⇑ψ.1.1)), 1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ ^ 2 ≤ K)
    (N : ℕ)
    (hinteg : ∀ g : L2Signal d, energyRemainder Ψ N g ≤
      ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (c_N • ξ)‖ ^ 2))
    (f : L2Signal d) :
    energyRemainder Ψ (N + 1) f ≤ K * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) := by
  have : Countable Ψ := (IsScatteringFilterBank.countable_filters (χ := χ)).to_subtype
  obtain ⟨hϑc_int, hϑc_nn, hϑc_F⟩ := scaleKernel_fourier_self ϑ hϑ_int hϑ_nn hcN
  have hper_psi : ∀ ψ : Ψ, energyRemainder Ψ N (stepPropagator ψ.1 f) ≤
      K * ‖convL2 f ψ.1‖ ^ 2 := fun ψ ↦ by
    have hstep1 : energyRemainder Ψ N (stepPropagator ψ.1 f) ≤
        ∫ ξ : Eucl d, ‖(𝓕 (modulusL2 (convL2 f ψ.1)) : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ (c_N • ξ)‖ ^ 2) := by
      rw [stepPropagator_apply]
      exact hinteg (modulusL2 (convL2 f ψ.1))
    have hmal := mallat_integral_le (convL2 f ψ.1) _ hϑc_int hϑc_nn (ξ_ψ ψ)
    have hstep1' : energyRemainder Ψ N (stepPropagator ψ.1 f) ≤
        ∫ ξ : Eucl d, ‖(𝓕 (modulusL2 (convL2 f ψ.1)) : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 (fun x : Eucl d ↦ ((c_N ^ (-(d : ℤ)) : ℝ) : ℂ) * ϑ (c_N⁻¹ • x)) ξ‖ ^ 2) :=
      hstep1.trans_eq (integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [hϑc_F]))
    have hint_rhs : Integrable (fun ξ : Eucl d ↦
        ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ ^ 2)) volume := by
      refine hmal.2.1.congr ((fourier_convL2 f ψ.1).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, norm_mul, mul_pow, hϑc_F]
    have hint_rhs_eq : (∫ ξ : Eucl d, ‖(𝓕 (convL2 f ψ.1) : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 (fun x : Eucl d ↦ ((c_N ^ (-(d : ℤ)) : ℝ) : ℂ) * ϑ (c_N⁻¹ • x))
            (ξ - ξ_ψ ψ)‖ ^ 2)) =
        ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ ^ 2) := by
      refine integral_congr_ae ((fourier_convL2 f ψ.1).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, norm_mul, mul_pow, hϑc_F]
    have hconst_int : Integrable (fun ξ : Eucl d ↦
        K * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) volume :=
      (integrable_fourier_sq_mul_filter_sq f ψ.1).const_mul _
    have hmono := integral_mono hint_rhs hconst_int fun ξ ↦ by
      by_cases hψ0 : 𝓕 (⇑ψ.1.1) ξ = 0
      · simp [hψ0]
      · have hbd := hpt ψ ξ (subset_tsupport _ (Function.mem_support.mpr hψ0))
        calc ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
              (1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ ^ 2)
            ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 * K :=
              mul_le_mul_of_nonneg_left hbd (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = K * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) := by ring
    have hconst_eq : (∫ ξ : Eucl d, K * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) =
        K * ‖convL2 f ψ.1‖ ^ 2 := by
      rw [integral_const_mul, ← norm_convL2_sq f ψ.1]
    exact ((hstep1'.trans hmal.2.2).trans_eq hint_rhs_eq).trans (hmono.trans_eq hconst_eq)
  have hsumm_lhs : Summable (fun ψ : Ψ ↦ energyRemainder Ψ N (stepPropagator ψ.1 f)) :=
    Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ N _)
      (fun ψ ↦ energyRemainder_le_norm_sq χ Ψ (subset_insert χ Ψ) N _)
      (summable_stepPropagator_norm_sq χ Ψ (subset_insert χ Ψ) f).1
  have hhas := IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) f
  have hsumm_rhs : Summable (fun ψ : Ψ ↦ K * ‖convL2 f ψ.1‖ ^ 2) := hhas.summable.mul_left K
  rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) N f]
  calc ∑' ψ : Ψ, energyRemainder Ψ N (stepPropagator ψ.1 f)
      ≤ ∑' ψ : Ψ, K * ‖convL2 f ψ.1‖ ^ 2 := hsumm_lhs.tsum_le_tsum hper_psi hsumm_rhs
    _ = K * (∑' ψ : Ψ, ‖convL2 f ψ.1‖ ^ 2) := tsum_mul_left
    _ = K * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) := by rw [hhas.tsum_eq]

private lemma ufcBound_nonneg {d : ℕ} {Ψ : Set (FilterFun d)} : 0 ≤ ufcBound Ψ := by
  rw [ufcBound_def]
  exact Real.sSup_nonneg (by rintro _ ⟨ψ, _, rfl⟩; exact freqRadius_nonneg ψ)

/-! ### Section 4.1: Uniform Frequency Concentration (Corollary 4.2 and Remark 4.3) -/

/-- Exact depth-1 scattering energy remainder identity:
$W_1[\Psi](f) = \|f\|_2^2 - \|f * \chi\|_2^2$ for every scattering filter bank $(\chi, \Psi)$. -/
theorem energyRemainder_one_eq_norm_sq_sub_conv {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    energyRemainder Ψ 1 f = ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2 := by
  rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 0 f]
  have hterm : (fun ψ : Ψ ↦ energyRemainder Ψ 0 (stepPropagator ψ.1 f)) =
      fun ψ : Ψ ↦ ‖convL2 f ψ.1‖ ^ 2 := by
    ext ψ
    rw [energyRemainder_zero, stepPropagator_apply, norm_modulusL2]
  rw [hterm]
  exact (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) f).tsum_eq

/-- Repaired explicit UFC convergence bound (`Corollary 4.2`): under uniform frequency
concentration (`HasUniformFreqConcentration Ψ κ r γ ρ`) in dimension $d \ge 1$, for every signal
$f \in L^2(\mathbb{R}^d)$ and every depth $N \ge 2$,
$W_N[\Psi](f) \le \max\{1, \frac{2(\lfloor d/2 \rfloor + 1)}{\alpha^2 r_1}\} D_\Psi
(\|f\|_2^2 - \|f * \chi\|_2^2) \alpha^N$ where $\alpha = \alpha(\gamma, \rho)$. -/
theorem energyRemainder_le_ufc {d : ℕ} [NeZero d] (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hufc : HasUniformFreqConcentration Ψ κ r γ ρ) (f : L2Signal d) {N : ℕ} (hN : 2 ≤ N) :
    let α : ℝ := decayFactor γ ρ
    energyRemainder Ψ N f ≤
      max 1 (2 * ((⌊(d : ℝ) / 2⌋ : ℝ) + 1) / (α ^ 2 * r 1)) *
        ufcBound Ψ * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) * α ^ N := by
  intro α
  rw [floor_half_add_one_eq_nat d]
  have hloc : IsConeAnnulusLocalized Ψ κ r γ ρ :=
    ((hasUniformFreqConcentration_def Ψ κ r γ ρ).mp hufc).1
  have hbdd_ufc : BddAbove (freqRadius '' Ψ) :=
    ((hasUniformFreqConcentration_def Ψ κ r γ ρ).mp hufc).2
  have hα := (exists_center_coneAnnulusLocalized hloc).1
  have hα_pos : 0 < α := hα.1
  have hr₁ : 0 < r 1 := by
    rw [isConeAnnulusLocalized_def] at hloc
    exact hloc.2.2.2.1 1 le_rfl
  let ℓ : ℕ := d / 2 + 1
  obtain ⟨ϑ₀, _, hϑ₀_nn, hϑ₀_int, _, hϑ₀_F⟩ :=
    FourierAnalysis.exists_nonneg_integrable_fourier_eq_radialTruncatedPower d ℓ le_rfl
  let ϑ : Eucl d → ℂ := fun x ↦ (ϑ₀ x : ℂ)
  have hϑ_int : Integrable ϑ volume := Complex.ofRealCLM.integrable_comp hϑ₀_int
  have hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0 := fun x ↦ ⟨hϑ₀_nn x, rfl⟩
  let η : ℝ → ℝ := fun t ↦ (max 0 (1 - t)) ^ (ℓ : ℝ)
  have hη_anti : AntitoneOn η (Ici 0) := fun x _ y _ hxy ↦ by
    dsimp only [η]
    exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 (sub_le_sub_left hxy 1))
      (by positivity)
  have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t ht ↦
    ⟨Real.rpow_nonneg (le_max_left _ _) _,
      Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one (by linarith)) (by positivity)⟩
  have hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖ := fun ξ ↦ by
    rw [hϑ₀_F ξ, Complex.norm_real,
      Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ ξ),
      FourierAnalysis.radialTruncatedPower_apply]
  have hae_gap : ∀ᵐ ξ : Eucl d ∂volume, ‖𝓕 ϑ ((r 1)⁻¹ • ξ)‖ ^ 2 ≤ ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
    filter_upwards [radialTruncatedPower_ae_gap_le_chi χ Ψ hloc] with ξ hξ
    rwa [hϑ₀_F, Complex.norm_real,
      Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ _)]
  let c_N : ℝ := (r 1)⁻¹ * α ^ (N - 1 - 1)
  have hcN : 0 < c_N := mul_pos (inv_pos.mpr hr₁) (pow_pos hα_pos _)
  have hN1 : 1 ≤ N - 1 := by omega
  have hinteg : ∀ g : L2Signal d, energyRemainder Ψ (N - 1) g ≤
      ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (c_N • ξ)‖ ^ 2) := fun g ↦
    (energyRemainder_le_integral_of_ae_gap_le χ Ψ hloc ϑ hϑ_int hϑ_nn η
      hη_anti hη_range hϑ_rad (inv_pos.mpr hr₁) hae_gap g hN1).2
  choose ξ_ψ hξ_ψ using fun ψ : Ψ ↦
    exists_min_freqRadius ψ.1 (tsupport_subset_closedBall_of_loc hloc ψ.2).choose_spec.2
  let M_pref : ℝ := max 1 (2 * (ℓ : ℝ) / (α ^ 2 * r 1))
  let K : ℝ := M_pref * ufcBound Ψ * α ^ N
  have hpt : ∀ ψ : Ψ, ∀ ξ ∈ tsupport (𝓕 (⇑ψ.1.1)), 1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ ^ 2 ≤ K := by
    intro ψ ξ hξ
    have hdist : ‖ξ - ξ_ψ ψ‖ ≤ freqRadius ψ.1 := hξ_ψ ψ ξ hξ
    have hrad_le : freqRadius ψ.1 ≤ ufcBound Ψ := by
      rw [ufcBound_def]
      exact le_csSup hbdd_ufc ⟨ψ.1, ψ.2, rfl⟩
    have h1 := one_sub_radialTruncatedPower_sq_le_norm d (c_N • (ξ - ξ_ψ ψ))
    have hF_norm : ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ =
        FourierAnalysis.radialTruncatedPower (Eucl d) (ℓ : ℝ) (c_N • (ξ - ξ_ψ ψ)) := by
      rw [hϑ₀_F, Complex.norm_real,
        Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ _)]
    have hα_pow : α ^ (N - 1 - 1) = (α ^ 2)⁻¹ * α ^ N := by
      have hN_eq : N = (N - 1 - 1) + 2 := by omega
      conv_rhs => rw [hN_eq, pow_add]
      field_simp [hα_pos.ne']
    have hnorm : ‖c_N • (ξ - ξ_ψ ψ)‖ = (r 1)⁻¹ * ((α ^ 2)⁻¹ * α ^ N) * ‖ξ - ξ_ψ ψ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hcN.le, show c_N = (r 1)⁻¹ * α ^ (N - 1 - 1) from rfl,
        hα_pow]
    calc 1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ ψ))‖ ^ 2
        ≤ 2 * (ℓ : ℝ) * ‖c_N • (ξ - ξ_ψ ψ)‖ := hF_norm ▸ h1
      _ = (2 * (ℓ : ℝ) / (α ^ 2 * r 1)) * ‖ξ - ξ_ψ ψ‖ * α ^ N := by rw [hnorm]; ring
      _ ≤ M_pref * ufcBound Ψ * α ^ N := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _) (hdist.trans hrad_le) (norm_nonneg _)
              (zero_le_one.trans (le_max_left _ _)))
            (pow_nonneg hα_pos.le _)
  have hstep := step_sum_le_ufc_const χ Ψ ϑ hϑ_int hϑ_nn hcN ξ_ψ hpt (N - 1) hinteg f
  rw [show (N - 1) + 1 = N by omega] at hstep
  exact hstep.trans_eq (by dsimp only [K, M_pref]; ring)

/-- Asymptotic UFC convergence rate (`Corollary 4.2`): under `HasUniformFreqConcentration Ψ κ r γ ρ`
in dimension $d \ge 1$, every signal $f \in L^2(\mathbb{R}^d)$ satisfies
$W_N[\Psi](f) \in \mathcal{O}(\alpha(\gamma, \rho)^{2N})$. -/
theorem energyRemainder_order_ufc {d : ℕ} [NeZero d] (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hufc : HasUniformFreqConcentration Ψ κ r γ ρ) (f : L2Signal d) :
    IsOrderSeq (fun N ↦ energyRemainder Ψ N f) (fun N : ℕ ↦ decayFactor γ ρ ^ (2 * N)) := by
  have hloc : IsConeAnnulusLocalized Ψ κ r γ ρ :=
    ((hasUniformFreqConcentration_def Ψ κ r γ ρ).mp hufc).1
  have hbdd_ufc : BddAbove (freqRadius '' Ψ) :=
    ((hasUniformFreqConcentration_def Ψ κ r γ ρ).mp hufc).2
  have hα := (exists_center_coneAnnulusLocalized hloc).1
  let α : ℝ := decayFactor γ ρ
  have hα_pos : 0 < α := hα.1
  let η : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * t ^ 2)
  have hη_anti : AntitoneOn η (Ici 0) := fun x hx y _ hxy ↦ by
    dsimp only [η]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2])
  have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t _ ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])⟩
  have hη0 : η 0 = 1 := by simp [η]
  obtain ⟨C₀, hC₀, hle⟩ := energyRemainder_le_integral χ Ψ hloc (gaussianKernel d)
    (integrable_gaussianKernel d) (memLp_gaussianKernel d) (gaussianKernel_nonneg d) η hη_anti
    hη_range hη0 (norm_fourier_gaussianKernel d)
  let A₀ : ℝ := 2 * Real.pi * C₀ ^ 2 * α ^ (-4 : ℝ) * ufcBound Ψ ^ 2
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hdiff_nn : 0 ≤ ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2 := by
    rw [← energyRemainder_one_eq_norm_sq_sub_conv χ Ψ f]
    exact energyRemainder_nonneg Ψ 1 f
  let C_out : ℝ := A₀ * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) + 1
  have hC_out : 0 < C_out := by linarith [mul_nonneg hA₀_nn hdiff_nn]
  choose ξ_ψ hξ_ψ using fun ψ : Ψ ↦
    exists_min_freqRadius ψ.1 (tsupport_subset_closedBall_of_loc hloc ψ.2).choose_spec.2
  rw [isOrderSeq_iff]
  refine ⟨C_out, hC_out, 3, by omega, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N - 1 := by omega
  let c_N : ℝ := C₀ * α ^ (N - 1 - 1)
  have hcN : 0 < c_N := mul_pos hC₀ (pow_pos hα_pos _)
  let K : ℝ := A₀ * α ^ (2 * N)
  have hpt : ∀ ψ : Ψ, ∀ ξ ∈ tsupport (𝓕 (⇑ψ.1.1)),
      1 - ‖𝓕 (gaussianKernel d) (c_N • (ξ - ξ_ψ ψ))‖ ^ 2 ≤ K := by
    intro ψ ξ hξ
    have hdist : ‖ξ - ξ_ψ ψ‖ ≤ freqRadius ψ.1 := hξ_ψ ψ ξ hξ
    have hrad_le : freqRadius ψ.1 ≤ ufcBound Ψ := by
      rw [ufcBound_def]
      exact le_csSup hbdd_ufc ⟨ψ.1, ψ.2, rfl⟩
    have h1 := one_sub_norm_fourier_gaussianKernel_sq_le d (c_N • (ξ - ξ_ψ ψ))
    have hα_sq : (α ^ (N - 1 - 1)) ^ 2 = α ^ (-4 : ℝ) * α ^ (2 * N) := by
      have hN_eq : 2 * N = 2 * (N - 1 - 1) + 4 := by omega
      rw [← pow_mul, mul_comm (N - 1 - 1) 2, hN_eq, pow_add,
        show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα_pos.le, Real.rpow_natCast]
      field_simp [hα_pos.ne']
    have hnorm : ‖c_N • (ξ - ξ_ψ ψ)‖ ^ 2 = C₀ ^ 2 * (α ^ (-4 : ℝ) * α ^ (2 * N)) *
        ‖ξ - ξ_ψ ψ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hcN.le, mul_pow,
        show c_N = C₀ * α ^ (N - 1 - 1) from rfl, mul_pow, hα_sq]
    have hrad_sq : ‖ξ - ξ_ψ ψ‖ ^ 2 ≤ ufcBound Ψ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdist.trans hrad_le) 2
    calc 1 - ‖𝓕 (gaussianKernel d) (c_N • (ξ - ξ_ψ ψ))‖ ^ 2
        ≤ 2 * Real.pi * ‖c_N • (ξ - ξ_ψ ψ)‖ ^ 2 := h1
      _ = 2 * Real.pi * C₀ ^ 2 * α ^ (-4 : ℝ) * ‖ξ - ξ_ψ ψ‖ ^ 2 * α ^ (2 * N) := by
          rw [hnorm]; ring
      _ ≤ A₀ * α ^ (2 * N) := by
          dsimp only [A₀]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrad_sq (by positivity))
            (pow_nonneg hα_pos.le _)
  have hstep := step_sum_le_ufc_const χ Ψ (gaussianKernel d) (integrable_gaussianKernel d)
    (gaussianKernel_nonneg d) hcN ξ_ψ hpt (N - 1) (fun g ↦ (hle g (N - 1) hN2).2) f
  rw [show (N - 1) + 1 = N by omega] at hstep
  have hle_out : K * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) ≤ C_out * α ^ (2 * N) := by
    dsimp only [K, C_out]
    linarith [pow_nonneg hα_pos.le (2 * N)]
  exact hstep.trans hle_out

/-- Under uniform frequency concentration (`HasUniformFreqConcentration`) and any nonnegative weight
$\omega$ monotone on $(0, \infty)$, the decomposition space $\mathcal{D}_\omega(\Psi;
L^2(\mathbb{R}^d))$ coincides with all of $L^2(\mathbb{R}^d)$ (`Remark 4.3`). -/
theorem decompSpace_eq_univ_of_hasUniformFreqConcentration {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hufc : HasUniformFreqConcentration Ψ κ r γ ρ) {ω : ℝ → ℝ}
    (hω_nn : ∀ t > 0, 0 ≤ ω t) (hω_mono : MonotoneOn ω (Ioi 0)) :
    decompSpace Ψ ω = Set.univ := by
  have hloc : IsConeAnnulusLocalized Ψ κ r γ ρ :=
    (hasUniformFreqConcentration_def Ψ κ r γ ρ).mp hufc |>.1
  have hbdd : BddAbove (freqRadius '' Ψ) :=
    ((hasUniformFreqConcentration_def Ψ κ r γ ρ).mp hufc).2
  ext f
  simp only [mem_decompSpace_iff, mem_univ, iff_true]
  have hhas := IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) f
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun ψ ↦ ?_) (hhas.summable.mul_left (ω (ufcBound Ψ) ^ 2))
  by_cases hψ0 : ψ.1.1 = 0
  · have hconv0 : convL2 f ψ.1 = 0 := by
      have hae : (⇑ψ.1.1 : Eucl d → ℂ) =ᵐ[volume] 0 :=
        hψ0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))
      rw [← (Lp.fourierTransformₗᵢ (Eucl d) ℂ).injective.eq_iff,
        (Lp.fourierTransformₗᵢ (Eucl d) ℂ).map_zero]
      change (𝓕 (convL2 f ψ.1) : L2Signal d) = (0 : L2Signal d)
      rw [Lp.ext_iff]
      filter_upwards [fourier_convL2 f ψ.1, Lp.coeFn_zero ℂ 2 volume] with ξ h1 h3
      have hF0 : 𝓕 (⇑ψ.1.1) ξ = 0 := by
        rw [fourier_congr_ae hae ξ]
        simp [Real.fourier_eq]
      rw [h1, hF0, mul_zero, h3, Pi.zero_apply]
    simp [hconv0]
  · obtain ⟨j, _, hball⟩ := tsupport_subset_closedBall_of_loc hloc ψ.2
    have hrad_pos : 0 < freqRadius ψ.1 := freqRadius_pos_of_ne_zero ψ.1 hψ0 hball
    have hrad_le : freqRadius ψ.1 ≤ ufcBound Ψ := by
      rw [ufcBound_def]
      exact le_csSup hbdd ⟨ψ.1, ψ.2, rfl⟩
    have hD_pos : 0 < ufcBound Ψ := hrad_pos.trans_le hrad_le
    have hω_le : ω (freqRadius ψ.1) ≤ ω (ufcBound Ψ) := hω_mono hrad_pos hD_pos hrad_le
    have hω_sq : ω (freqRadius ψ.1) ^ 2 ≤ ω (ufcBound Ψ) ^ 2 :=
      pow_le_pow_left₀ (hω_nn _ hrad_pos) hω_le 2
    exact mul_le_mul_of_nonneg_right hω_sq (sq_nonneg _)

private lemma mem_box_iff_mem_pi_Ico {d : ℕ} (i₀ : Fin d) (n : ℕ) (ξ : Eucl d) :
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ξ ∈ Set.pi Set.univ (fun i : Fin d ↦
      if i = i₀ then Ico ((n : ℝ) + 1) ((n : ℝ) + 2) else Ico (0 : ℝ) 1) ↔
      ξ i₀ ∈ Ico ((n : ℝ) + 1) ((n : ℝ) + 2) ∧ ∀ i : Fin d, i ≠ i₀ → ξ i ∈ Ico (0 : ℝ) 1 := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, MeasurableEquiv.coe_toLp_symm]
  constructor
  · intro h
    refine ⟨by simpa using h i₀, fun i hi ↦ ?_⟩
    simpa [hi] using h i
  · rintro ⟨h0, hrest⟩ i
    by_cases hi : i = i₀
    · subst hi; simpa using h0
    · simpa [hi] using hrest i hi

/-- Whenever $d \ge 1$ and $\sqrt{t} \le |\omega(t)|$ for all $t \ge 1$, the Fourier-weighted $L^2$
space $\mathcal{F}L_\omega^2(\mathbb{R}^d)$ is a proper subset of $L^2(\mathbb{R}^d)$. -/
theorem fourierWeightedL2_ssubset_univ_of_sqrt_le {d : ℕ} [NeZero d] {ω : ℝ → ℝ}
    (hω : ∀ t ≥ 1, Real.sqrt t ≤ |ω t|) :
    fourierWeightedL2 d ω ⊂ (Set.univ : Set (L2Signal d)) := by
  refine ⟨subset_univ _, fun huniv ↦ ?_⟩
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e : Eucl d ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let box : ℕ → Fin d → Set ℝ := fun n i ↦
    if i = i₀ then Ico ((n : ℝ) + 1) ((n : ℝ) + 2) else Ico (0 : ℝ) 1
  let Q : ℕ → Set (Eucl d) := fun n ↦ e ⁻¹' (Set.pi Set.univ (box n))
  have hQ_meas : ∀ n : ℕ, MeasurableSet (Q n) := fun n ↦
    (MeasurableSet.univ_pi fun i ↦ by
      dsimp only [box]
      split_ifs <;> exact measurableSet_Ico).preimage e.measurable
  have hQ_disj : Pairwise fun m n ↦ Disjoint (Q m) (Q n) := by
    intro m n hmn
    rw [disjoint_left]
    intro ξ hξm hξn
    have hm0 := ((mem_box_iff_mem_pi_Ico i₀ m ξ).mp hξm).1
    have hn0 := ((mem_box_iff_mem_pi_Ico i₀ n ξ).mp hξn).1
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
      linarith [hm0.2, hn0.1]
    · have : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n + 2 ≤ m + 1)
      linarith [hn0.2, hm0.1]
  have hQ_vol : ∀ n : ℕ, (volume : Measure (Eucl d)) (Q n) = 1 := fun n ↦ by
    rw [show Q n = e ⁻¹' (Set.pi Set.univ (box n)) from rfl,
      he_mp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by
        dsimp only [box]
        split_ifs <;> exact measurableSet_Ico).nullMeasurableSet]
    change (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) (Set.pi Set.univ (box n)) = 1
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [box]
    split_ifs <;> rw [Real.volume_Ico]
    · simp [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring]
    · simp
  let hfun : Eucl d → ℂ := fun ξ ↦
    if (1 : ℝ) ≤ ξ i₀ ∧ ∀ i : Fin d, i ≠ i₀ → ξ i ∈ Ico (0 : ℝ) 1
    then ((((Int.floor (ξ i₀) : ℤ) : ℝ)⁻¹ : ℝ) : ℂ) else 0
  have hQ_union : (⋃ n : ℕ, Q n) =
      {ξ : Eucl d | (1 : ℝ) ≤ ξ i₀ ∧ ∀ i : Fin d, i ≠ i₀ → ξ i ∈ Ico (0 : ℝ) 1} := by
    ext ξ
    simp only [mem_iUnion, mem_ofPred_eq, Q]
    constructor
    · rintro ⟨n, hn⟩
      change (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ξ ∈ Set.pi Set.univ (fun i : Fin d ↦
        if i = i₀ then Ico ((n : ℝ) + 1) ((n : ℝ) + 2) else Ico (0 : ℝ) 1) at hn
      rw [mem_box_iff_mem_pi_Ico] at hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact ⟨hn1.trans hn.1.1, hn.2⟩
    · rintro ⟨h1, hrest⟩
      let n : ℕ := (Int.floor (ξ i₀)).toNat - 1
      have hfl_ge : (1 : ℤ) ≤ Int.floor (ξ i₀) := Int.le_floor.mpr (by exact_mod_cast h1)
      have hn_cast : (n : ℝ) + 1 = (Int.floor (ξ i₀) : ℝ) := by
        have hnat : (n + 1 : ℤ) = Int.floor (ξ i₀) := by omega
        exact_mod_cast hnat
      refine ⟨n, (mem_box_iff_mem_pi_Ico i₀ n ξ).mpr ⟨⟨?_, ?_⟩, hrest⟩⟩
      · rw [hn_cast]; exact Int.floor_le (ξ i₀)
      · linarith [hn_cast, Int.lt_floor_add_one (ξ i₀)]
  have hfun_on_Q : ∀ (n : ℕ) {ξ : Eucl d}, ξ ∈ Q n →
      hfun ξ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := fun n {ξ} hξ ↦ by
    change (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ξ ∈ Set.pi Set.univ (fun i : Fin d ↦
      if i = i₀ then Ico ((n : ℝ) + 1) ((n : ℝ) + 2) else Ico (0 : ℝ) 1) at hξ
    have hbox := (mem_box_iff_mem_pi_Ico i₀ n ξ).mp hξ
    have hmem : (1 : ℝ) ≤ ξ i₀ ∧ ∀ i : Fin d, i ≠ i₀ → ξ i ∈ Ico (0 : ℝ) 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact ⟨hn1.trans hbox.1.1, hbox.2⟩
    have hfl : Int.floor (ξ i₀) = (n : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hbox.1.1, by linarith [hbox.1.2]⟩
    have hite : hfun ξ = ((((Int.floor (ξ i₀) : ℤ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      dsimp only [hfun]
      exact ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn
    rw [hite, hfl]
    push_cast
    rfl
  have hfun_zero_compl : ∀ {ξ : Eucl d}, ξ ∉ (⋃ n : ℕ, Q n) → hfun ξ = 0 := fun {ξ} hξ ↦ by
    rw [hQ_union] at hξ
    simp only [mem_ofPred_eq] at hξ
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hξ
  have hU_meas : MeasurableSet (⋃ n : ℕ, Q n) := MeasurableSet.iUnion hQ_meas
  have hcoord : Measurable fun ξ : Eucl d ↦ ξ i₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).measurable
  have hfl_meas : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable' fun k ↦ by
      have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Ico (k : ℝ) ((k : ℝ) + 1) := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ico]
      rw [hpre]
      exact measurableSet_Ico
  have hfun_meas : Measurable hfun := by
    refine Measurable.ite (hQ_union ▸ hU_meas) ?_ measurable_const
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable (fun k : ℤ ↦ ((k : ℝ)⁻¹))).comp (hfl_meas.comp hcoord))
  have hlin_eq : (∫⁻ ξ : Eucl d, ‖hfun ξ‖ₑ ^ (2 : ℝ)) =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2) := by
    have houtside : ∀ ξ ∈ (⋃ n : ℕ, Q n)ᶜ, ‖hfun ξ‖ₑ ^ (2 : ℝ) = 0 := fun ξ hξ ↦ by
      rw [hfun_zero_compl hξ, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
    rw [← setLIntegral_eq_of_support_subset (s := ⋃ n : ℕ, Q n) (fun ξ hξ ↦ by
      by_contra hmem
      exact hξ (houtside ξ hmem)), lintegral_iUnion hQ_meas hQ_disj]
    refine tsum_congr fun n ↦ ?_
    have hcongr : Set.EqOn (fun ξ : Eucl d ↦ ‖hfun ξ‖ₑ ^ (2 : ℝ))
        (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2)) (Q n) := fun ξ hξ ↦ by
      dsimp only
      rw [hfun_on_Q n hξ, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
    rw [setLIntegral_congr_fun (hQ_meas n) hcongr, setLIntegral_const, hQ_vol n, mul_one]
  have hsumm_sq : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift := hs.comp_injective (Nat.succ_injective)
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_two]
    rw [inv_pow]
  have hmem_h : MemLp hfun 2 volume := by
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hfun_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [hlin_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_sq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  let hLp : L2Signal d := hmem_h.toLp hfun
  let f : L2Signal d := (Lp.fourierTransformₗᵢ (Eucl d) ℂ).symm hLp
  have hf_F : (𝓕 f : L2Signal d) =ᵐ[volume] hfun := by
    have heq : 𝓕 f = hLp := (Lp.fourierTransformₗᵢ (Eucl d) ℂ).apply_symm_apply hLp
    rw [heq]
    exact hmem_h.coeFn_toLp
  have hf_mem := huniv (mem_univ f)
  rw [mem_fourierWeightedL2_iff] at hf_mem
  have hf_int : Integrable (fun ξ : Eucl d ↦
      ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem
  let I : ℝ := ∫ ξ : Eucl d, ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2
  have hharm : ∀ N : ℕ, (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹) ≤ I := fun N ↦ by
    have hterm_le : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤
        ∫ ξ in Q n, ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 := fun n ↦ by
      have hconst_int : IntegrableOn (fun _ : Eucl d ↦ ((n : ℝ) + 1)⁻¹) (Q n) volume :=
        integrableOn_const (by rw [hQ_vol n]; exact ENNReal.one_ne_top)
      have hconst_eq : (∫ _ in Q n, ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol n, ENNReal.toReal_one, one_mul]
      rw [← hconst_eq]
      refine setIntegral_mono_ae_restrict hconst_int hf_int.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hf_F, ae_restrict_mem (hQ_meas n)] with ξ hξ_F hξ_Q
      change (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ξ ∈ Set.pi Set.univ (fun i : Fin d ↦
        if i = i₀ then Ico ((n : ℝ) + 1) ((n : ℝ) + 2) else Ico (0 : ℝ) 1) at hξ_Q
      have hbox := (mem_box_iff_mem_pi_Ico i₀ n ξ).mp hξ_Q
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hnorm_ge : (n : ℝ) + 1 ≤ ‖ξ‖ := by
        calc (n : ℝ) + 1 ≤ ξ i₀ := hbox.1.1
          _ ≤ |ξ i₀| := le_abs_self _
          _ ≤ ‖ξ‖ := PiLp.norm_apply_le (p := 2) ξ i₀
      have hω_sq : (n : ℝ) + 1 ≤ |ω ‖ξ‖| ^ 2 := by
        have h1 := hω ‖ξ‖ (hn_ge1.trans hnorm_ge)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (hn_pos.le.trans hnorm_ge)] at hsq
        exact hnorm_ge.trans hsq
      rw [hξ_F, hfun_on_Q n hξ_Q, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow, inv_pow]
      calc ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
            rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        _ ≤ |ω ‖ξ‖| ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hω_sq (by positivity)
    have hsum_eq : (∑ n ∈ Finset.range N,
        ∫ ξ in Q n, ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) =
        ∫ ξ in ⋃ n ∈ Finset.range N, Q n,
          ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 := by
      refine (integral_biUnion_finset (Finset.range N) (fun n _ ↦ hQ_meas n) ?_
        (fun n _ ↦ hf_int.integrableOn)).symm
      exact fun m _ n _ hmn ↦ hQ_disj hmn
    calc ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹
        ≤ ∑ n ∈ Finset.range N,
            ∫ ξ in Q n, ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = ∫ ξ in ⋃ n ∈ Finset.range N, Q n,
            ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 := hsum_eq
      _ ≤ I := setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hten := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hten (I + 1))
  have hN' : I + 1 ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
    simpa only [one_div] using hN N le_rfl
  linarith [hharm N]

/-- Strict inclusion $\mathcal{F}L^2_{\sqrt{\cdot}}(\mathbb{R}^d) \subsetneq L^2(\mathbb{R}^d)
= \mathcal{D}_{\sqrt{\cdot}}(\Psi; L^2(\mathbb{R}^d))$ under uniform frequency concentration
(`Remark 4.3`, square-root weight). -/
theorem fourierWeightedL2_ssubset_decompSpace_sqrt {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hufc : HasUniformFreqConcentration Ψ κ r γ ρ) :
    fourierWeightedL2 d Real.sqrt ⊂ decompSpace Ψ Real.sqrt ∧
      decompSpace Ψ Real.sqrt = Set.univ := by
  have huniv : decompSpace Ψ Real.sqrt = Set.univ :=
    decompSpace_eq_univ_of_hasUniformFreqConcentration χ Ψ hufc
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy)
  refine ⟨huniv ▸ fourierWeightedL2_ssubset_univ_of_sqrt_le fun t ht ↦ ?_, huniv⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg t)]

/-- Strict inclusion $\mathcal{F}L^2_{\mathrm{id}}(\mathbb{R}^d) \subsetneq L^2(\mathbb{R}^d)
= \mathcal{D}_{\mathrm{id}}(\Psi; L^2(\mathbb{R}^d))$ under uniform frequency concentration
(`Remark 4.3`, linear weight). -/
theorem fourierWeightedL2_ssubset_decompSpace_id {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hufc : HasUniformFreqConcentration Ψ κ r γ ρ) :
    fourierWeightedL2 d id ⊂ decompSpace Ψ id ∧ decompSpace Ψ id = Set.univ := by
  have huniv : decompSpace Ψ id = Set.univ :=
    decompSpace_eq_univ_of_hasUniformFreqConcentration χ Ψ hufc
      (fun t ht ↦ ht.le) (fun _ _ _ _ hxy ↦ hxy)
  refine ⟨huniv ▸ fourierWeightedL2_ssubset_univ_of_sqrt_le fun t ht ↦ ?_, huniv⟩
  rw [id_eq, abs_of_nonneg (zero_le_one.trans ht)]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans ht, by nlinarith⟩

/-! ### Section 4.2: Directional Wavelet Convergence Rates (Corollary 4.7, Remarks 4.8–4.9) -/

private lemma smul_mem_orthantCone {d : ℕ} {ρ s : ℝ} {ω : Eucl d}
    (hω : ω ∈ orthantCone d ρ) (hs : 0 < s) : s • ω ∈ orthantCone d ρ := by
  rw [mem_orthantCone_iff] at hω ⊢
  refine ⟨fun k ↦ mul_nonneg hs.le (hω.1 k), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hs.le, inner_smul_left, RCLike.conj_to_real]
  calc (1 - ρ) * (s * ‖ω‖) = s * ((1 - ρ) * ‖ω‖) := by ring
    _ ≤ s * ⟪ω, canonicalAxis d⟫_ℝ := mul_le_mul_of_nonneg_left hω.2 hs.le

private lemma norm_orthogonal_apply {d : ℕ} (M : Matrix.orthogonalGroup (Fin d) ℝ) (ξ : Eucl d) :
    ‖(M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ‖ = ‖ξ‖ := by
  have heq : (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ =
      Matrix.UnitaryGroup.toLinearIsometryEquiv M ξ := by
    ext i
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  rw [heq]
  exact LinearIsometryEquiv.norm_map _ ξ

private lemma tsupport_fourier_waveletFilter_subset {d : ℕ} (ψ : FilterFun d) {s : ℝ} (hs : 0 < s)
    (M M_ψ : Matrix.orthogonalGroup (Fin d) ℝ) {ρ rLo rHi : ℝ}
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆ rotatedOrthantCone M_ψ ρ ∩ sphericalShell 0 rLo rHi) :
    tsupport (𝓕 (⇑(waveletFilter ψ (scaleOrthogonalGL s hs.ne' M)).1)) ⊆
      rotatedOrthantCone (M * M_ψ) ρ ∩ sphericalShell 0 (s * rLo) (s * rHi) := by
  let L : Matrix.GeneralLinearGroup (Fin d) ℝ := scaleOrthogonalGL s⁻¹ (inv_ne_zero hs.ne') M⁻¹
  have hfun : 𝓕 (⇑(waveletFilter ψ (scaleOrthogonalGL s hs.ne' M)).1) =
      𝓕 (⇑ψ.1) ∘ ⇑(glEquiv L) := by
    ext ξ
    rw [fourier_waveletFilter_scaleOrthogonal, Function.comp_apply, glEquiv_apply,
      coe_scaleOrthogonalGL, map_smul, LinearMap.smul_apply]
  rw [hfun]
  change tsupport (𝓕 (⇑ψ.1) ∘ ⇑(glEquiv L).toHomeomorph) ⊆ _
  rw [tsupport_comp_eq_preimage _ (glEquiv L).toHomeomorph]
  intro ξ hξ
  have hξ' := hsupp (show glEquiv L ξ ∈ tsupport (𝓕 (⇑ψ.1)) from hξ)
  let ζ : Eucl d := glEquiv L ξ
  have hξ_eq : ξ = s • (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ζ := by
    have hL : (glEquiv L).symm ζ = ξ := (glEquiv L).symm_apply_apply ξ
    have hLinv : (L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) = scaleOrthogonalGL s hs.ne' M := by
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      rw [Units.val_mul, Units.val_one, coe_scaleOrthogonalGL, coe_scaleOrthogonalGL,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
    rw [← hL, glEquiv_symm, hLinv, glEquiv_apply, coe_scaleOrthogonalGL, map_smul,
      LinearMap.smul_apply]
  rcases hξ' with ⟨hcone, hshell⟩
  rw [rotatedOrthantCone_def] at hcone
  rcases hcone with ⟨ω, hω, hω_eq⟩
  rw [mem_sphericalShell_zero_iff] at hshell
  have hnorm_ζ : ‖ζ‖ = s⁻¹ * ‖ξ‖ := by
    dsimp only [ζ]
    rw [glEquiv_apply, coe_scaleOrthogonalGL, map_smul, LinearMap.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), norm_orthogonal_apply]
  refine ⟨?_, ?_⟩
  · rw [rotatedOrthantCone_def]
    refine ⟨s • ω, smul_mem_orthantCone hω hs, ?_⟩
    rw [Submonoid.coe_mul, LinearMap.map_smul,
      show ((M : Matrix (Fin d) (Fin d) ℝ) * (M_ψ : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin ω =
        (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
          ((M_ψ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ω) from by
        ext i
        simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm,
      hω_eq, ← hξ_eq]
  · rw [mem_sphericalShell_zero_iff]
    have hnorm_ξ : ‖ξ‖ = s * ‖ζ‖ := by
      rw [hnorm_ζ, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [hnorm_ξ]
    exact ⟨mul_le_mul_of_nonneg_left hshell.1 hs.le, mul_le_mul_of_nonneg_left hshell.2 hs.le⟩

/-- Cone-annulus localization for directional wavelet scattering filter banks (`Corollary 4.7`):
if $(\psi, \phi)$ is $(a, G)$-admissible with $\mathrm{supp}(\widehat{\psi}) \subseteq
H_{M_\psi}^\rho \cap \mathcal{S}_{a^{-1}, a^{\kappa - 1}}$ ($\kappa \ge 2$, $\rho \in [0, 1)$)
and $(\phi_J, \mathrm{Wav}(\psi, a, G, J))$ is a scattering filter bank, then
$\mathrm{Wav}(\psi, a, G, J)$ satisfies `IsConeAnnulusLocalized` with $\kappa$, $r_k =
a^{k - J - 1}$, $\gamma = a^{-\kappa}$, and $\rho$. -/
theorem isConeAnnulusLocalized_wavelet {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    [IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)]
    (M_ψ : Matrix.orthogonalGroup (Fin d) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {κ : ℕ} (hκ : 2 ≤ κ)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone M_ψ ρ ∩ sphericalShell 0 a⁻¹ (a ^ ((κ : ℤ) - 1))) :
    IsConeAnnulusLocalized (waveletSet ψ a ha G J) κ (fun k ↦ a ^ ((k : ℤ) - J - 1))
      (a ^ (-(κ : ℝ))) ρ := by
  have ha_pos : 0 < a := by linarith
  let r : ℕ → ℝ := fun k ↦ a ^ ((k : ℤ) - J - 1)
  have hr_pos : ∀ j ≥ 1, 0 < r j := fun j _ ↦ zpow_pos ha_pos _
  have hr_mono : StrictMonoOn r (Ici 1) := fun i _ j _ hij ↦
    zpow_lt_zpow_right₀ ha (by omega : (i : ℤ) - J - 1 < (j : ℤ) - J - 1)
  have hγ_ratio : ∀ j : ℕ, r j / r (j + κ) = a ^ (-(κ : ℝ)) := fun j ↦ by
    dsimp only [r]
    rw [← zpow_sub₀ ha_pos.ne',
      show ((j : ℤ) - J - 1) - (((j + κ : ℕ) : ℤ) - J - 1) = -(κ : ℤ) by push_cast; ring,
      ← Real.rpow_intCast a (-(κ : ℤ)), Int.cast_neg, Int.cast_natCast]
  have hγ_eq : a ^ (-(κ : ℝ)) = sInf ((fun j : ℕ ↦ r j / r (j + κ)) '' Ici 1) := by
    have himg : ((fun j : ℕ ↦ r j / r (j + κ)) '' Ici 1) = {a ^ (-(κ : ℝ))} := by
      ext y
      simp only [mem_image, mem_Ici, mem_singleton_iff]
      constructor
      · rintro ⟨j, _, rfl⟩; exact hγ_ratio j
      · rintro rfl; exact ⟨1, le_rfl, hγ_ratio 1⟩
    rw [himg, csInf_singleton]
  have hγ_pos : 0 < a ^ (-(κ : ℝ)) := Real.rpow_pos_of_pos ha_pos _
  have hnotmem : waveletLowPass a ha J φ ∉ waveletSet ψ a ha G J :=
    waveletLowPass_not_mem_waveletSet hadm
  have hinj : Set.InjOn (waveletFilter ψ) (waveletIndexSet a ha G J) :=
    (isScatteringFilterBank_wavelet_iff hadm hnotmem).mp inferInstance
  let Ψpart : ℕ → Set (FilterFun d) := fun k ↦
    {φ' : FilterFun d | ∃ M ∈ G, φ' = waveletFilter ψ
      (scaleOrthogonalGL (a ^ ((k : ℤ) - J)) (zpow_ne_zero _ ha_pos.ne') M)}
  rw [isConeAnnulusLocalized_def]
  refine ⟨hκ, hρ0, hρ1, hr_pos, hr_mono, hγ_eq, hγ_pos, Ψpart, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [Set.disjoint_left]
    rintro φ' ⟨M₁, hM₁, rfl⟩ ⟨M₂, hM₂, heq⟩
    have hL₁ : scaleOrthogonalGL (a ^ ((i : ℤ) - J)) (zpow_ne_zero _ ha_pos.ne') M₁ ∈
        waveletIndexSet a ha G J := by
      rw [waveletIndexSet_def]
      exact ⟨(i : ℤ) - J, by omega, M₁, hM₁, rfl⟩
    have hL₂ : scaleOrthogonalGL (a ^ ((j : ℤ) - J)) (zpow_ne_zero _ ha_pos.ne') M₂ ∈
        waveletIndexSet a ha G J := by
      rw [waveletIndexSet_def]
      exact ⟨(j : ℤ) - J, by omega, M₂, hM₂, rfl⟩
    have hGL := hinj hL₁ hL₂ heq
    have hz := (scaleOrthogonalGL_zpow_inj ha hGL).1
    omega
  · ext φ'
    rw [waveletSet_def, mem_image, mem_iUnion₂]
    constructor
    · rintro ⟨L, hL, rfl⟩
      rw [waveletIndexSet_def] at hL
      rcases hL with ⟨j, hj, M, hM, rfl⟩
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + J by omega)
      have hk1 : 1 ≤ k := by omega
      have hjk : j = (k : ℤ) - J := by omega
      refine ⟨k, mem_Ici.mpr hk1, M, hM, ?_⟩
      subst hjk
      rfl
    · rintro ⟨k, hk, M, hM, rfl⟩
      have hk1 : 1 ≤ k := mem_Ici.mp hk
      exact ⟨scaleOrthogonalGL (a ^ ((k : ℤ) - J)) (zpow_ne_zero _ ha_pos.ne') M,
        by rw [waveletIndexSet_def]; exact ⟨(k : ℤ) - J, by omega, M, hM, rfl⟩, rfl⟩
  · rintro k _ φ' ⟨M, _, rfl⟩
    refine ⟨M * M_ψ, ?_⟩
    have hs := tsupport_fourier_waveletFilter_subset ψ (zpow_pos ha_pos ((k : ℤ) - J)) M M_ψ hsupp
    have hlo : a ^ ((k : ℤ) - J) * a⁻¹ = r k := by
      dsimp only [r]
      rw [← zpow_neg_one, ← zpow_add₀ ha_pos.ne']
      congr 1
    have hhi : a ^ ((k : ℤ) - J) * a ^ ((κ : ℤ) - 1) = r (k + κ) := by
      dsimp only [r]
      rw [← zpow_add₀ ha_pos.ne']
      congr 1
      push_cast
      ring
    rwa [hlo, hhi] at hs

/-- Algebraic identity equating $\alpha(a^{-\kappa}, \rho)$ with
$\sqrt{1 - \frac{4 a^\kappa}{(1 + a^\kappa)^2} (1 - \rho)^2}$ for $a > 0$. -/
theorem decayFactor_wavelet_eq {a : ℝ} (ha : 0 < a) (κ : ℕ) (ρ : ℝ) :
    decayFactor (a ^ (-(κ : ℝ))) ρ =
      Real.sqrt (1 - 4 * a ^ (κ : ℝ) / (1 + a ^ (κ : ℝ)) ^ 2 * (1 - ρ) ^ 2) := by
  rw [decayFactor_def, Real.rpow_neg ha.le]
  congr 2
  have hax : a ^ (κ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [hax]
  ring

/-- General convergence rate for weakly $t^2$-dominated weights on directional wavelet scattering
filter banks (`Corollary 4.7`). -/
theorem wavelet_energyRemainder_order_of_isWeaklyDomWeight {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    [IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)]
    (M_ψ : Matrix.orthogonalGroup (Fin d) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {κ : ℕ} (hκ : 2 ≤ κ)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone M_ψ ρ ∩ sphericalShell 0 a⁻¹ (a ^ ((κ : ℤ) - 1)))
    {ω : ℝ → ℝ} (hdom : IsWeaklyDomWeight 2 ω)
    {f : L2Signal d} (hf : f ∈ decompSpace (waveletSet ψ a ha G J) ω) :
    let α : ℝ := Real.sqrt (1 - 4 * a ^ (κ : ℝ) / (1 + a ^ (κ : ℝ)) ^ 2 * (1 - ρ) ^ 2)
    IsOrderSeq (fun N ↦ energyRemainder (waveletSet ψ a ha G J) N f)
      (fun N ↦ (ω (α ^ (-(N : ℤ)))) ^ (-2 : ℤ)) := by
  have ha_pos : 0 < a := by linarith
  have hloc := isConeAnnulusLocalized_wavelet (ha := ha) (J := J) hadm M_ψ hρ0 hρ1 hκ hsupp
  let η : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * t ^ 2)
  have hη_anti : AntitoneOn η (Ici 0) := fun x hx y _ hxy ↦ by
    dsimp only [η]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2])
  have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t _ ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])⟩
  have hη0 : η 0 = 1 := by simp [η]
  have hg_bd : ∀ ξ : Eucl d, 1 - ‖𝓕 (gaussianKernel d) ξ‖ ^ 2 ≤ (2 * Real.pi) * ‖ξ‖ ^ (2 : ℝ) :=
    fun ξ ↦ by simpa [Real.rpow_two] using one_sub_norm_fourier_gaussianKernel_sq_le d ξ
  have hord := energyRemainder_order_of_isWeaklyDomWeight (waveletLowPass a ha J φ)
    (waveletSet ψ a ha G J) hloc (gaussianKernel d) (integrable_gaussianKernel d)
    (memLp_gaussianKernel d) (gaussianKernel_nonneg d) η hη_anti hη_range hη0
    (norm_fourier_gaussianKernel d) two_pos (by positivity) hg_bd hdom hf
  rwa [decayFactor_wavelet_eq ha_pos κ ρ] at hord

/-- Fractional Sobolev convergence rate for directional wavelet scattering filter banks
(`Corollary 4.7(a)`, `cor: Wavelet decay rates`): for any $s > 0$ and $f \in H^s(\mathbb{R}^d)$,
$W_N[\mathrm{Wav}(\psi, a, G, J)](f) \in \mathcal{O}(\alpha^{2\min\{s, 1\} N})$ where
$\alpha = \sqrt{1 - \frac{4 a^\kappa}{(1 + a^\kappa)^2}(1 - \rho)^2}$. -/
theorem wavelet_energyRemainder_order_sobolevH {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    [IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)]
    (M_ψ : Matrix.orthogonalGroup (Fin d) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {κ : ℕ} (hκ : 2 ≤ κ)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone M_ψ ρ ∩ sphericalShell 0 a⁻¹ (a ^ ((κ : ℤ) - 1)))
    {s : ℝ} (hs : 0 < s) {f : L2Signal d} (hf : f ∈ sobolevH d s) :
    let α : ℝ := Real.sqrt (1 - 4 * a ^ (κ : ℝ) / (1 + a ^ (κ : ℝ)) ^ 2 * (1 - ρ) ^ 2)
    IsOrderSeq (fun N ↦ energyRemainder (waveletSet ψ a ha G J) N f)
      (fun N ↦ α ^ (2 * min s 1 * (N : ℝ))) := by
  have ha_pos : 0 < a := by linarith
  have hloc := isConeAnnulusLocalized_wavelet (ha := ha) (J := J) hadm M_ψ hρ0 hρ1 hκ hsupp
  have hord := energyRemainder_order_sobolevH (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)
    hloc hs hf
  rwa [decayFactor_wavelet_eq ha_pos κ ρ] at hord

/-- Logarithmic Sobolev convergence rate for directional wavelet scattering filter banks
(`Corollary 4.7(b)`, `cor: Wavelet decay rates`): for any $s > 0$ and
$f \in H^s_{\log}(\mathbb{R}^d)$,
$W_N[\mathrm{Wav}(\psi, a, G, J)](f) \in \mathcal{O}(N^{-2 s})$. -/
theorem wavelet_energyRemainder_order_logSobolevH {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    [IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)]
    (M_ψ : Matrix.orthogonalGroup (Fin d) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {κ : ℕ} (hκ : 2 ≤ κ)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone M_ψ ρ ∩ sphericalShell 0 a⁻¹ (a ^ ((κ : ℤ) - 1)))
    {s : ℝ} (hs : 0 < s) {f : L2Signal d} (hf : f ∈ logSobolevH d s) :
    IsOrderSeq (fun N ↦ energyRemainder (waveletSet ψ a ha G J) N f)
      (fun N : ℕ ↦ (N : ℝ) ^ (-2 * s)) :=
  energyRemainder_order_logSobolevH (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)
    (isConeAnnulusLocalized_wavelet (ha := ha) (J := J) hadm M_ψ hρ0 hρ1 hκ hsupp) hs hf

/-- Simplification of the 1D directional wavelet contraction factor at $\kappa = 2$, $\rho = 0$
to $(a^2 - 1) / (a^2 + 1)$ (`Remark 4.8`). -/
theorem decayFactor_wavelet_one_dim_eq {a : ℝ} (ha : 1 < a) :
    Real.sqrt (1 - 4 * a ^ ((2 : ℕ) : ℝ) / (1 + a ^ ((2 : ℕ) : ℝ)) ^ 2 * (1 - 0) ^ 2) =
      (a ^ 2 - 1) / (a ^ 2 + 1) := by
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha.le
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  have hsq : 1 - 4 * a ^ ((2 : ℕ) : ℝ) / (1 + a ^ ((2 : ℕ) : ℝ)) ^ 2 * (1 - 0) ^ 2 =
      ((a ^ 2 - 1) / (a ^ 2 + 1)) ^ 2 := by
    rw [Nat.cast_ofNat, Real.rpow_two]
    field_simp [hden]
    ring
  rw [hsq, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr ha2) (by positivity))]

/-- 1D Sobolev specialization (`Remark 4.8`): for $d = 1$, $\kappa = 2$, and $\rho = 0$, every
$f \in H^s(\mathbb{R})$ ($s > 0$) satisfies
$W_N[\mathrm{Wav}(\psi, a, G, J)](f) \in \mathcal{O}(((a^2 - 1)/(a^2 + 1))^{2\min\{s, 1\} N})$. -/
theorem wavelet_sobolev_decay_one_dim {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)} {J : ℤ} {ψ φ : FilterFun 1}
    (hadm : IsWaveletAdmissible a G ψ φ)
    [IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)]
    (M_ψ : Matrix.orthogonalGroup (Fin 1) ℝ)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone M_ψ 0 ∩ sphericalShell 0 a⁻¹ (a ^ ((2 : ℤ) - 1)))
    {s : ℝ} (hs : 0 < s) {f : L2Signal 1} (hf : f ∈ sobolevH 1 s) :
    IsOrderSeq (fun N ↦ energyRemainder (waveletSet ψ a ha G J) N f)
      (fun N : ℕ ↦ ((a ^ 2 - 1) / (a ^ 2 + 1)) ^ (2 * min s 1 * (N : ℝ))) := by
  have hord := wavelet_energyRemainder_order_sobolevH (ha := ha) (J := J) hadm M_ψ le_rfl
    zero_lt_one le_rfl hsupp hs hf
  rwa [decayFactor_wavelet_one_dim_eq ha] at hord

/-- Density of signals with infinite mixed $(\ell^1, L^2(\mathbb{R}^d))$ scattering norm for any
wavelet-generated scattering filter bank (`Remark 4.9`, first part). -/
theorem dense_not_hasFiniteMixedScatteringNorm_of_isWaveletGenerated {d : ℕ} [NeZero d]
    (χ : FilterFun d) (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ]
    (hwav : IsWaveletGenerated Ψ) :
    Dense {f : L2Signal d | ¬ HasFiniteMixedScatteringNorm Ψ f} := by
  let E : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹ ^ 2
  have hE : IsPosAntitoneNullSeq E := by
    rw [isPosAntitoneNullSeq_iff]
    refine ⟨fun N _ ↦ by positivity, fun m _ n _ hmn ↦ ?_, ?_⟩
    · have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 1))
      exact pow_le_pow_left₀ (by positivity) hinv 2
    · have htend_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [E, zero_pow two_ne_zero] using htend_inv.pow 2
  have hdense := (arbitrarily_slow_of_isWaveletGenerated χ Ψ hwav).2 E hE
  refine hdense.2.mono ?_
  intro f hf hfin
  rw [Set.mem_compl_iff] at hf
  apply hf
  rw [mem_decayRateSet_iff, isOrderSeq_iff]
  rw [hasFiniteMixedScatteringNorm_def] at hfin
  let S : ℝ := ∑' k : ℕ, Real.sqrt (energyRemainder Ψ k f)
  refine ⟨S ^ 2 + 1, by positivity, 1, le_rfl, fun N _ ↦ ?_⟩
  have hmono := antitone_energyRemainder χ Ψ f
  have hsqrt_le : ∀ k ≤ N,
      Real.sqrt (energyRemainder Ψ N f) ≤ Real.sqrt (energyRemainder Ψ k f) := fun k hk ↦
    Real.sqrt_le_sqrt (hmono hk)
  have hsum_le : ((N : ℝ) + 1) * Real.sqrt (energyRemainder Ψ N f) ≤ S := by
    calc ((N : ℝ) + 1) * Real.sqrt (energyRemainder Ψ N f)
        = ∑ _ ∈ Finset.range (N + 1), Real.sqrt (energyRemainder Ψ N f) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ k ∈ Finset.range (N + 1), Real.sqrt (energyRemainder Ψ k f) :=
          Finset.sum_le_sum fun k hk ↦ hsqrt_le k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ ≤ S := hfin.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ Real.sqrt_nonneg _
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hsqrt_bd : Real.sqrt (energyRemainder Ψ N f) ≤ S * ((N : ℝ) + 1)⁻¹ := by
    calc Real.sqrt (energyRemainder Ψ N f)
        = ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * Real.sqrt (energyRemainder Ψ N f)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (N : ℝ) + 1 ≠ 0), one_mul]
      _ ≤ ((N : ℝ) + 1)⁻¹ * S := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = S * ((N : ℝ) + 1)⁻¹ := by ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_bd 2
  rw [Real.sq_sqrt (energyRemainder_nonneg Ψ N f), mul_pow] at hsq
  calc energyRemainder Ψ N f
      ≤ S ^ 2 * E N := hsq
    _ ≤ (S ^ 2 + 1) * E N := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Finiteness of the mixed $(\ell^1, L^2(\mathbb{R}^d))$ scattering norm on logarithmic Sobolev
spaces $H^s_{\log}(\mathbb{R}^d)$ for any $s > 1$ under cone-annulus localization
(`Remark 4.9`, second part). -/
theorem hasFiniteMixedScatteringNorm_of_logSobolevH {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {s : ℝ} (hs : 1 < s) {f : L2Signal d}
    (hf : f ∈ logSobolevH d s) :
    HasFiniteMixedScatteringNorm Ψ f := by
  have hord := energyRemainder_order_logSobolevH χ Ψ hloc (zero_lt_one.trans hs) hf
  rw [isOrderSeq_iff] at hord
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := hord
  rw [hasFiniteMixedScatteringNorm_def, ← summable_nat_add_iff N₀]
  have hsumm_p : Summable (fun n : ℕ ↦ Real.sqrt C * (((n + N₀ : ℕ) : ℝ) ^ s)⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective N₀)).mul_left
      (Real.sqrt C)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun n ↦ ?_) hsumm_p
  have hn_ge : N₀ ≤ n + N₀ := by omega
  have h1 := Real.sqrt_le_sqrt (hbd (n + N₀) hn_ge)
  have hn_pos : (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + N₀)
  have hpow_eq : ((n + N₀ : ℕ) : ℝ) ^ (-2 * s) = ((((n + N₀ : ℕ) : ℝ) ^ s)⁻¹) ^ 2 := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
      Nat.cast_ofNat, show -s * 2 = -2 * s by ring]
  rw [hpow_eq, Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity)] at h1
  exact h1

/-- Finiteness of the mixed $(\ell^1, L^2(\mathbb{R}^d))$ scattering norm on
$H^s_{\log}(\mathbb{R}^d)$ for any $s > 1$ in the directional wavelet setting (`Remark 4.9`,
second part). -/
theorem wavelet_hasFiniteMixedScatteringNorm_of_logSobolevH {d : ℕ} [NeZero d] {a : ℝ} {ha : 1 < a}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} {J : ℤ} {ψ φ : FilterFun d}
    (hadm : IsWaveletAdmissible a G ψ φ)
    [IsScatteringFilterBank (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)]
    (M_ψ : Matrix.orthogonalGroup (Fin d) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {κ : ℕ} (hκ : 2 ≤ κ)
    (hsupp : tsupport (𝓕 (⇑ψ.1)) ⊆
      rotatedOrthantCone M_ψ ρ ∩ sphericalShell 0 a⁻¹ (a ^ ((κ : ℤ) - 1)))
    {s : ℝ} (hs : 1 < s) {f : L2Signal d} (hf : f ∈ logSobolevH d s) :
    HasFiniteMixedScatteringNorm (waveletSet ψ a ha G J) f :=
  hasFiniteMixedScatteringNorm_of_logSobolevH (waveletLowPass a ha J φ) (waveletSet ψ a ha G J)
    (isConeAnnulusLocalized_wavelet (ha := ha) (J := J) hadm M_ψ hρ0 hρ1 hκ hsupp) hs hf

end Papers.arxiv_2406_05121
