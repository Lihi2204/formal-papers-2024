module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Tarable, Laura Dossi, Giuseppe
   Virone, Alessandro Nordio, "IRS Configuration Techniques for Ultra Wideband Signals and THz
   Communications", arXiv:2401.05164 (v1), https://arxiv.org/abs/2401.05164v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2401_05164.RateUpperBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Low-SNR First-Order Rate Expansion (Remark 2)

This module formalizes Remark 2 of Section III of Alberto Tarable, Laura Dossi, Giuseppe Virone,
and Alessandro Nordio, *IRS Configuration Techniques for Ultra Wideband Signals and THz
Communications* (`arXiv:2401.05164v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_05164.remark_2_low_snr_rate_bound`: non-asymptotic quadratic remainder bounds
  for both $R(\boldsymbol{\theta})$ and $B_1 \log(1 + \eta)$ around
  $P^{\mathrm{rx}}(\boldsymbol{\theta}) / N_0$.
* `Papers.arxiv_2401_05164.remark_2_low_snr_rate_asymptotic`: asymptotic first-order expansion
  $R(\boldsymbol{\theta}) = B_1 \log(1 + \eta) + O(\eta^2)$ as $N_0 \to \infty$.
* `Papers.arxiv_2401_05164.remark_2_iSup_low_snr_proxy`: reduction of
  $\sup_{\boldsymbol{\theta}} B_1 \log(1 + P^{\mathrm{rx}}(\boldsymbol{\theta}) / (B_1 N_0))$
  to $B_1 \log(1 + \sup_{\boldsymbol{\theta}} P^{\mathrm{rx}}(\boldsymbol{\theta}) / (N_0 B_1))$.

## Source correspondence

* Section III, Remark 2 (lines 745–750): `remark_2_low_snr_rate_bound`,
  `remark_2_low_snr_rate_asymptotic`, `remark_2_iSup_low_snr_proxy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05164

open MeasureTheory Matrix Complex
open scoped Matrix ComplexOrder

/-! ### Remark 2: Low-SNR First-Order Rate Expansion (lines 745–750) -/

/-- Helper lemma: second-order Taylor lower bound $\eta - \eta^2 / 2 \le \log(1 + \eta)$ for all
$\eta \ge 0$. -/
private theorem sub_sq_div_two_le_log_one_add {η : ℝ} (hη : 0 ≤ η) :
    η - η ^ 2 / 2 ≤ Real.log (1 + η) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hCont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht
    simp only [Set.mem_compl_singleton_iff]
    linarith
  have hHasDeriv : ∀ t > (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t htPos
    have hLog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log (by linarith)
    have hPoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hSq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).fun_pow 2
      have hHalf : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert hSq.div_const 2 using 1
        ring
      exact (hasDerivAt_id t).fun_sub hHalf
    convert hLog.sub hPoly using 1
    field_simp [(by linarith : 1 + t ≠ 0)]
    ring
  have hDiff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    exact (hHasDeriv t ht).differentiableAt.differentiableWithinAt
  have hDerivNonneg : ∀ t ∈ interior (Set.Ici 0), 0 ≤ deriv g t := by
    rw [interior_Ici]
    intro t ht
    have htPos : 0 < t := ht
    rw [(hHasDeriv t htPos).deriv]
    positivity
  have hMono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont hDiff hDerivNonneg
  have h0Le : g 0 ≤ g η := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hη) hη
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0Le
  dsimp [g] at h0Le
  linarith

/-- Helper lemma: the trace of `Q ^ 2` for a positive-semidefinite matrix `Q` has real part equal
to the sum of squares of its eigenvalues. -/
private theorem trace_sq_re_eq_sum_eigenvalues_sq {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) :
    (Q ^ 2).trace.re = ∑ i : Fin M₂, (hQ.1.eigenvalues i) ^ 2 := by
  let U := hQ.1.eigenvectorUnitary
  let D : Matrix (Fin M₂) (Fin M₂) ℂ :=
    Matrix.diagonal (fun i : Fin M₂ ↦ (hQ.1.eigenvalues i : ℂ))
  have hSpec : Q = Unitary.conjStarAlgAut ℂ _ U D := hQ.1.spectral_theorem
  have hSq : Q ^ 2 = Unitary.conjStarAlgAut ℂ _ U (D ^ 2) := by
    conv_lhs => rw [hSpec]
    exact (map_pow (Unitary.conjStarAlgAut ℂ _ U) D 2).symm
  have hTraceConj : (Unitary.conjStarAlgAut ℂ _ U (D ^ 2)).trace = (D ^ 2).trace := by
    rw [Unitary.conjStarAlgAut_apply]
    change ((U : Matrix (Fin M₂) (Fin M₂) ℂ) * D ^ 2 *
      star (U : Matrix (Fin M₂) (Fin M₂) ℂ)).trace = (D ^ 2).trace
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have hDiagSq :
      D ^ 2 = Matrix.diagonal (fun i : Fin M₂ ↦ ((hQ.1.eigenvalues i) ^ 2 : ℂ)) := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal ?_
    ext i
    ring
  rw [hSq, hTraceConj, hDiagSq, Matrix.trace_diagonal]
  simp [← Complex.ofReal_pow]

private theorem trace_sq_re_nonneg_of_posSemidef {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) :
    0 ≤ (Q ^ 2).trace.re := by
  rw [trace_sq_re_eq_sum_eigenvalues_sq hQ]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Helper lemma: pointwise second-order Taylor bounds for
$\log \det(\mathbf{I}_{M_2} + N_0^{-1}\mathbf{Q})$ around $\mathbf{Q} = \mathbf{0}$. -/
private theorem log_det_one_add_inv_smul_bounds {M₂ : ℕ}
    {Q : Matrix (Fin M₂) (Fin M₂) ℂ} (hQ : Q.PosSemidef) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    Q.trace.re / N₀ - (Q ^ 2).trace.re / (2 * N₀ ^ 2) ≤
        Real.log ((1 + ((N₀ : ℂ)⁻¹ • Q)).det.re) ∧
      Real.log ((1 + ((N₀ : ℂ)⁻¹ • Q)).det.re) ≤ Q.trace.re / N₀ := by
  have hLogSum :
      Real.log ((1 + ((N₀ : ℂ)⁻¹ • Q)).det.re) =
        ∑ i : Fin M₂, Real.log (1 + hQ.1.eigenvalues i / N₀) := by
    rw [det_one_add_inv_smul_eq_prod_eigenvalues hQ N₀, Real.log_prod]
    intro i _
    have hPos : 0 < 1 + hQ.1.eigenvalues i / N₀ := by
      have hNonneg : 0 ≤ hQ.1.eigenvalues i / N₀ :=
        div_nonneg (hQ.eigenvalues_nonneg i) hN₀.le
      linarith
    exact hPos.ne'
  rw [hLogSum, trace_re_eq_sum_eigenvalues_psd hQ, trace_sq_re_eq_sum_eigenvalues_sq hQ]
  refine ⟨?_, ?_⟩
  · calc
      (∑ i : Fin M₂, hQ.1.eigenvalues i) / N₀ -
          (∑ i : Fin M₂, (hQ.1.eigenvalues i) ^ 2) / (2 * N₀ ^ 2)
        = ∑ i : Fin M₂,
            (hQ.1.eigenvalues i / N₀ - (hQ.1.eigenvalues i / N₀) ^ 2 / 2) := by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ ∑ i : Fin M₂, Real.log (1 + hQ.1.eigenvalues i / N₀) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact sub_sq_div_two_le_log_one_add (div_nonneg (hQ.eigenvalues_nonneg i) hN₀.le)
  · calc
      ∑ i : Fin M₂, Real.log (1 + hQ.1.eigenvalues i / N₀)
        ≤ ∑ i : Fin M₂, hQ.1.eigenvalues i / N₀ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hPos : 0 < 1 + hQ.1.eigenvalues i / N₀ := by
            have hNonneg : 0 ≤ hQ.1.eigenvalues i / N₀ :=
              div_nonneg (hQ.eigenvalues_nonneg i) hN₀.le
            linarith
          have h := Real.log_le_sub_one_of_pos hPos
          linarith
      _ = (∑ i : Fin M₂, hQ.1.eigenvalues i) / N₀ := by rw [Finset.sum_div]

/-- Remark 2 (lines 745–750): for received SNR $\eta = P^{\mathrm{rx}}(\boldsymbol{\theta}) /
(B_1 N_0) \ge 0$ ($B_1 > 0, N_0 > 0$), both the achievable rate $R(\boldsymbol{\theta})$ and the
leading-order proxy $B_1 \log(1 + \eta)$ lie below $P^{\mathrm{rx}}(\boldsymbol{\theta}) / N_0$
with quadratic remainder bounds
$$|R(\boldsymbol{\theta}) - P^{\mathrm{rx}}(\boldsymbol{\theta}) / N_0| \le
\frac{E_2}{2 N_0^2}, \qquad
|B_1 \log(1 + \eta) - P^{\mathrm{rx}}(\boldsymbol{\theta}) / N_0| \le
\frac{B_1 \eta^2}{2},$$
and hence $|R(\boldsymbol{\theta}) - B_1 \log(1 + \eta)| \le
\max\!\left(\frac{B_1 \eta^2}{2}, \frac{E_2}{2 N_0^2}\right)$, where
$E_2 = \int_{\mathcal{B}} \mathrm{tr}\{\mathbf{Q}(f,\boldsymbol{\theta})^2\}\,\mathrm{d}f$. -/
theorem remark_2_low_snr_rate_bound {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B) {B₁ N₀ : ℝ} (hB₁ : 0 < B₁) (hN₀ : 0 < N₀)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (θ : Fin L → ℝ)
    (hIntRate : IntegrableOn (fun f ↦
      Real.log ((1 + ((N₀ : ℂ)⁻¹ •
        receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)) B)
    (hIntPow : IntegrableOn (fun f ↦
      (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re) B)
    (hIntSq : IntegrableOn (fun f ↦
      ((receivedCovariance (channelMatrix H HBar f θ) (G f)) ^ 2).trace.re) B) :
    let η : ℝ := receivedPower B H HBar G θ / (B₁ * N₀)
    let E₂ : ℝ := ∫ f in B,
      ((receivedCovariance (channelMatrix H HBar f θ) (G f)) ^ 2).trace.re
    0 ≤ η ∧
      0 ≤ E₂ ∧
      achievableRate B N₀ H HBar G θ ≤ receivedPower B H HBar G θ / N₀ ∧
      B₁ * Real.log (1 + η) ≤ receivedPower B H HBar G θ / N₀ ∧
      |achievableRate B N₀ H HBar G θ - receivedPower B H HBar G θ / N₀| ≤
        E₂ / (2 * N₀ ^ 2) ∧
      |B₁ * Real.log (1 + η) - receivedPower B H HBar G θ / N₀| ≤ B₁ * η ^ 2 / 2 ∧
      |achievableRate B N₀ H HBar G θ - B₁ * Real.log (1 + η)| ≤
        max (B₁ * η ^ 2 / 2) (E₂ / (2 * N₀ ^ 2)) := by
  intro η E₂
  have hPowNonneg : 0 ≤ receivedPower B H HBar G θ := receivedPower_nonneg B H HBar G θ hG
  have hEtaNonneg : 0 ≤ η := div_nonneg hPowNonneg (mul_nonneg hB₁.le hN₀.le)
  have hE₂Nonneg : 0 ≤ E₂ :=
    setIntegral_nonneg hB fun f hfB ↦
      trace_sq_re_nonneg_of_posSemidef (posSemidef_receivedCovariance _ (hG f hfB))
  have hB1Eta : B₁ * η = receivedPower B H HBar G θ / N₀ := by
    simp only [η]
    field_simp [hB₁.ne', hN₀.ne']
  have hLogUpper : Real.log (1 + η) ≤ η := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)
    linarith
  have hLogLower : η - η ^ 2 / 2 ≤ Real.log (1 + η) := sub_sq_div_two_le_log_one_add hEtaNonneg
  have hProxyUpper : B₁ * Real.log (1 + η) ≤ receivedPower B H HBar G θ / N₀ := by
    rw [← hB1Eta]
    exact mul_le_mul_of_nonneg_left hLogUpper hB₁.le
  have hProxyErr :
      |B₁ * Real.log (1 + η) - receivedPower B H HBar G θ / N₀| ≤ B₁ * η ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hProxyUpper), neg_sub, ← hB1Eta]
    nlinarith
  have hRateUpper : achievableRate B N₀ H HBar G θ ≤ receivedPower B H HBar G θ / N₀ := by
    have hIntDiv : IntegrableOn (fun f ↦
        (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re / N₀) B :=
      hIntPow.div_const N₀
    have hMono := setIntegral_mono_on hIntRate hIntDiv hB fun f hfB ↦
      (log_det_one_add_inv_smul_bounds (posSemidef_receivedCovariance _ (hG f hfB)) hN₀).2
    rw [achievableRate_def]
    refine hMono.trans_eq ?_
    rw [integral_div, receivedPower_eq_integral]
  have hRateLower :
      receivedPower B H HBar G θ / N₀ - E₂ / (2 * N₀ ^ 2) ≤
        achievableRate B N₀ H HBar G θ := by
    have hIntLhs : IntegrableOn (fun f ↦
        (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re / N₀ -
          ((receivedCovariance (channelMatrix H HBar f θ) (G f)) ^ 2).trace.re /
            (2 * N₀ ^ 2)) B :=
      (hIntPow.div_const N₀).sub (hIntSq.div_const (2 * N₀ ^ 2))
    have hMono := setIntegral_mono_on hIntLhs hIntRate hB fun f hfB ↦
      (log_det_one_add_inv_smul_bounds (posSemidef_receivedCovariance _ (hG f hfB)) hN₀).1
    rw [achievableRate_def]
    refine le_trans (le_of_eq ?_) hMono
    rw [integral_sub (hIntPow.div_const N₀) (hIntSq.div_const (2 * N₀ ^ 2)),
      integral_div, integral_div, receivedPower_eq_integral]
  have hRateErr :
      |achievableRate B N₀ H HBar G θ - receivedPower B H HBar G θ / N₀| ≤
        E₂ / (2 * N₀ ^ 2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hRateUpper), neg_sub]
    linarith
  have hProxyLower :
      receivedPower B H HBar G θ / N₀ - B₁ * η ^ 2 / 2 ≤ B₁ * Real.log (1 + η) := by
    rw [← hB1Eta]
    nlinarith
  have hDiffAbs :
      |achievableRate B N₀ H HBar G θ - B₁ * Real.log (1 + η)| ≤
        max (B₁ * η ^ 2 / 2) (E₂ / (2 * N₀ ^ 2)) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -(E₂ / (2 * N₀ ^ 2)) ≤
          achievableRate B N₀ H HBar G θ - receivedPower B H HBar G θ / N₀ := by linarith
      have h2 : receivedPower B H HBar G θ / N₀ - B₁ * Real.log (1 + η) ≥ 0 := by linarith
      linarith [le_max_right (B₁ * η ^ 2 / 2) (E₂ / (2 * N₀ ^ 2))]
    · have h1 : achievableRate B N₀ H HBar G θ - receivedPower B H HBar G θ / N₀ ≤ 0 := by
        linarith
      have h2 : receivedPower B H HBar G θ / N₀ - B₁ * Real.log (1 + η) ≤ B₁ * η ^ 2 / 2 := by
        linarith
      linarith [le_max_left (B₁ * η ^ 2 / 2) (E₂ / (2 * N₀ ^ 2))]
  exact ⟨hEtaNonneg, hE₂Nonneg, hRateUpper, hProxyUpper, hRateErr, hProxyErr, hDiffAbs⟩

/-- Remark 2 asymptotic form (lines 745–750): as $N_0 \to \infty$ (so $\eta =
P^{\mathrm{rx}}(\boldsymbol{\theta}) / (B_1 N_0) \to 0$),
$$R(\boldsymbol{\theta}) = B_1 \log(1 + \eta) + O(\eta^2).$$ -/
theorem remark_2_low_snr_rate_asymptotic {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B) {B₁ : ℝ} (hB₁ : 0 < B₁)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (θ : Fin L → ℝ)
    (hIntRate : ∀ᶠ N₀ : ℝ in Filter.atTop, IntegrableOn (fun f ↦
      Real.log ((1 + ((N₀ : ℂ)⁻¹ •
        receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)) B)
    (hIntPow : IntegrableOn (fun f ↦
      (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re) B)
    (hIntSq : IntegrableOn (fun f ↦
      ((receivedCovariance (channelMatrix H HBar f θ) (G f)) ^ 2).trace.re) B) :
    (fun N₀ : ℝ ↦
      achievableRate B N₀ H HBar G θ -
        B₁ * Real.log (1 + receivedPower B H HBar G θ / (B₁ * N₀)))
      =O[Filter.atTop]
    (fun N₀ : ℝ ↦ (receivedPower B H HBar G θ / (B₁ * N₀)) ^ 2) := by
  let P : ℝ := receivedPower B H HBar G θ
  let E₂ : ℝ := ∫ f in B,
    ((receivedCovariance (channelMatrix H HBar f θ) (G f)) ^ 2).trace.re
  have hPNonneg : 0 ≤ P := receivedPower_nonneg B H HBar G θ hG
  rcases eq_or_lt_of_le hPNonneg with hPZero | hPPos
  · have hPowAeZero :
        (fun f ↦ (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re)
          =ᵐ[volume.restrict B] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae]
      · simpa [P, receivedPower_eq_integral] using hPZero.symm
      · filter_upwards [ae_restrict_mem hB] with f hfB
        exact trace_receivedCovariance_re_nonneg _ (hG f hfB)
      · exact hIntPow
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N₀ hN₀
    have hRateAeZero :
        (fun f ↦ Real.log ((1 + ((N₀ : ℂ)⁻¹ •
          receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re))
          =ᵐ[volume.restrict B] 0 := by
      filter_upwards [hPowAeZero, ae_restrict_mem hB] with f hfZero hfB
      have hQ := posSemidef_receivedCovariance (channelMatrix H HBar f θ) (hG f hfB)
      have hSumZero : ∑ i : Fin M₂, hQ.1.eigenvalues i = 0 := by
        simpa [trace_re_eq_sum_eigenvalues_psd hQ] using hfZero
      have hEigZero : ∀ i : Fin M₂, hQ.1.eigenvalues i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ hQ.eigenvalues_nonneg j)).mp hSumZero i (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      rw [det_one_add_inv_smul_eq_prod_eigenvalues hQ N₀]
      simp [hEigZero]
    have hRateZero : achievableRate B N₀ H HBar G θ = 0 := by
      rw [achievableRate_def, integral_congr_ae hRateAeZero]
      simp
    have hPZero' : receivedPower B H HBar G θ = 0 := hPZero.symm
    simp [hPZero', hRateZero]
  · let C : ℝ := max (B₁ / 2) (E₂ * (B₁ / P) ^ 2 / 2)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_gt_atTop 0, hIntRate] with N₀ hN₀ hIntN₀
    obtain ⟨_, _, _, _, _, _, hDiff⟩ :=
      remark_2_low_snr_rate_bound B hB hB₁ hN₀ H HBar G hG θ hIntN₀ hIntPow hIntSq
    have hInvSq : 1 / N₀ ^ 2 = (B₁ / P) ^ 2 * (P / (B₁ * N₀)) ^ 2 := by
      field_simp [hB₁.ne', hPPos.ne', hN₀.ne']
    have hE₂Eq : E₂ / (2 * N₀ ^ 2) = (E₂ * (B₁ / P) ^ 2 / 2) * (P / (B₁ * N₀)) ^ 2 := by
      calc
        E₂ / (2 * N₀ ^ 2) = (E₂ / 2) * (1 / N₀ ^ 2) := by ring
        _ = (E₂ / 2) * ((B₁ / P) ^ 2 * (P / (B₁ * N₀)) ^ 2) := by rw [hInvSq]
        _ = (E₂ * (B₁ / P) ^ 2 / 2) * (P / (B₁ * N₀)) ^ 2 := by ring
    have hEtaSqNonneg : 0 ≤ (P / (B₁ * N₀)) ^ 2 := sq_nonneg _
    have hBound :
        max (B₁ * (P / (B₁ * N₀)) ^ 2 / 2) (E₂ / (2 * N₀ ^ 2)) ≤
          C * (P / (B₁ * N₀)) ^ 2 := by
      refine max_le ?_ ?_
      · calc
          B₁ * (P / (B₁ * N₀)) ^ 2 / 2 = (B₁ / 2) * (P / (B₁ * N₀)) ^ 2 := by ring
          _ ≤ C * (P / (B₁ * N₀)) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hEtaSqNonneg
      · rw [hE₂Eq]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hEtaSqNonneg
    have hNorm : ‖(P / (B₁ * N₀)) ^ 2‖ = (P / (B₁ * N₀)) ^ 2 := Real.norm_of_nonneg hEtaSqNonneg
    rw [Real.norm_eq_abs, hNorm]
    exact hDiff.trans hBound

/-- Remark 2 supremum reduction (lines 745–750): maximizing the first-order low-SNR proxy
$B_1 \log(1 + P^{\mathrm{rx}}(\boldsymbol{\theta}) / (B_1 N_0))$ over $\boldsymbol{\theta}$
reduces by monotonicity and continuity to
$B_1 \log(1 + \sup_{\boldsymbol{\theta}} P^{\mathrm{rx}}(\boldsymbol{\theta}) / (N_0 B_1))$,
matching the right-hand side of `eq:upper_bound_rank1` when $B_1$ is the rank-1 bandwidth
measure. -/
theorem remark_2_iSup_low_snr_proxy {M₁ M₂ L : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B) {B₁ N₀ : ℝ} (hB₁ : 0 < B₁) (hN₀ : 0 < N₀)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef)
    (hIntT : ∀ ℓ ℓ' : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B)
    (hIntW : IntegrableOn (fun f ↦ (receivedCovariance (HBar f) (G f)).trace.re) B)
    (hIntQ : ∀ ℓ : Fin L, IntegrableOn (fun f ↦ (H ℓ f * G f * (HBar f)ᴴ).trace) B) :
    (⨆ θ : Fin L → ℝ,
      B₁ * Real.log (1 + receivedPower B H HBar G θ / (B₁ * N₀))) =
    B₁ * Real.log (1 + (⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ) / (N₀ * B₁)) := by
  have hGHerm : ∀ f ∈ B, (G f).IsHermitian := fun f hf ↦ (hG f hf).1
  have hBddPow := bddAbove_range_receivedPower B hB H HBar G hGHerm hIntT hIntW hIntQ
  let P_sup : ℝ := ⨆ θ : Fin L → ℝ, receivedPower B H HBar G θ
  have hPSupNonneg : 0 ≤ P_sup :=
    (receivedPower_nonneg B H HBar G default hG).trans (le_ciSup hBddPow default)
  let φ : ℝ → ℝ := fun x ↦ B₁ * Real.log (1 + x / (B₁ * N₀))
  have hMono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → φ x ≤ φ y := by
    intro x y hx hxy
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hB₁.le
    · have : 0 ≤ x / (B₁ * N₀) := div_nonneg hx (mul_nonneg hB₁.le hN₀.le)
      linarith
    · exact add_le_add_right (div_le_div_of_nonneg_right hxy (mul_nonneg hB₁.le hN₀.le)) 1
  have hLe : (⨆ θ : Fin L → ℝ, φ (receivedPower B H HBar G θ)) ≤ φ P_sup := by
    refine ciSup_le fun θ ↦ ?_
    exact hMono (receivedPower_nonneg B H HBar G θ hG) (le_ciSup hBddPow θ)
  have hGe : φ P_sup ≤ ⨆ θ : Fin L → ℝ, φ (receivedPower B H HBar G θ) := by
    have hBddPhi : BddAbove (Set.range fun θ : Fin L → ℝ ↦ φ (receivedPower B H HBar G θ)) := by
      refine ⟨φ P_sup, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact hMono (receivedPower_nonneg B H HBar G θ hG) (le_ciSup hBddPow θ)
    have hCont : ContinuousAt φ P_sup := by
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.log ?_ ?_)
      · exact continuousAt_const.add (continuousAt_id.div_const _)
      · have : 0 ≤ P_sup / (B₁ * N₀) := div_nonneg hPSupNonneg (mul_nonneg hB₁.le hN₀.le)
        linarith
    refine le_of_forall_lt fun y hy ↦ ?_
    have hOpen : {x : ℝ | y < φ x} ∈ nhds P_sup :=
      hCont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hy)
    obtain ⟨δ, hδPos, hδ⟩ := Metric.mem_nhds_iff.mp hOpen
    rcases eq_or_lt_of_le hPSupNonneg with hZero | hPos
    · have hPhi0 : φ 0 = 0 := by simp [φ]
      have hyNeg : y < 0 := by simpa [P_sup, ← hZero, hPhi0] using hy
      have hNonneg : 0 ≤ φ (receivedPower B H HBar G default) := by
        refine mul_nonneg hB₁.le (Real.log_nonneg ?_)
        have : 0 ≤ receivedPower B H HBar G default / (B₁ * N₀) :=
          div_nonneg (receivedPower_nonneg B H HBar G default hG) (mul_nonneg hB₁.le hN₀.le)
        linarith
      exact lt_of_lt_of_le (lt_of_lt_of_le hyNeg hNonneg) (le_ciSup hBddPhi default)
    · obtain ⟨θ, hθ⟩ := exists_lt_of_lt_ciSup (show P_sup - δ < P_sup by linarith)
      have hLeSup : receivedPower B H HBar G θ ≤ P_sup := le_ciSup hBddPow θ
      have hDist : dist (receivedPower B H HBar G θ) P_sup < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hLeSup), neg_sub]
        linarith
      have hyLt : y < φ (receivedPower B H HBar G θ) := hδ hDist
      exact lt_of_lt_of_le hyLt (le_ciSup hBddPhi θ)
  simpa [φ, P_sup, mul_comm B₁ N₀] using le_antisymm hLe hGe

end Papers.arxiv_2401_05164
