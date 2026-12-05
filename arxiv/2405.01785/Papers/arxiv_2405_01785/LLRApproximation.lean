module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ticao Zhang, Dennis Hui, Mehrnaz Afshang,
   Mohammad Mozaffari, "Towards Green Communication: Soft Decoding Scheme for OOK Signals in
   Zero-Energy Devices", arXiv:2405.01785 (v1), https://arxiv.org/abs/2405.01785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01785.BesselBounds
public import Papers.arxiv_2405_01785.ChannelLaw
public import Papers.arxiv_2405_01785.ExactLLR

/-!
# Low-Complexity LLR Approximations, Hard-Decision LLR, and Block-Fading Decoding

This module formalizes Propositions 1 and 2, the hard-decision LLR (Equations (8)–(10) in
Section II-C), and the block-fading, interleaving, and intended-domain non-vacuity properties from
Section III of
Ticao Zhang, Dennis Hui, Mehrnaz Afshang, and Mohammad Mozaffari,
*Towards Green Communication: Soft Decoding Scheme for OOK Signals in Zero-Energy Devices*,
`arXiv:2405.01785v1`.

## Mathematical overview

1. **Proposition 1 (`\label{eq:LLR_p1}`, Equation (8))**:
   - Replacing $\log(I_0(x))$ by its leading term $x = \frac{2\|r_i(t)\|\|h_i\|}{\sigma^2}$ in
     Theorem 1 (`exactLLR`) yields the first low-complexity LLR approximation
     `approxLLRScaled` (`approxLLRScaled_eq_sum_sub_sum`), with exact residual decomposition
     `exactLLR_sub_approxLLRScaled_eq` and quantitative bound
     `abs_exactLLR_sub_approxLLRScaled_le`.
   - In the high-SNR limit $\sigma \to 0^+$, `exactLLR` converges to `approxLLRScaled` in normalized
     scale (`tendsto_exactLLR_div_scale`) and in relative ratio
     (`tendsto_exactLLR_div_approxLLRScaled`), while the additive residual
     `exactLLR σ h r - approxLLRScaled σ h r` converges to the finite log-envelope limit
     $\frac{1}{2}\left(\sum_{t=T+1}^{2T}\log\|r_i(t)\| - \sum_{t=1}^T\log\|r_i(t)\|\right)$
     due to cancellation of $-\frac{1}{2}\log(4\pi\|h_i\|/\sigma^2)$ across the two Manchester
     half-periods (`tendsto_exactLLR_sub_approxLLRScaled`).

2. **Proposition 2 (Equation (9)) and block-fading metric invariance**:
   - Factoring out the positive channel-to-noise scale factor $\frac{2\|h_i\|}{\sigma^2}$ yields the
     channel-free envelope-difference LLR approximation `approxLLRUnscaled`
     (`approxLLRScaled_eq_mul_approxLLRUnscaled`), which preserves sign thresholds
     (`approxLLRScaled_nonneg_iff`, `approxLLRScaled_pos_iff`) and linear codeword correlation
     orderings across any constant-fading block (`blockFading_metric_le_iff`).

3. **Hard-decision LLR (Equation (10)), interleaving, and Section III non-vacuity**:
   - `hardLLR` agrees in decision threshold with `approxLLRUnscaled` and `approxLLRScaled` for any
     sample count $T$, and with `exactLLR` at $T = 1$ (`exactLLR_one_nonneg_iff_hardLLR_eq_one`).
   - De-interleaving per-bit LLRs recovers the original bit-order LLRs (`deinterleave_exactLLR`,
     `deinterleave_approxLLRUnscaled`), and `sectionIII_T2_intendedDomain_nonvacuity` verifies joint
     positivity and consistency on a concrete $T = 2$ intended-domain instance from Section III.

## Main declarations

* `Papers.arxiv_2405_01785.approxLLRScaled`,
  `Papers.arxiv_2405_01785.approxLLRUnscaled`,
  `Papers.arxiv_2405_01785.hardLLR`,
  `Papers.arxiv_2405_01785.approxLLRScaled_eq_sum_sub_sum`,
  `Papers.arxiv_2405_01785.exactLLR_sub_approxLLRScaled_eq`,
  `Papers.arxiv_2405_01785.abs_exactLLR_sub_approxLLRScaled_le`,
  `Papers.arxiv_2405_01785.tendsto_exactLLR_div_scale`,
  `Papers.arxiv_2405_01785.tendsto_exactLLR_div_approxLLRScaled`,
  `Papers.arxiv_2405_01785.tendsto_exactLLR_sub_approxLLRScaled`,
  `Papers.arxiv_2405_01785.approxLLRScaled_eq_mul_approxLLRUnscaled`,
  `Papers.arxiv_2405_01785.approxLLRScaled_nonneg_iff`,
  `Papers.arxiv_2405_01785.approxLLRScaled_pos_iff`,
  `Papers.arxiv_2405_01785.blockFading_metric_le_iff`,
  `Papers.arxiv_2405_01785.hardLLR_eq_one_iff_approxLLRUnscaled_nonneg`,
  `Papers.arxiv_2405_01785.hardLLR_eq_one_iff_approxLLRScaled_nonneg`,
  `Papers.arxiv_2405_01785.exactLLR_one_nonneg_iff_hardLLR_eq_one`,
  `Papers.arxiv_2405_01785.deinterleave_exactLLR`,
  `Papers.arxiv_2405_01785.deinterleave_approxLLRUnscaled`,
  `Papers.arxiv_2405_01785.sectionIII_T2_intendedDomain_nonvacuity`.

## Source correspondence

* `main.tex` (`arXiv:2405.01785v1`):
  - Section II-C, Proposition 1, Equation (8), lines 299–306:
    `approxLLRScaled`, `approxLLRScaled_eq_sum_sub_sum`, `exactLLR_sub_approxLLRScaled_eq`,
    `abs_exactLLR_sub_approxLLRScaled_le`, `tendsto_exactLLR_div_scale`,
    `tendsto_exactLLR_div_approxLLRScaled`, `tendsto_exactLLR_sub_approxLLRScaled`.
  - Section II-C, Proposition 2, Equation (9), lines 308–316: `approxLLRUnscaled`,
    `approxLLRScaled_eq_mul_approxLLRUnscaled`, `approxLLRScaled_nonneg_iff`,
    `approxLLRScaled_pos_iff`, `blockFading_metric_le_iff`.
  - Section II-C, Equation (10), lines 317–325: `hardLLR`,
    `hardLLR_eq_one_iff_approxLLRUnscaled_nonneg`, `hardLLR_eq_one_iff_approxLLRScaled_nonneg`,
    `exactLLR_one_nonneg_iff_hardLLR_eq_one`.
  - Section III, lines 410–479: `deinterleave_exactLLR`, `deinterleave_approxLLRUnscaled`,
    `sectionIII_T2_intendedDomain_nonvacuity`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01785

open Set

noncomputable section

/-! ### Propositions 1 and 2: Low-Complexity LLR Approximations and Hard-Decision LLR -/

/-- First low-complexity LLR approximation from Proposition 1 (Equation (8) `\label{eq:LLR_p1}`,
line 302):
$\mathrm{LLR}_i^{(1)} = \frac{2\|h_i\|}{\sigma^2}
\left(\sum_{t=1}^T \|r_i(t)\| - \sum_{t=T+1}^{2T} \|r_i(t)\|\right)$. -/
def approxLLRScaled {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) : ℝ :=
  (2 * ‖h‖ / σ ^ 2) *
    ((∑ t : Fin T, ‖r (firstHalfIdx t)‖) - (∑ t : Fin T, ‖r (secondHalfIdx t)‖))

/-- Second (scale-free) low-complexity LLR approximation for block fading channels from
Proposition 2 (Equation (9), line 313):
$\mathrm{LLR}_i^{(2)} = \sum_{t=1}^T \|r_i(t)\| - \sum_{t=T+1}^{2T} \|r_i(t)\|$. -/
def approxLLRUnscaled {T : ℕ} (r : Fin (2 * T) → ℂ) : ℝ :=
  (∑ t : Fin T, ‖r (firstHalfIdx t)‖) - (∑ t : Fin T, ‖r (secondHalfIdx t)‖)

/-- Hard-decision LLR from Equation (10) (lines 318–325):
$\mathrm{LLR}_i^{\mathrm{hard}} = 1$ if $\sum_{t=1}^T \|r_i(t)\| \ge \sum_{t=T+1}^{2T} \|r_i(t)\|$
and $-1$ otherwise. -/
def hardLLR {T : ℕ} (r : Fin (2 * T) → ℂ) : ℝ :=
  if (∑ t : Fin T, ‖r (secondHalfIdx t)‖) ≤ (∑ t : Fin T, ‖r (firstHalfIdx t)‖) then 1 else -1

/-- Proposition 1 derivation identity (Equation (8) `\label{eq:LLR_p1}`, lines 296–305):
replacing $\log I_0(x)$ by its leading linear term $x = \frac{2\|r_i(t)\|\|h_i\|}{\sigma^2}$ in each
summand of `exactLLR` (Theorem 1) yields `approxLLRScaled σ h r`. -/
theorem approxLLRScaled_eq_sum_sub_sum {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    (∑ t : Fin T, 2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2) -
        (∑ t : Fin T, 2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2) =
      approxLLRScaled σ h r := by
  unfold approxLLRScaled
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Exact residual decomposition between the exact Bessel LLR (`exactLLR`, Theorem 1) and the
first low-complexity approximation (`approxLLRScaled`, Proposition 1) in terms of the per-sample
logarithmic Bessel residuals $\log I_0(x) - x$. -/
theorem exactLLR_sub_approxLLRScaled_eq {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    exactLLR σ h r - approxLLRScaled σ h r =
      (∑ t : Fin T,
        (Real.log (Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)) -
          2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)) -
      (∑ t : Fin T,
        (Real.log (Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)) -
          2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)) := by
  rw [← approxLLRScaled_eq_sum_sub_sum, exactLLR_def]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Quantitative error bound on `|exactLLR σ h r - approxLLRScaled σ h r|` in terms of the
per-sample Bessel approximation residuals $x_t - \log I_0(x_t) \ge 0$ (Proposition 1). -/
theorem abs_exactLLR_sub_approxLLRScaled_le {T : ℕ} (σ : ℝ) (h : ℂ) (r : Fin (2 * T) → ℂ) :
    |exactLLR σ h r - approxLLRScaled σ h r| ≤
      (∑ t : Fin T,
        (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2 -
          Real.log (Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)))) +
      (∑ t : Fin T,
        (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2 -
          Real.log (Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)))) := by
  rw [exactLLR_sub_approxLLRScaled_eq]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    have hle :=
      log_besselI_zero_le_self (by positivity : 0 ≤ 2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    have hle :=
      log_besselI_zero_le_self (by positivity : 0 ≤ 2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

private theorem tendsto_snrScale_atTop {h : ℂ} (hh : h ≠ 0) :
    Filter.Tendsto (fun σ : ℝ ↦ 2 * ‖h‖ / σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hsq : Filter.Tendsto (fun σ : ℝ ↦ σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun σ : ℝ ↦ σ ^ 2) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact sq_pos_of_pos hσ
  have hinv : Filter.Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hpos : 0 < 2 * ‖h‖ := by
    have : 0 < ‖h‖ := norm_pos_iff.mpr hh
    positivity
  simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hpos hinv

private theorem tendsto_log_besselI_zero_mul_div {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun γ : ℝ ↦ Real.log (Real.besselI 0 (γ * a)) / γ)
      Filter.atTop (nhds a) := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp only [mul_zero, Real.besselI_zero, ↓reduceIte, Real.log_one, zero_div]
    exact tendsto_const_nhds
  · have hscale : Filter.Tendsto (fun γ : ℝ ↦ γ * a) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id
    have hlim : Filter.Tendsto
        (fun γ : ℝ ↦ a * (Real.log (Real.besselI 0 (γ * a)) / (γ * a)))
        Filter.atTop (nhds (a * 1)) :=
      (tendsto_log_besselI_zero_div_self.comp hscale).const_mul a
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    field_simp [hpos.ne', hγ.ne']

/-- High-SNR scale-normalized convergence for Proposition 1: for any nonzero channel coefficient
$h \ne 0$ and any received sample vector $r$, dividing the exact Bessel LLR by the channel-to-noise
scale factor $2\|h\|/\sigma^2$ converges to the unscaled envelope difference `approxLLRUnscaled r`
as $\sigma \to 0^+$. -/
theorem tendsto_exactLLR_div_scale {T : ℕ} {h : ℂ} (hh : h ≠ 0) (r : Fin (2 * T) → ℂ) :
    Filter.Tendsto (fun σ : ℝ ↦ exactLLR σ h r / (2 * ‖h‖ / σ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (approxLLRUnscaled r)) := by
  have h1 : Filter.Tendsto
      (fun γ : ℝ ↦ ∑ t : Fin T, Real.log (Real.besselI 0 (γ * ‖r (firstHalfIdx t)‖)) / γ)
      Filter.atTop (nhds (∑ t : Fin T, ‖r (firstHalfIdx t)‖)) :=
    tendsto_finsetSum _ fun t _ ↦ tendsto_log_besselI_zero_mul_div (norm_nonneg _)
  have h2 : Filter.Tendsto
      (fun γ : ℝ ↦ ∑ t : Fin T, Real.log (Real.besselI 0 (γ * ‖r (secondHalfIdx t)‖)) / γ)
      Filter.atTop (nhds (∑ t : Fin T, ‖r (secondHalfIdx t)‖)) :=
    tendsto_finsetSum _ fun t _ ↦ tendsto_log_besselI_zero_mul_div (norm_nonneg _)
  have hlim := (h1.sub h2).comp (tendsto_snrScale_atTop hh)
  refine hlim.congr fun σ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [exactLLR_def, sub_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ ?_ <;>
    rw [show (2 * ‖h‖ / σ ^ 2) * ‖r _‖ = 2 * ‖r _‖ * ‖h‖ / σ ^ 2 by ring]

/-- High-SNR relative convergence for Proposition 1: whenever $h \ne 0$ and
`approxLLRUnscaled r ≠ 0`, the ratio `exactLLR σ h r / approxLLRScaled σ h r` converges to `1`
as $\sigma \to 0^+$. -/
theorem tendsto_exactLLR_div_approxLLRScaled {T : ℕ} {h : ℂ} (hh : h ≠ 0)
    {r : Fin (2 * T) → ℂ} (hr : approxLLRUnscaled r ≠ 0) :
    Filter.Tendsto (fun σ : ℝ ↦ exactLLR σ h r / approxLLRScaled σ h r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlim := (tendsto_exactLLR_div_scale hh r).div_const (approxLLRUnscaled r)
  rw [div_self hr] at hlim
  refine hlim.congr fun σ ↦ ?_
  change exactLLR σ h r / (2 * ‖h‖ / σ ^ 2) / approxLLRUnscaled r =
    exactLLR σ h r / ((2 * ‖h‖ / σ ^ 2) * approxLLRUnscaled r)
  rw [div_mul_eq_div_div]

private theorem tendsto_log_besselI_zero_mul_sub_add_half_log {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun γ : ℝ ↦
        Real.log (Real.besselI 0 (γ * a)) - γ * a + (1 / 2) * Real.log (2 * Real.pi * γ))
      Filter.atTop (nhds (-(1 / 2) * Real.log a)) := by
  have hscale : Filter.Tendsto (fun γ : ℝ ↦ γ * a) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const ha Filter.tendsto_id
  have hlim :=
    (tendsto_log_besselI_zero_sub_laplace.comp hscale).sub_const ((1 / 2 : ℝ) * Real.log a)
  rw [zero_sub, ← neg_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  dsimp only [Function.comp_apply]
  have hmul : 2 * Real.pi * (γ * a) = (2 * Real.pi * γ) * a := by ring
  rw [hmul, Real.log_mul (by positivity) ha.ne']
  ring

/-- High-SNR additive residual limit for Proposition 1: when $h \ne 0$ and every received sample is
nonzero, the $-\frac{1}{2}\log(4\pi\|h\|/\sigma^2)$ Laplace logarithmic terms cancel identically
across the two Manchester half-periods, and `exactLLR σ h r - approxLLRScaled σ h r` converges as
$\sigma \to 0^+$ to the finite log-envelope difference
$\frac{1}{2}\left(\sum_{t=T+1}^{2T}\log\|r(t)\| - \sum_{t=1}^T\log\|r(t)\|\right)$. -/
theorem tendsto_exactLLR_sub_approxLLRScaled {T : ℕ} {h : ℂ} (hh : h ≠ 0)
    {r : Fin (2 * T) → ℂ} (hr : ∀ s : Fin (2 * T), r s ≠ 0) :
    Filter.Tendsto (fun σ : ℝ ↦ exactLLR σ h r - approxLLRScaled σ h r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) *
        ((∑ t : Fin T, Real.log ‖r (secondHalfIdx t)‖) -
          (∑ t : Fin T, Real.log ‖r (firstHalfIdx t)‖)))) := by
  have h1 : Filter.Tendsto
      (fun γ : ℝ ↦
        ∑ t : Fin T,
          (Real.log (Real.besselI 0 (γ * ‖r (firstHalfIdx t)‖)) - γ * ‖r (firstHalfIdx t)‖ +
            (1 / 2) * Real.log (2 * Real.pi * γ)))
      Filter.atTop (nhds (∑ t : Fin T, -(1 / 2 : ℝ) * Real.log ‖r (firstHalfIdx t)‖)) :=
    tendsto_finsetSum _ fun t _ ↦
      tendsto_log_besselI_zero_mul_sub_add_half_log (norm_pos_iff.mpr (hr (firstHalfIdx t)))
  have h2 : Filter.Tendsto
      (fun γ : ℝ ↦
        ∑ t : Fin T,
          (Real.log (Real.besselI 0 (γ * ‖r (secondHalfIdx t)‖)) - γ * ‖r (secondHalfIdx t)‖ +
            (1 / 2) * Real.log (2 * Real.pi * γ)))
      Filter.atTop (nhds (∑ t : Fin T, -(1 / 2 : ℝ) * Real.log ‖r (secondHalfIdx t)‖)) :=
    tendsto_finsetSum _ fun t _ ↦
      tendsto_log_besselI_zero_mul_sub_add_half_log (norm_pos_iff.mpr (hr (secondHalfIdx t)))
  have hlim_eq :
      (∑ t : Fin T, -(1 / 2 : ℝ) * Real.log ‖r (firstHalfIdx t)‖) -
          (∑ t : Fin T, -(1 / 2 : ℝ) * Real.log ‖r (secondHalfIdx t)‖) =
        (1 / 2 : ℝ) *
          ((∑ t : Fin T, Real.log ‖r (secondHalfIdx t)‖) -
            (∑ t : Fin T, Real.log ‖r (firstHalfIdx t)‖)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hlim := (h1.sub h2).comp (tendsto_snrScale_atTop hh)
  rw [hlim_eq] at hlim
  refine hlim.congr fun σ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [exactLLR_sub_approxLLRScaled_eq]
  simp only [Finset.sum_add_distrib]
  have hfirst :
      (∑ t : Fin T,
        (Real.log (Real.besselI 0 ((2 * ‖h‖ / σ ^ 2) * ‖r (firstHalfIdx t)‖)) -
          (2 * ‖h‖ / σ ^ 2) * ‖r (firstHalfIdx t)‖)) =
      (∑ t : Fin T,
        (Real.log (Real.besselI 0 (2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)) -
          2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2)) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [show (2 * ‖h‖ / σ ^ 2) * ‖r (firstHalfIdx t)‖ =
        2 * ‖r (firstHalfIdx t)‖ * ‖h‖ / σ ^ 2 by ring]
  have hsecond :
      (∑ t : Fin T,
        (Real.log (Real.besselI 0 ((2 * ‖h‖ / σ ^ 2) * ‖r (secondHalfIdx t)‖)) -
          (2 * ‖h‖ / σ ^ 2) * ‖r (secondHalfIdx t)‖)) =
      (∑ t : Fin T,
        (Real.log (Real.besselI 0 (2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)) -
          2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2)) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [show (2 * ‖h‖ / σ ^ 2) * ‖r (secondHalfIdx t)‖ =
        2 * ‖r (secondHalfIdx t)‖ * ‖h‖ / σ ^ 2 by ring]
  rw [hfirst, hsecond]
  ring

/-- Proposition 2 scaling factorization (Section II-C, lines 308–315): `approxLLRScaled` factors as
the channel-to-noise scale factor $\frac{2\|h_i\|}{\sigma^2}$ times the channel-independent
envelope-difference metric `approxLLRUnscaled`. -/
theorem approxLLRScaled_eq_mul_approxLLRUnscaled {T : ℕ} (σ : ℝ) (h : ℂ)
    (r : Fin (2 * T) → ℂ) :
    approxLLRScaled σ h r = (2 * ‖h‖ / σ ^ 2) * approxLLRUnscaled r := rfl

/-- Sign equivalence of Proposition 1 and Proposition 2 LLR approximations for $\sigma \ne 0$ and
$h \ne 0$: $\mathrm{LLR}_i^{(1)} \ge 0 \iff \mathrm{LLR}_i^{(2)} \ge 0$. -/
theorem approxLLRScaled_nonneg_iff {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {h : ℂ} (hh : h ≠ 0)
    (r : Fin (2 * T) → ℂ) :
    0 ≤ approxLLRScaled σ h r ↔ 0 ≤ approxLLRUnscaled r := by
  have hc : 0 < 2 * ‖h‖ / σ ^ 2 := by
    have : 0 < ‖h‖ := norm_pos_iff.mpr hh
    positivity
  rw [approxLLRScaled_eq_mul_approxLLRUnscaled, mul_nonneg_iff_of_pos_left hc]

/-- Strict sign equivalence of Proposition 1 and Proposition 2 LLR approximations for $\sigma \ne 0$
and $h \ne 0$: $\mathrm{LLR}_i^{(1)} > 0 \iff \mathrm{LLR}_i^{(2)} > 0$. -/
theorem approxLLRScaled_pos_iff {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {h : ℂ} (hh : h ≠ 0)
    (r : Fin (2 * T) → ℂ) :
    0 < approxLLRScaled σ h r ↔ 0 < approxLLRUnscaled r := by
  have hc : 0 < 2 * ‖h‖ / σ ^ 2 := by
    have : 0 < ‖h‖ := norm_pos_iff.mpr hh
    positivity
  rw [approxLLRScaled_eq_mul_approxLLRUnscaled, mul_pos_iff_of_pos_left hc]

/-- Block-fading soft-decoding metric invariance (Proposition 2, lines 308–316): when the channel
$h_i = h_0 \ne 0$ and noise variance $\sigma^2 > 0$ remain constant across an $M$-bit fading block,
comparing the linear soft correlation $\sum_{i=1}^M w_i \, \mathrm{LLR}_i$ of any two candidate
codeword weight vectors $w^{(1)}, w^{(2)} : \mathrm{Fin}\; M \to \mathbb{R}$ under Proposition 1 is
equivalent to comparing them under the channel-free Proposition 2 metric. -/
theorem blockFading_metric_le_iff {M T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {h₀ : ℂ} (hh₀ : h₀ ≠ 0)
    (r : Fin M → Fin (2 * T) → ℂ) (w₁ w₂ : Fin M → ℝ) :
    (∑ i : Fin M, w₁ i * approxLLRScaled σ h₀ (r i)) ≤
        (∑ i : Fin M, w₂ i * approxLLRScaled σ h₀ (r i)) ↔
      (∑ i : Fin M, w₁ i * approxLLRUnscaled (r i)) ≤
        (∑ i : Fin M, w₂ i * approxLLRUnscaled (r i)) := by
  have hc : 0 < 2 * ‖h₀‖ / σ ^ 2 := by
    have : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀
    positivity
  have hsum : ∀ w : Fin M → ℝ,
      (∑ i : Fin M, w i * approxLLRScaled σ h₀ (r i)) =
        (2 * ‖h₀‖ / σ ^ 2) * ∑ i : Fin M, w i * approxLLRUnscaled (r i) := fun w ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [approxLLRScaled_eq_mul_approxLLRUnscaled]
    ring
  rw [hsum w₁, hsum w₂, mul_le_mul_iff_right₀ hc]

/-- Consistency between the hard-decision LLR (Equation (10)) and the Proposition 2 unscaled LLR
approximation (Equation (9)):
$\mathrm{LLR}_i^{\mathrm{hard}} = 1 \iff \mathrm{LLR}_i^{(2)} \ge 0$. -/
theorem hardLLR_eq_one_iff_approxLLRUnscaled_nonneg {T : ℕ} (r : Fin (2 * T) → ℂ) :
    hardLLR r = 1 ↔ 0 ≤ approxLLRUnscaled r := by
  unfold hardLLR approxLLRUnscaled
  split_ifs with h
  · simp [sub_nonneg, h]
  · refine ⟨fun h1 ↦ absurd h1 (by norm_num), fun hle ↦ absurd (sub_nonneg.mp hle) h⟩

/-- Consistency between the hard-decision LLR (Equation (10)) and the Proposition 1 scaled LLR
approximation (Equation (8)) for $\sigma \ne 0$ and $h \ne 0$. -/
theorem hardLLR_eq_one_iff_approxLLRScaled_nonneg {T : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {h : ℂ}
    (hh : h ≠ 0) (r : Fin (2 * T) → ℂ) :
    hardLLR r = 1 ↔ 0 ≤ approxLLRScaled σ h r := by
  rw [hardLLR_eq_one_iff_approxLLRUnscaled_nonneg, approxLLRScaled_nonneg_iff hσ hh]

/-- For $T = 1$, $\sigma \ne 0$, and $h \ne 0$, the exact Bessel LLR of Theorem 1 has the same
nonnegativity threshold as both low-complexity approximations and the hard-decision detector:
$0 \le \mathrm{exactLLR}\; \sigma\; h\; r \iff \mathrm{hardLLR}\; r = 1$. -/
theorem exactLLR_one_nonneg_iff_hardLLR_eq_one {σ : ℝ} (hσ : σ ≠ 0) {h : ℂ} (hh : h ≠ 0)
    (r : Fin (2 * 1) → ℂ) :
    0 ≤ exactLLR σ h r ↔ hardLLR r = 1 := by
  rw [hardLLR_eq_one_iff_approxLLRScaled_nonneg hσ hh, ← approxLLRScaled_eq_sum_sub_sum,
    exactLLR_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    sub_nonneg, sub_nonneg]
  let x₁ : ℝ := 2 * ‖r (firstHalfIdx 0)‖ * ‖h‖ / σ ^ 2
  let x₂ : ℝ := 2 * ‖r (secondHalfIdx 0)‖ * ‖h‖ / σ ^ 2
  have hx₁ : 0 ≤ x₁ := by positivity
  have hx₂ : 0 ≤ x₂ := by positivity
  rw [Real.log_le_log_iff (Real.besselI_zero_left_pos x₂) (Real.besselI_zero_left_pos x₁)]
  exact besselI_zero_strictMonoOn_Ici.le_iff_le hx₂ hx₁

/-- De-interleaving the per-bit exact LLRs computed on an interleaved fading block recovers the
exact LLRs of the original bit positions (Figure 1 `\label{fig:model}` and Section III-B). -/
theorem deinterleave_exactLLR {M T : ℕ} (perm : Equiv.Perm (Fin M)) (σ : ℝ) (h : Fin M → ℂ)
    (r : Fin M → Fin (2 * T) → ℂ) (i : Fin M) :
    deinterleave perm (fun k ↦ exactLLR σ (interleave perm h k) (interleave perm r k)) i =
      exactLLR σ (h i) (r i) := by
  simp

/-- De-interleaving the per-bit unscaled approximate LLRs recovers the unscaled approximate LLRs of
the original bit positions (Figure 1 `\label{fig:model}` and Section III-B). -/
theorem deinterleave_approxLLRUnscaled {M T : ℕ} (perm : Equiv.Perm (Fin M))
    (r : Fin M → Fin (2 * T) → ℂ) (i : Fin M) :
    deinterleave perm (fun k ↦ approxLLRUnscaled (interleave perm r k)) i =
      approxLLRUnscaled (r i) := by
  simp

/-! ### Concrete Intended-Domain Non-Vacuity Verification (Section III Simulation Regime) -/

/-- Concrete intended-domain non-vacuity check in the paper's Section III regime ($T = 2$ samples
per half-period, noisy reception of a transmitted bit ``1'' over an AWGN channel $h = 1$,
$\sigma = 1$ with nonzero noise samples $n_0(s) = 1/4$): every received sample is nonzero, both
conditional $2T$-sample amplitude laws are genuine probability measures, the true Rician/Rayleigh
posterior LLR and planar posterior LLR both equal `exactLLR`, and the exact, scaled approximate,
unscaled approximate, and hard-decision LLRs are all strictly positive and jointly consistent. -/
theorem sectionIII_T2_intendedDomain_nonvacuity :
    ∃ (σ : ℝ) (h : ℂ) (r : Fin (2 * 2) → ℂ),
      0 < σ ∧ h ≠ 0 ∧ (∀ s : Fin (2 * 2), r s ≠ 0) ∧
      MeasureTheory.IsProbabilityMeasure (bitPeriodAmplitudeLaw (T := 2) σ h true) ∧
      MeasureTheory.IsProbabilityMeasure (bitPeriodAmplitudeLaw (T := 2) σ h false) ∧
      amplitudePosteriorLLR (1 / 2) σ h r = exactLLR σ h r ∧
      posteriorLLR (1 / 2) σ h r = exactLLR σ h r ∧
      0 < exactLLR σ h r ∧
      0 < approxLLRScaled σ h r ∧
      0 < approxLLRUnscaled r ∧
      hardLLR r = 1 := by
  let σ : ℝ := 1
  let h : ℂ := 1
  let θ : Fin 1 → Fin (2 * 2) → ℝ := fun _ _ ↦ 0
  let n : Fin 1 → Fin (2 * 2) → ℂ := fun _ _ ↦ ((1 / 4 : ℝ) : ℂ)
  let r : Fin (2 * 2) → ℂ := receivedSignal (fun _ ↦ h) (fun _ ↦ true) θ n 0
  have hfirst_val : ∀ t : Fin 2, r (firstHalfIdx t) = ((5 / 4 : ℝ) : ℂ) := fun t ↦ by
    change receivedSignal (fun _ ↦ h) (fun _ ↦ true) θ n 0 (firstHalfIdx t) = ((5 / 4 : ℝ) : ℂ)
    rw [receivedSignal_apply, phaseModulatedSignal_apply, manchesterWaveform_apply,
      manchesterBitWaveform_firstHalfIdx, manchesterFirstChip_true]
    simp only [h, θ, n, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_one]
    push_cast
    norm_num
  have hsecond_val : ∀ t : Fin 2, r (secondHalfIdx t) = ((1 / 4 : ℝ) : ℂ) := fun t ↦ by
    change receivedSignal (fun _ ↦ h) (fun _ ↦ true) θ n 0 (secondHalfIdx t) = ((1 / 4 : ℝ) : ℂ)
    rw [receivedSignal_apply, phaseModulatedSignal_apply, manchesterWaveform_apply,
      manchesterBitWaveform_secondHalfIdx, manchesterSecondChip_true]
    simp only [h, θ, n, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_zero,
      zero_add]
  have hfirst : ∀ t : Fin 2, ‖r (firstHalfIdx t)‖ = 5 / 4 := fun t ↦ by
    rw [hfirst_val t, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hsecond : ∀ t : Fin 2, ‖r (secondHalfIdx t)‖ = 1 / 4 := fun t ↦ by
    rw [hsecond_val t, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hr_ne : ∀ s : Fin (2 * 2), r s ≠ 0 := by
    intro s
    have hs : halfPeriodEquiv 2 ((halfPeriodEquiv 2).symm s) = s :=
      (halfPeriodEquiv 2).apply_symm_apply s
    rcases hx : (halfPeriodEquiv 2).symm s with t | t
    · rw [hx, halfPeriodEquiv_inl] at hs
      rw [← hs, hfirst_val t]
      norm_num
    · rw [hx, halfPeriodEquiv_inr] at hs
      rw [← hs, hsecond_val t]
      norm_num
  refine ⟨σ, h, r, zero_lt_one, one_ne_zero, hr_ne,
    isProbabilityMeasure_bitPeriodAmplitudeLaw zero_lt_one h true,
    isProbabilityMeasure_bitPeriodAmplitudeLaw zero_lt_one h false,
    amplitudePosteriorLLR_half_eq_exactLLR zero_lt_one h hr_ne,
    posteriorLLR_half_eq_exactLLR one_ne_zero h r, ?_, ?_, ?_, ?_⟩
  · rw [exactLLR_def]
    simp_rw [hfirst, hsecond]
    have hI : Real.besselI 0 (1 / 2) < Real.besselI 0 (5 / 2) :=
      besselI_zero_strictMonoOn_Ici (by norm_num : (1 / 2 : ℝ) ∈ Ici 0)
        (by norm_num : (5 / 2 : ℝ) ∈ Ici 0) (by norm_num)
    have hlog : Real.log (Real.besselI 0 (1 / 2)) < Real.log (Real.besselI 0 (5 / 2)) :=
      Real.log_lt_log (Real.besselI_zero_left_pos _) hI
    have h1 : (2 : ℝ) * (5 / 4) * ‖h‖ / σ ^ 2 = 5 / 2 := by simp [h, σ]; norm_num
    have h2 : (2 : ℝ) * (1 / 4) * ‖h‖ / σ ^ 2 = 1 / 2 := by simp [h, σ]; norm_num
    simp_rw [h1, h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  · unfold approxLLRScaled
    simp_rw [hfirst, hsecond]
    simp [h, σ]
    norm_num
  · unfold approxLLRUnscaled
    simp_rw [hfirst, hsecond]
    norm_num
  · rw [hardLLR_eq_one_iff_approxLLRUnscaled_nonneg]
    unfold approxLLRUnscaled
    simp_rw [hfirst, hsecond]
    norm_num

end

end Papers.arxiv_2405_01785
