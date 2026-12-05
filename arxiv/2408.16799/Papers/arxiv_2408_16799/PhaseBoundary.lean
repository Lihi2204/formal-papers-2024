module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Noiseless Reconstruction Phase Boundary and Algorithm Comparisons

Formalization of the Section 5 noiseless ($\Delta = 0$) Donoho–Tanner /
Kabashima–Wadayama–Tanaka (KWT) perfect-reconstruction phase boundary and its qualitative and
quantitative comparisons between stability selection (SS) and derandomized knockoffs (dKO) from
Takashi Takahashi, *Replica Analysis for Ensemble Techniques in Variable Selection*
(`arXiv:2408.16799v1`, `main.tex`, lines 758–810).

## Main declarations

- **KWT / Donoho–Tanner functional**: `Papers.arxiv_2408_16799.dtPhi`, `dtPhi_def`,
  `dtPhi_zero_right`, `dtPhi_one_left`, `eq_dtPhi_inv_sqrt_iff`, `dtPhiDeriv`, `dtPhiDeriv_def`,
  `dtPhiDeriv_zero_right`, `hasDerivAt_dtPhi`, `hasDerivAt_dtPhiDeriv`, `continuous_dtPhi`,
  `continuous_dtPhiDeriv`, `two_mul_add_four_mul_gaussianQ_pos`, `strictMono_dtPhiDeriv`,
  `strictConvexOn_dtPhi`, `dtPhi_eq_add_mul_dtPhiDeriv`.
- **Critical threshold and phase boundary**: `Papers.arxiv_2408_16799.existsUnique_dtThreshold`,
  `dtThreshold`, `dtThreshold_pos`, `dtPhiDeriv_dtThreshold`,
  `dtThreshold_eq_of_dtPhiDeriv_eq_zero`, `dtPhiDeriv_neg_iff_lt_dtThreshold`,
  `dtPhiDeriv_pos_iff_dtThreshold_lt`, `dtCriticalAlpha`, `dtCriticalAlpha_def`,
  `dtCriticalAlpha_of_nonpos`, `dtCriticalAlpha_of_one_le`, `dtCriticalAlpha_apply_Ioo`,
  `dtCriticalAlpha_le_dtPhi`, `dtCriticalAlpha_lt_dtPhi_of_ne`, `dtCriticalAlpha_eq_dtPhi_iff`,
  `dtCriticalAlpha_eq_sInf_Ioi`, `dtCriticalAlpha_eq_kwt`, `gt_dtCriticalAlpha_iff_exists_kwt`.
- **Erratum witness and boundary properties**: `Papers.arxiv_2408_16799.erratum_eq768_rhs_neg`,
  `erratum_eq768_vacuous`, `erratum_eq768_vacuous_at_half`, `erratum_eq768_holds_on_boundary`,
  `dtCriticalAlpha_zero`, `dtCriticalAlpha_one`, `dtCriticalAlpha_pos`, `dtCriticalAlpha_lt_one`,
  `dtCriticalAlpha_mem_Ioo`, `dtCriticalAlpha_strictMono`,
  `mul_gaussianPDFReal_lt_one_add_sq_mul_gaussianQ`, `two_mul_dtPhi_half_sub`,
  `dtPhi_lt_two_mul_half`, `dtCriticalAlpha_lt_two_mul_half`.
- **Effective limits and certified algorithm comparisons**: `ssReconLimit`,
  `ssReconLimit_def`, `ssReconLimit_lt_iff`, `dkoReconLimit`, `dkoReconLimit_def`,
  `dkoReconLimit_lt_iff`, `ssReconLimit_strictAnti_muB`, `tendsto_ssReconLimit_atTop`,
  `dtCriticalAlpha_lt_ssReconLimit`, `dtCriticalAlpha_lt_dkoReconLimit`,
  `exists_muB_ssReconLimit_lt_dkoReconLimit`, `dtThreshold_half_gt`, `dtThreshold_half_lt`,
  `dtThreshold_quarter_gt`, `dtThreshold_quarter_lt`, `dtCriticalAlpha_half_gt`,
  `dtCriticalAlpha_half_lt`, `dtCriticalAlpha_quarter_gt`, `dtCriticalAlpha_quarter_lt`,
  `ssReconLimit_two_lt_dkoReconLimit_half`, `dkoReconLimit_lt_ssReconLimit_one_half`,
  `ssReconLimit_one_lt_dkoReconLimit_one`.

## Source correspondence

`main.tex` (`arXiv:2408.16799v1`, Section 5, lines 758–810):
- Lines 771–780 (KWT variance equation): `dtPhi`, `eq_dtPhi_inv_sqrt_iff`, `dtPhiDeriv`,
  `hasDerivAt_dtPhi`, `hasDerivAt_dtPhiDeriv`, `strictConvexOn_dtPhi`,
  `dtPhi_eq_add_mul_dtPhiDeriv`, `existsUnique_dtThreshold`, `dtThreshold`, `dtCriticalAlpha`,
  `dtCriticalAlpha_le_dtPhi`, `dtCriticalAlpha_eq_sInf_Ioi`.
- Lines 768–770 (`\label{eq: perfect reconstruction limit}` repaired form):
  `dtCriticalAlpha_eq_kwt`, `gt_dtCriticalAlpha_iff_exists_kwt`.
- Lines 793–803 (SS vs. dKO effective sparsity/sampling mapping and qualitative comparisons):
  `dtCriticalAlpha_strictMono`, `dtCriticalAlpha_lt_two_mul_half`, `ssReconLimit`, `dkoReconLimit`,
  `ssReconLimit_strictAnti_muB`, `tendsto_ssReconLimit_atTop`, `dtCriticalAlpha_lt_ssReconLimit`,
  `dtCriticalAlpha_lt_dkoReconLimit`, `exists_muB_ssReconLimit_lt_dkoReconLimit`.
- Lines 803–808 and Fig. 3 (quantitative benchmark comparisons at $\rho = 1/2$ and $\rho = 1$):
  `ssReconLimit_two_lt_dkoReconLimit_half`, `dkoReconLimit_lt_ssReconLimit_one_half`,
  `ssReconLimit_one_lt_dkoReconLimit_one`.

## Formalization Notes

In `main.tex` (`arXiv:2408.16799v1`, Section 5, line 768), the perfect-reconstruction condition is
stated as $\tilde{\alpha} > 2(1 - \tilde{\rho}) H(1/\sqrt{V}) - \tilde{\rho}$ with a minus sign
before $\tilde{\rho}$ instead of $+ \tilde{\rho}$. With the minus sign, the right-hand side is
strictly negative for all $\tilde{\rho} \in [1/2, 1]$ and $V > 0$ (`erratum_eq768_rhs_neg`), so the
inequality holds vacuously for every $\tilde{\alpha} > 0$ (`erratum_eq768_vacuous`,
`erratum_eq768_vacuous_at_half`) and holds strictly even on the critical boundary
(`erratum_eq768_holds_on_boundary`). Replacing $- \tilde{\rho}$ by $+ \tilde{\rho}$ restores exact
equivalence with $\tilde{\alpha} > \alpha_{\mathrm{crit}}(\tilde{\rho})$
(`dtCriticalAlpha_eq_kwt`, `gt_dtCriticalAlpha_iff_exists_kwt`).
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2408_16799

/-! ### Donoho–Tanner / KWT phase-boundary functional -/

/-- The Donoho–Tanner / Kabashima–Wadayama–Tanaka (KWT) phase-boundary functional
$\Phi(\rho, t) = \rho(1 + t^2) + 2(1 - \rho)\bigl((1 + t^2) Q(t) - t \phi(t)\bigr)$, where $Q$ is
`ProbabilityTheory.gaussianQ` and $\phi$ is `ProbabilityTheory.gaussianPDFReal 0 1`. -/
def dtPhi (ρ t : ℝ) : ℝ :=
  ρ * (1 + t ^ 2) +
    2 * (1 - ρ) * ((1 + t ^ 2) * gaussianQ t - t * gaussianPDFReal 0 1 t)

/-- Unfolding formula for `Papers.arxiv_2408_16799.dtPhi`. -/
theorem dtPhi_def (ρ t : ℝ) :
    dtPhi ρ t =
      ρ * (1 + t ^ 2) +
        2 * (1 - ρ) * ((1 + t ^ 2) * gaussianQ t - t * gaussianPDFReal 0 1 t) :=
  rfl

/-- At $t = 0$, the KWT phase-boundary functional evaluates identically to $1$. -/
@[simp]
theorem dtPhi_zero_right (ρ : ℝ) : dtPhi ρ 0 = 1 := by
  rw [dtPhi_def]; norm_num [gaussianQ_zero]; ring

/-- At $\rho = 1$, the KWT phase-boundary functional reduces to $1 + t^2$. -/
@[simp]
theorem dtPhi_one_left (t : ℝ) : dtPhi 1 t = 1 + t ^ 2 := by
  rw [dtPhi_def, sub_self]; ring

/-- Exact equivalence between the variance-parameterized KWT equation for $V > 0$ and
$\alpha = \Phi(\rho, 1 / \sqrt{V})$. -/
theorem eq_dtPhi_inv_sqrt_iff {ρ α V : ℝ} (hV : 0 < V) :
    α * V =
        2 * (1 - ρ) *
          ((1 + V) * gaussianQ (1 / Real.sqrt V) -
            Real.sqrt V * gaussianPDFReal 0 1 (1 / Real.sqrt V)) +
        ρ * (1 + V) ↔
      α = dtPhi ρ (1 / Real.sqrt V) := by
  have hs : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
  rw [dtPhi_def]
  constructor <;> intro h
  · apply mul_right_cancel₀ hV.ne'
    rw [h]; field_simp [hs, hV.ne']; rw [hsq]; ring
  · rw [h]; field_simp [hs, hV.ne']; rw [hsq]; ring

/-- First derivative in $t$ of `Papers.arxiv_2408_16799.dtPhi`:
$\partial_t \Phi(\rho, t) = 2\rho t + 4(1 - \rho)\bigl(t Q(t) - \phi(t)\bigr)$. -/
def dtPhiDeriv (ρ t : ℝ) : ℝ :=
  2 * ρ * t + 4 * (1 - ρ) * (t * gaussianQ t - gaussianPDFReal 0 1 t)

/-- Unfolding formula for `Papers.arxiv_2408_16799.dtPhiDeriv`. -/
theorem dtPhiDeriv_def (ρ t : ℝ) :
    dtPhiDeriv ρ t =
      2 * ρ * t + 4 * (1 - ρ) * (t * gaussianQ t - gaussianPDFReal 0 1 t) :=
  rfl

/-- Evaluation of `Papers.arxiv_2408_16799.dtPhiDeriv` at $t = 0$. -/
theorem dtPhiDeriv_zero_right (ρ : ℝ) :
    dtPhiDeriv ρ 0 = -4 * (1 - ρ) * gaussianPDFReal 0 1 0 := by
  rw [dtPhiDeriv_def, mul_zero, zero_add, zero_mul, zero_sub]; ring

private lemma hasDerivAt_gaussianPDFReal_std (t : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
  simpa [sub_zero, NNReal.coe_one, div_one] using
    TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t

/-- `Papers.arxiv_2408_16799.dtPhi ρ` is differentiable everywhere with derivative
`Papers.arxiv_2408_16799.dtPhiDeriv ρ t`. -/
theorem hasDerivAt_dtPhi (ρ t : ℝ) : HasDerivAt (dtPhi ρ) (dtPhiDeriv ρ t) t := by
  rw [funext (dtPhi_def ρ), dtPhiDeriv_def]
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by simp)
  have hdiff := (h1.mul (hasDerivAt_gaussianQ t)).sub
    ((hasDerivAt_id' t).mul (hasDerivAt_gaussianPDFReal_std t))
  refine ((h1.const_mul ρ).add (hdiff.const_mul (2 * (1 - ρ)))).congr_deriv ?_
  simp only [one_mul]; ring

/-- `Papers.arxiv_2408_16799.dtPhiDeriv ρ` is differentiable everywhere with second derivative
$2\rho + 4(1 - \rho) Q(t)$. -/
theorem hasDerivAt_dtPhiDeriv (ρ t : ℝ) :
    HasDerivAt (dtPhiDeriv ρ) (2 * ρ + 4 * (1 - ρ) * gaussianQ t) t := by
  rw [funext (dtPhiDeriv_def ρ)]
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * ρ * u) (2 * ρ) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * ρ)
  have hdiff := ((hasDerivAt_id' t).mul (hasDerivAt_gaussianQ t)).sub
    (hasDerivAt_gaussianPDFReal_std t)
  refine (hlin.add (hdiff.const_mul (4 * (1 - ρ)))).congr_deriv ?_
  simp only [one_mul]; ring

/-- Continuity of `Papers.arxiv_2408_16799.dtPhi ρ` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_dtPhi (ρ : ℝ) : Continuous (dtPhi ρ) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_dtPhi ρ t).differentiableAt

/-- Continuity of `Papers.arxiv_2408_16799.dtPhiDeriv ρ` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_dtPhiDeriv (ρ : ℝ) : Continuous (dtPhiDeriv ρ) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_dtPhiDeriv ρ t).differentiableAt

/-- For every $\rho \in [0, 1]$ and $t \in \mathbb{R}$, the second derivative
$2\rho + 4(1 - \rho) Q(t)$ of `Papers.arxiv_2408_16799.dtPhi ρ` is strictly positive. -/
theorem two_mul_add_four_mul_gaussianQ_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℝ) :
    0 < 2 * ρ + 4 * (1 - ρ) * gaussianQ t := by
  have hq : 0 < gaussianQ t := gaussianQ_pos t
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · linarith
  · have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    have hnonneg : 0 ≤ 4 * (1 - ρ) * gaussianQ t := by positivity
    linarith

/-- For every $\rho \in [0, 1]$, `Papers.arxiv_2408_16799.dtPhiDeriv ρ` is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_dtPhiDeriv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    StrictMono (dtPhiDeriv ρ) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_dtPhiDeriv ρ)
    (two_mul_add_four_mul_gaussianQ_pos hρ0 hρ1)

/-- For every $\rho \in [0, 1]$, `Papers.arxiv_2408_16799.dtPhi ρ` is strictly convex on
$\mathbb{R}$. -/
theorem strictConvexOn_dtPhi {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    StrictConvexOn ℝ Set.univ (dtPhi ρ) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_dtPhi ρ) ?_
  have hderiv : deriv (dtPhi ρ) = dtPhiDeriv ρ := funext fun t ↦ (hasDerivAt_dtPhi ρ t).deriv
  rw [hderiv]
  exact strictMono_dtPhiDeriv hρ0 hρ1

/-- Exact identity relating `Papers.arxiv_2408_16799.dtPhi` and its derivative:
$\Phi(\rho, t) = 2(1 - \rho) Q(t) + \rho + \frac{t}{2}\,\partial_t \Phi(\rho, t)$. -/
theorem dtPhi_eq_add_mul_dtPhiDeriv (ρ t : ℝ) :
    dtPhi ρ t = 2 * (1 - ρ) * gaussianQ t + ρ + (t / 2) * dtPhiDeriv ρ t := by
  rw [dtPhi_def, dtPhiDeriv_def]; ring

/-! ### Critical threshold, variational characterization, and KWT boundary -/

/-- For every $\rho \in (0, 1)$, there exists a unique $t > 0$ solving
`Papers.arxiv_2408_16799.dtPhiDeriv ρ t = 0`. -/
theorem existsUnique_dtThreshold {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃! t : ℝ, 0 < t ∧ dtPhiDeriv ρ t = 0 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hφ0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hd0 : dtPhiDeriv ρ 0 < 0 := by rw [dtPhiDeriv_zero_right]; nlinarith
  set T : ℝ := (2 * (1 - ρ) * gaussianPDFReal 0 1 0 + 1) / ρ
  have hT_pos : 0 < T := by positivity
  have hφT : gaussianPDFReal 0 1 T ≤ gaussianPDFReal 0 1 0 :=
    TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 le_rfl hT_pos.le hT_pos.le
  have hqT : 0 < T * gaussianQ T := mul_pos hT_pos (gaussianQ_pos T)
  have hmulT : 2 * ρ * T = 4 * (1 - ρ) * gaussianPDFReal 0 1 0 + 2 := by
    dsimp only [T]; field_simp [hρ0.ne']; ring
  have hdT : 0 < dtPhiDeriv ρ T := by rw [dtPhiDeriv_def, hmulT]; nlinarith
  obtain ⟨t, ht_mem, hdt⟩ := intermediate_value_Icc hT_pos.le
    (continuous_dtPhiDeriv ρ).continuousOn ⟨hd0.le, hdT.le⟩
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht_mem.1 with rfl | hpos
    · exact False.elim (hd0.ne hdt)
    · exact hpos
  refine ⟨t, ⟨ht_pos, hdt⟩, fun s ⟨_, hds⟩ ↦ ?_⟩
  exact (strictMono_dtPhiDeriv hρ0.le hρ1.le).injective (hds.trans hdt.symm)

/-- The unique positive threshold $t^\ast(\rho) > 0$ solving $\partial_t \Phi(\rho, t) = 0$ for
$\rho \in (0, 1)$, extended by $0$ outside $(0, 1)$. -/
def dtThreshold (ρ : ℝ) : ℝ :=
  if h : 0 < ρ ∧ ρ < 1 then Classical.choose (existsUnique_dtThreshold h.1 h.2).exists else 0

/-- For every $\rho \in (0, 1)$, the critical threshold `Papers.arxiv_2408_16799.dtThreshold ρ` is
strictly positive. -/
theorem dtThreshold_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < dtThreshold ρ := by
  rw [dtThreshold]
  split_ifs with h <;>
    [exact (Classical.choose_spec (existsUnique_dtThreshold hρ0 hρ1).exists).1;
     exact False.elim (h ⟨hρ0, hρ1⟩)]

/-- For every $\rho \in (0, 1)$, `Papers.arxiv_2408_16799.dtPhiDeriv ρ` vanishes at
`Papers.arxiv_2408_16799.dtThreshold ρ`. -/
theorem dtPhiDeriv_dtThreshold {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtPhiDeriv ρ (dtThreshold ρ) = 0 := by
  rw [dtThreshold]
  split_ifs with h <;>
    [exact (Classical.choose_spec (existsUnique_dtThreshold hρ0 hρ1).exists).2;
     exact False.elim (h ⟨hρ0, hρ1⟩)]

/-- Any real root of `Papers.arxiv_2408_16799.dtPhiDeriv ρ` for $\rho \in (0, 1)$ equals
`Papers.arxiv_2408_16799.dtThreshold ρ`. -/
theorem dtThreshold_eq_of_dtPhiDeriv_eq_zero {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : dtPhiDeriv ρ t = 0) : dtThreshold ρ = t :=
  (strictMono_dtPhiDeriv hρ0.le hρ1.le).injective
    ((dtPhiDeriv_dtThreshold hρ0 hρ1).trans ht.symm)

/-- Sign characterization below the critical threshold for $\rho \in (0, 1)$:
$\partial_t \Phi(\rho, t) < 0 \iff t < t^\ast(\rho)$. -/
theorem dtPhiDeriv_neg_iff_lt_dtThreshold {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtPhiDeriv ρ t < 0 ↔ t < dtThreshold ρ := by
  conv_lhs => rw [← dtPhiDeriv_dtThreshold hρ0 hρ1]
  exact (strictMono_dtPhiDeriv hρ0.le hρ1.le).lt_iff_lt

/-- Sign characterization above the critical threshold for $\rho \in (0, 1)$:
$0 < \partial_t \Phi(\rho, t) \iff t^\ast(\rho) < t$. -/
theorem dtPhiDeriv_pos_iff_dtThreshold_lt {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < dtPhiDeriv ρ t ↔ dtThreshold ρ < t := by
  conv_lhs => rw [← dtPhiDeriv_dtThreshold hρ0 hρ1]
  exact (strictMono_dtPhiDeriv hρ0.le hρ1.le).lt_iff_lt

/-- The Donoho–Tanner / KWT noiseless perfect-reconstruction critical sampling rate
$\alpha_{\mathrm{crit}}(\rho)$ for sparsity $\rho \in [0, 1]$, extended by $0$ for $\rho \le 0$ and
$1$ for $\rho \ge 1$. -/
def dtCriticalAlpha (ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 0 else if 1 ≤ ρ then 1 else dtPhi ρ (dtThreshold ρ)

/-- Unfolding formula for `Papers.arxiv_2408_16799.dtCriticalAlpha`. -/
theorem dtCriticalAlpha_def (ρ : ℝ) :
    dtCriticalAlpha ρ = if ρ ≤ 0 then 0 else if 1 ≤ ρ then 1 else dtPhi ρ (dtThreshold ρ) :=
  rfl

/-- `Papers.arxiv_2408_16799.dtCriticalAlpha` vanishes for $\rho \le 0$. -/
@[simp]
theorem dtCriticalAlpha_of_nonpos {ρ : ℝ} (hρ : ρ ≤ 0) : dtCriticalAlpha ρ = 0 := by
  rw [dtCriticalAlpha_def]
  split_ifs
  rfl

/-- `Papers.arxiv_2408_16799.dtCriticalAlpha` equals $1$ for $\rho \ge 1$. -/
@[simp]
theorem dtCriticalAlpha_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) : dtCriticalAlpha ρ = 1 := by
  rw [dtCriticalAlpha_def]
  split_ifs <;> first | rfl | linarith

/-- Evaluation formula for `Papers.arxiv_2408_16799.dtCriticalAlpha` on $(0, 1)$. -/
theorem dtCriticalAlpha_apply_Ioo {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtCriticalAlpha ρ = dtPhi ρ (dtThreshold ρ) := by
  rw [dtCriticalAlpha_def]
  split_ifs <;> first | rfl | linarith

private lemma strictAntiOn_dtPhi_Iic {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAntiOn (dtPhi ρ) (Set.Iic (dtThreshold ρ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (continuous_dtPhi ρ).continuousOn fun t ht ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at ht
  rw [(hasDerivAt_dtPhi ρ t).deriv]
  exact (dtPhiDeriv_neg_iff_lt_dtThreshold hρ0 hρ1).mpr ht

private lemma strictMonoOn_dtPhi_Ici {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictMonoOn (dtPhi ρ) (Set.Ici (dtThreshold ρ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_dtPhi ρ).continuousOn fun t ht ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [(hasDerivAt_dtPhi ρ t).deriv]
  exact (dtPhiDeriv_pos_iff_dtThreshold_lt hρ0 hρ1).mpr ht

/-- Variational lower bound: for $\rho \in (0, 1)$, $\alpha_{\mathrm{crit}}(\rho) \le \Phi(\rho, t)$
for every $t \in \mathbb{R}$. -/
theorem dtCriticalAlpha_le_dtPhi {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℝ) :
    dtCriticalAlpha ρ ≤ dtPhi ρ t := by
  rw [dtCriticalAlpha_apply_Ioo hρ0 hρ1]
  rcases le_total t (dtThreshold ρ) with ht | ht
  · exact (strictAntiOn_dtPhi_Iic hρ0 hρ1).antitoneOn ht (Set.mem_Iic.mpr le_rfl) ht
  · exact (strictMonoOn_dtPhi_Ici hρ0 hρ1).monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht

/-- Strict variational inequality away from $t^\ast(\rho)$ for $\rho \in (0, 1)$. -/
theorem dtCriticalAlpha_lt_dtPhi_of_ne {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : t ≠ dtThreshold ρ) : dtCriticalAlpha ρ < dtPhi ρ t := by
  rw [dtCriticalAlpha_apply_Ioo hρ0 hρ1]
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact strictAntiOn_dtPhi_Iic hρ0 hρ1 hlt.le (Set.mem_Iic.mpr le_rfl) hlt
  · exact strictMonoOn_dtPhi_Ici hρ0 hρ1 (Set.mem_Ici.mpr le_rfl) hgt.le hgt

/-- Equality characterization in the variational bound for $\rho \in (0, 1)$:
$\alpha_{\mathrm{crit}}(\rho) = \Phi(\rho, t) \iff t = t^\ast(\rho)$. -/
theorem dtCriticalAlpha_eq_dtPhi_iff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℝ) :
    dtCriticalAlpha ρ = dtPhi ρ t ↔ t = dtThreshold ρ := by
  constructor
  · intro heq
    by_contra hne
    exact (dtCriticalAlpha_lt_dtPhi_of_ne hρ0 hρ1 hne).ne heq
  · rintro rfl
    exact dtCriticalAlpha_apply_Ioo hρ0 hρ1

/-- Infimum variational characterization over $(0, \infty)$: for $\rho \in (0, 1)$,
$\alpha_{\mathrm{crit}}(\rho) = \inf_{t > 0} \Phi(\rho, t)$. -/
theorem dtCriticalAlpha_eq_sInf_Ioi {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtCriticalAlpha ρ = sInf ((dtPhi ρ) '' Set.Ioi 0) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨dtPhi ρ (dtThreshold ρ), dtThreshold ρ, dtThreshold_pos hρ0 hρ1, rfl⟩ ?_
    rintro _ ⟨t, _, rfl⟩
    exact dtCriticalAlpha_le_dtPhi hρ0 hρ1 t
  · rw [dtCriticalAlpha_apply_Ioo hρ0 hρ1]
    refine csInf_le ⟨dtCriticalAlpha ρ, ?_⟩ ⟨dtThreshold ρ, dtThreshold_pos hρ0 hρ1, rfl⟩
    rintro _ ⟨t, _, rfl⟩
    exact dtCriticalAlpha_le_dtPhi hρ0 hρ1 t

/-- Exact KWT boundary formula (repaired Eq. 768) for $\rho \in (0, 1)$:
$\alpha_{\mathrm{crit}}(\rho) = 2(1 - \rho) Q(t^\ast(\rho)) + \rho$. -/
theorem dtCriticalAlpha_eq_kwt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtCriticalAlpha ρ = 2 * (1 - ρ) * gaussianQ (dtThreshold ρ) + ρ := by
  rw [dtCriticalAlpha_apply_Ioo hρ0 hρ1, dtPhi_eq_add_mul_dtPhiDeriv,
    dtPhiDeriv_dtThreshold hρ0 hρ1, mul_zero, add_zero]

/-- For every $t \in \mathbb{R}$, $t \phi(t) < (1 + t^2) Q(t)$, so the residual
$(1 + t^2) Q(t) - t \phi(t)$ is strictly positive. -/
theorem mul_gaussianPDFReal_lt_one_add_sq_mul_gaussianQ (t : ℝ) :
    t * gaussianPDFReal 0 1 t < (1 + t ^ 2) * gaussianQ t := by
  have hφ : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hden : 0 < t ^ 2 + 1 := by positivity
  have hg := div_add_one_lt_millsRatio t
  rw [millsRatio_def, div_lt_div_iff₀ hden hφ] at hg
  linarith

/-- Repaired Eq. (768) + Eq. (773) equivalence for $\rho \in (0, 1)$: $\alpha$ exceeds
$\alpha_{\mathrm{crit}}(\rho)$ if and only if there exists $V > 0$ solving the
variance-parameterized KWT equation and satisfying
$\alpha > 2(1 - \rho) Q(1/\sqrt{V}) + \rho$. -/
theorem gt_dtCriticalAlpha_iff_exists_kwt {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtCriticalAlpha ρ < α ↔
      ∃ V > 0,
        (α * V =
          2 * (1 - ρ) *
            ((1 + V) * gaussianQ (1 / Real.sqrt V) -
              Real.sqrt V * gaussianPDFReal 0 1 (1 / Real.sqrt V)) +
          ρ * (1 + V)) ∧
        2 * (1 - ρ) * gaussianQ (1 / Real.sqrt V) + ρ < α := by
  constructor
  · intro hα
    set t₀ : ℝ := dtThreshold ρ
    set T : ℝ := max (t₀ + 1) (Real.sqrt (max α 0 / ρ) + 1)
    have ht₀_lt : t₀ < T := lt_of_lt_of_le (lt_add_one t₀) (le_max_left _ _)
    have hT_gt : Real.sqrt (max α 0 / ρ) < T :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hT_pos : 0 < T := (dtThreshold_pos hρ0 hρ1).trans ht₀_lt
    have hsq_gt : max α 0 / ρ < T ^ 2 := by
      have hnonneg : 0 ≤ Real.sqrt (max α 0 / ρ) := Real.sqrt_nonneg _
      have hsq_le : max α 0 / ρ ≤ Real.sqrt (max α 0 / ρ) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg (le_max_right _ _) hρ0.le)]
      have hlt_sq : Real.sqrt (max α 0 / ρ) ^ 2 < T ^ 2 := by nlinarith
      exact hsq_le.trans_lt hlt_sq
    have hρT : α < ρ * (1 + T ^ 2) := by
      have hmax : max α 0 < ρ * T ^ 2 := (div_lt_iff₀ hρ0).mp hsq_gt |>.trans_eq (by ring)
      have hα_le : α ≤ max α 0 := le_max_left _ _
      nlinarith
    have htail : 0 < (1 + T ^ 2) * gaussianQ T - T * gaussianPDFReal 0 1 T :=
      sub_pos.mpr (mul_gaussianPDFReal_lt_one_add_sq_mul_gaussianQ T)
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hdtT : α < dtPhi ρ T := by
      rw [dtPhi_def]
      nlinarith
    have hdt₀ : dtPhi ρ t₀ < α := by
      simpa only [dtCriticalAlpha_apply_Ioo hρ0 hρ1] using hα
    obtain ⟨t, ht_mem, hdt⟩ := intermediate_value_Icc ht₀_lt.le
      (continuous_dtPhi ρ).continuousOn ⟨hdt₀.le, hdtT.le⟩
    have ht_gt : t₀ < t := by
      rcases eq_or_lt_of_le ht_mem.1 with h_eq | h_gt
      · exfalso
        rw [← h_eq] at hdt
        linarith
      · exact h_gt
    have ht_pos : 0 < t := (dtThreshold_pos hρ0 hρ1).trans ht_gt
    have hd_pos : 0 < dtPhiDeriv ρ t :=
      (dtPhiDeriv_pos_iff_dtThreshold_lt hρ0 hρ1).mpr ht_gt
    set V : ℝ := t⁻¹ ^ 2
    have hV_pos : 0 < V := by positivity
    have hsqrt_V : 1 / Real.sqrt V = t := by
      rw [show V = (t⁻¹) ^ 2 by rfl, Real.sqrt_sq (inv_pos.mpr ht_pos).le, one_div, inv_inv]
    refine ⟨V, hV_pos, ?_, ?_⟩
    · rw [eq_dtPhi_inv_sqrt_iff hV_pos, hsqrt_V, hdt]
    · rw [hsqrt_V, ← hdt, dtPhi_eq_add_mul_dtPhiDeriv]
      nlinarith
  · rintro ⟨V, hV_pos, heq, hkwt⟩
    set t : ℝ := 1 / Real.sqrt V
    have ht_pos : 0 < t := div_pos one_pos (Real.sqrt_pos.mpr hV_pos)
    have hdt : α = dtPhi ρ t := (eq_dtPhi_inv_sqrt_iff hV_pos).mp heq
    have hderiv_pos : 0 < dtPhiDeriv ρ t := by
      have hmul : 0 < (t / 2) * dtPhiDeriv ρ t := by
        linarith [dtPhi_eq_add_mul_dtPhiDeriv ρ t]
      exact pos_of_mul_pos_right hmul (half_pos ht_pos).le
    have ht_ne : t ≠ dtThreshold ρ :=
      ((dtPhiDeriv_pos_iff_dtThreshold_lt hρ0 hρ1).mp hderiv_pos).ne'
    simpa only [← hdt] using dtCriticalAlpha_lt_dtPhi_of_ne hρ0 hρ1 ht_ne

/-! ### Source erratum on Eq. (768) -/

/-- For every $\rho \in [1/2, 1]$ and $V > 0$, the sign-reversed right-hand side
$2(1 - \rho) Q(1/\sqrt{V}) - \rho$ from Eq. (768) is strictly negative. -/
theorem erratum_eq768_rhs_neg {ρ V : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1) (hV : 0 < V) :
    2 * (1 - ρ) * gaussianQ (1 / Real.sqrt V) - ρ < 0 := by
  have ht_pos : 0 < 1 / Real.sqrt V := div_pos one_pos (Real.sqrt_pos.mpr hV)
  have hq_lt : gaussianQ (1 / Real.sqrt V) < 1 / 2 := by
    simpa only [gaussianQ_zero] using strictAnti_gaussianQ ht_pos
  rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
  · linarith
  · have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    nlinarith

/-- For every $\rho \in [1/2, 1]$, $V > 0$, and $\alpha > 0$, the sign-reversed inequality
Eq. (768) holds vacuously. -/
theorem erratum_eq768_vacuous {ρ V α : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1) (hV : 0 < V)
    (hα : 0 < α) :
    2 * (1 - ρ) * gaussianQ (1 / Real.sqrt V) - ρ < α :=
  (erratum_eq768_rhs_neg hρ0 hρ1 hV).trans hα

/-- Specialization of `erratum_eq768_vacuous` to the paper's benchmark sparsity $\rho = 1/2$:
for every $V > 0$ and $\alpha > 0$, the sign-reversed Eq. (768) holds unconditionally. -/
theorem erratum_eq768_vacuous_at_half {V α : ℝ} (hV : 0 < V) (hα : 0 < α) :
    2 * (1 - (1 / 2 : ℝ)) * gaussianQ (1 / Real.sqrt V) - (1 / 2 : ℝ) < α :=
  erratum_eq768_vacuous le_rfl (by norm_num) hV hα

/-- For every $\rho \in (0, 1)$, at the boundary $\alpha = \alpha_{\mathrm{crit}}(\rho)$ and
$V^\ast = (t^\ast(\rho))^{-2}$, the variance equation holds and the sign-reversed Eq. (768)
nevertheless holds strictly. -/
theorem erratum_eq768_holds_on_boundary {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < (dtThreshold ρ)⁻¹ ^ 2 ∧
      dtCriticalAlpha ρ * (dtThreshold ρ)⁻¹ ^ 2 =
        2 * (1 - ρ) *
          ((1 + (dtThreshold ρ)⁻¹ ^ 2) * gaussianQ (1 / Real.sqrt ((dtThreshold ρ)⁻¹ ^ 2)) -
            Real.sqrt ((dtThreshold ρ)⁻¹ ^ 2) *
              gaussianPDFReal 0 1 (1 / Real.sqrt ((dtThreshold ρ)⁻¹ ^ 2))) +
        ρ * (1 + (dtThreshold ρ)⁻¹ ^ 2) ∧
      2 * (1 - ρ) * gaussianQ (1 / Real.sqrt ((dtThreshold ρ)⁻¹ ^ 2)) - ρ <
        dtCriticalAlpha ρ := by
  set V : ℝ := (dtThreshold ρ)⁻¹ ^ 2
  have ht_pos : 0 < dtThreshold ρ := dtThreshold_pos hρ0 hρ1
  have hV_pos : 0 < V := by positivity
  have hsqrt : 1 / Real.sqrt V = dtThreshold ρ := by
    rw [show V = (dtThreshold ρ)⁻¹ ^ 2 by rfl, Real.sqrt_sq (inv_pos.mpr ht_pos).le,
      one_div, inv_inv]
  refine ⟨hV_pos, ?_, ?_⟩
  · rw [eq_dtPhi_inv_sqrt_iff hV_pos, hsqrt]
    exact dtCriticalAlpha_apply_Ioo hρ0 hρ1
  · rw [hsqrt, dtCriticalAlpha_eq_kwt hρ0 hρ1]
    linarith

/-! ### Monotonicity, boundary values, and strict subadditivity -/

/-- At $\rho = 0$, `Papers.arxiv_2408_16799.dtCriticalAlpha` equals $0$. -/
theorem dtCriticalAlpha_zero : dtCriticalAlpha 0 = 0 := dtCriticalAlpha_of_nonpos le_rfl

/-- At $\rho = 1$, `Papers.arxiv_2408_16799.dtCriticalAlpha` equals $1$. -/
theorem dtCriticalAlpha_one : dtCriticalAlpha 1 = 1 := dtCriticalAlpha_of_one_le le_rfl

/-- For every $\rho > 0$, `Papers.arxiv_2408_16799.dtCriticalAlpha ρ` is strictly positive. -/
theorem dtCriticalAlpha_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < dtCriticalAlpha ρ := by
  rcases lt_or_ge ρ 1 with hρ1 | hρ1
  · rw [dtCriticalAlpha_eq_kwt hρ hρ1]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hq : 0 < gaussianQ (dtThreshold ρ) := gaussianQ_pos _
    positivity
  · rw [dtCriticalAlpha_of_one_le hρ1]
    exact one_pos

/-- For every $\rho < 1$, `dtCriticalAlpha ρ` is strictly less than $1$. -/
theorem dtCriticalAlpha_lt_one {ρ : ℝ} (hρ : ρ < 1) : dtCriticalAlpha ρ < 1 := by
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · rw [dtCriticalAlpha_of_nonpos hρ0]
    exact one_pos
  · calc
      dtCriticalAlpha ρ < dtPhi ρ 0 :=
        dtCriticalAlpha_lt_dtPhi_of_ne hρ0 hρ (dtThreshold_pos hρ0 hρ).ne
      _ = 1 := dtPhi_zero_right ρ

/-- For every $\rho \in (0, 1)$, $\alpha_{\mathrm{crit}}(\rho) \in (0, 1)$. -/
theorem dtCriticalAlpha_mem_Ioo {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    dtCriticalAlpha ρ ∈ Set.Ioo 0 1 :=
  ⟨dtCriticalAlpha_pos hρ0, dtCriticalAlpha_lt_one hρ1⟩

private lemma dtPhi_lt_dtPhi_of_lt {ρ₁ ρ₂ t : ℝ} (hρ : ρ₁ < ρ₂) (ht : 0 < t) :
    dtPhi ρ₁ t < dtPhi ρ₂ t := by
  have hq : gaussianQ t < 1 / 2 := by
    simpa only [gaussianQ_zero] using strictAnti_gaussianQ ht
  have hφ : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hcoeff : 0 < (1 + t ^ 2) * (1 - 2 * gaussianQ t) + 2 * t * gaussianPDFReal 0 1 t := by
    have h1q : 0 < 1 - 2 * gaussianQ t := by linarith
    have hsq : 0 < 1 + t ^ 2 := by positivity
    positivity
  have hdiff : dtPhi ρ₂ t - dtPhi ρ₁ t =
      (ρ₂ - ρ₁) * ((1 + t ^ 2) * (1 - 2 * gaussianQ t) + 2 * t * gaussianPDFReal 0 1 t) := by
    rw [dtPhi_def, dtPhi_def]; ring
  linarith [mul_pos (sub_pos.mpr hρ) hcoeff]

/-- `Papers.arxiv_2408_16799.dtCriticalAlpha` is strictly increasing on $[0, 1]$. -/
theorem dtCriticalAlpha_strictMono : StrictMonoOn dtCriticalAlpha (Set.Icc 0 1) := by
  intro ρ₁ h₁ ρ₂ h₂ hlt
  rcases eq_or_lt_of_le h₁.1 with rfl | hρ₁_pos
  · rw [dtCriticalAlpha_zero]
    exact dtCriticalAlpha_pos hlt
  · rcases eq_or_lt_of_le h₂.2 with rfl | hρ₂_lt
    · rw [dtCriticalAlpha_one]
      exact dtCriticalAlpha_lt_one (hlt.trans_le le_rfl)
    · have hρ₁_lt : ρ₁ < 1 := hlt.trans hρ₂_lt
      calc
        dtCriticalAlpha ρ₁ ≤ dtPhi ρ₁ (dtThreshold ρ₂) :=
          dtCriticalAlpha_le_dtPhi hρ₁_pos hρ₁_lt (dtThreshold ρ₂)
        _ < dtPhi ρ₂ (dtThreshold ρ₂) :=
          dtPhi_lt_dtPhi_of_lt hlt (dtThreshold_pos (hρ₁_pos.trans hlt) hρ₂_lt)
        _ = dtCriticalAlpha ρ₂ :=
          (dtCriticalAlpha_apply_Ioo (hρ₁_pos.trans hlt) hρ₂_lt).symm

/-- Exact algebraic identity comparing $2\Phi(\rho/2, t)$ and $\Phi(\rho, t)$. -/
theorem two_mul_dtPhi_half_sub (ρ t : ℝ) :
    2 * dtPhi (ρ / 2) t - dtPhi ρ t =
      2 * ((1 + t ^ 2) * gaussianQ t - t * gaussianPDFReal 0 1 t) := by
  rw [dtPhi_def, dtPhi_def]; ring

/-- Pointwise strict inequality $\Phi(\rho, t) < 2\Phi(\rho/2, t)$ for all
$\rho, t \in \mathbb{R}$. -/
theorem dtPhi_lt_two_mul_half (ρ t : ℝ) : dtPhi ρ t < 2 * dtPhi (ρ / 2) t := by
  have hpos : 0 < (1 + t ^ 2) * gaussianQ t - t * gaussianPDFReal 0 1 t :=
    sub_pos.mpr (mul_gaussianPDFReal_lt_one_add_sq_mul_gaussianQ t)
  linarith [two_mul_dtPhi_half_sub ρ t]

/-- Strict subadditivity of the KWT phase boundary: for every $\rho \in (0, 1]$,
$\alpha_{\mathrm{crit}}(\rho) < 2\,\alpha_{\mathrm{crit}}(\rho / 2)$. -/
theorem dtCriticalAlpha_lt_two_mul_half {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    dtCriticalAlpha ρ < 2 * dtCriticalAlpha (ρ / 2) := by
  have hhalf0 : 0 < ρ / 2 := half_pos hρ0
  have hhalf1 : ρ / 2 < 1 := by linarith
  rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
  · have ht_pos : 0 < dtThreshold (1 / 2) := dtThreshold_pos hhalf0 hhalf1
    have hlt1 : (1 : ℝ) < dtPhi 1 (dtThreshold (1 / 2)) := by
      rw [dtPhi_one_left]
      nlinarith [sq_pos_of_pos ht_pos]
    calc
      dtCriticalAlpha 1 = 1 := dtCriticalAlpha_one
      _ < dtPhi 1 (dtThreshold (1 / 2)) := hlt1
      _ < 2 * dtPhi (1 / 2) (dtThreshold (1 / 2)) := dtPhi_lt_two_mul_half 1 (dtThreshold (1 / 2))
      _ = 2 * dtCriticalAlpha (1 / 2) := by rw [dtCriticalAlpha_apply_Ioo hhalf0 hhalf1]
  · calc
      dtCriticalAlpha ρ ≤ dtPhi ρ (dtThreshold (ρ / 2)) :=
        dtCriticalAlpha_le_dtPhi hρ0 hρ_lt (dtThreshold (ρ / 2))
      _ < 2 * dtPhi (ρ / 2) (dtThreshold (ρ / 2)) :=
        dtPhi_lt_two_mul_half ρ (dtThreshold (ρ / 2))
      _ = 2 * dtCriticalAlpha (ρ / 2) := by rw [dtCriticalAlpha_apply_Ioo hhalf0 hhalf1]

/-! ### Effective algorithm reconstruction limits and qualitative comparisons -/

/-- Effective noiseless reconstruction sampling threshold for stability selection (SS) at
sparsity $\rho$ and bootstrap resampling rate $\mu_B = M_B / M$:
$\alpha_{\mathrm{SS}}(\rho, \mu_B) = \alpha_{\mathrm{crit}}(\rho) / (1 - e^{-\mu_B})$. -/
def ssReconLimit (ρ μB : ℝ) : ℝ :=
  dtCriticalAlpha ρ / (1 - Real.exp (-μB))

/-- Unfolding formula for `Papers.arxiv_2408_16799.ssReconLimit`. -/
theorem ssReconLimit_def (ρ μB : ℝ) :
    ssReconLimit ρ μB = dtCriticalAlpha ρ / (1 - Real.exp (-μB)) :=
  rfl

/-- For $\mu_B > 0$, $\alpha$ exceeds `Papers.arxiv_2408_16799.ssReconLimit ρ μB` iff the
effective SS sampling rate $(1 - e^{-\mu_B})\alpha$ exceeds $\alpha_{\mathrm{crit}}(\rho)$. -/
theorem ssReconLimit_lt_iff {ρ μB α : ℝ} (hμ : 0 < μB) :
    ssReconLimit ρ μB < α ↔ dtCriticalAlpha ρ < (1 - Real.exp (-μB)) * α := by
  have hden : 0 < 1 - Real.exp (-μB) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
  rw [ssReconLimit_def, div_lt_iff₀ hden, mul_comm]

/-- Effective noiseless reconstruction sampling threshold for derandomized knockoffs (dKO) at
sparsity $\rho$: $\alpha_{\mathrm{dKO}}(\rho) = 2\,\alpha_{\mathrm{crit}}(\rho / 2)$. -/
def dkoReconLimit (ρ : ℝ) : ℝ :=
  2 * dtCriticalAlpha (ρ / 2)

/-- Unfolding formula for `Papers.arxiv_2408_16799.dkoReconLimit`. -/
theorem dkoReconLimit_def (ρ : ℝ) :
    dkoReconLimit ρ = 2 * dtCriticalAlpha (ρ / 2) :=
  rfl

/-- $\alpha$ exceeds `Papers.arxiv_2408_16799.dkoReconLimit ρ` iff the effective dKO sampling
rate $\alpha / 2$ exceeds $\alpha_{\mathrm{crit}}(\rho / 2)$. -/
theorem dkoReconLimit_lt_iff {ρ α : ℝ} :
    dkoReconLimit ρ < α ↔ dtCriticalAlpha (ρ / 2) < α / 2 := by
  rw [dkoReconLimit_def]
  constructor <;> intro h <;> linarith

/-- For every $\rho > 0$, $\mu_B \mapsto \alpha_{\mathrm{SS}}(\rho, \mu_B)$ is strictly decreasing
on $(0, \infty)$. -/
theorem ssReconLimit_strictAnti_muB {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (ssReconLimit ρ) (Set.Ioi 0) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have hα : 0 < dtCriticalAlpha ρ := dtCriticalAlpha_pos hρ
  have hden₁ : 0 < 1 - Real.exp (-μ₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ₁))
  have hden_lt : 1 - Real.exp (-μ₁) < 1 - Real.exp (-μ₂) := by
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hlt)]
  rw [ssReconLimit_def, ssReconLimit_def]
  exact div_lt_div_of_pos_left hα hden₁ hden_lt

/-- As $\mu_B \to +\infty$, `Papers.arxiv_2408_16799.ssReconLimit ρ μB` tends to the baseline
critical sampling rate `Papers.arxiv_2408_16799.dtCriticalAlpha ρ`. -/
theorem tendsto_ssReconLimit_atTop (ρ : ℝ) :
    Tendsto (ssReconLimit ρ) atTop (𝓝 (dtCriticalAlpha ρ)) := by
  have hden : Tendsto (fun μB : ℝ ↦ 1 - Real.exp (-μB)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at hden
  have hdiv : Tendsto (fun μB : ℝ ↦ dtCriticalAlpha ρ / (1 - Real.exp (-μB))) atTop
      (𝓝 (dtCriticalAlpha ρ / 1)) := tendsto_const_nhds.div hden one_ne_zero
  rwa [div_one] at hdiv

/-- For every $\rho > 0$ and $\mu_B > 0$, the SS reconstruction limit strictly exceeds the
baseline KWT limit $\alpha_{\mathrm{crit}}(\rho)$. -/
theorem dtCriticalAlpha_lt_ssReconLimit {ρ μB : ℝ} (hρ : 0 < ρ) (hμ : 0 < μB) :
    dtCriticalAlpha ρ < ssReconLimit ρ μB := by
  have hα : 0 < dtCriticalAlpha ρ := dtCriticalAlpha_pos hρ
  have hden_pos : 0 < 1 - Real.exp (-μB) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ))
  have hden_lt : 1 - Real.exp (-μB) < 1 := sub_lt_self 1 (Real.exp_pos _)
  rw [ssReconLimit_def, lt_div_iff₀ hden_pos]
  exact mul_lt_of_lt_one_right hα hden_lt

/-- For every $\rho \in (0, 1]$, the dKO reconstruction limit strictly exceeds the baseline KWT
limit $\alpha_{\mathrm{crit}}(\rho)$. -/
theorem dtCriticalAlpha_lt_dkoReconLimit {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    dtCriticalAlpha ρ < dkoReconLimit ρ :=
  dtCriticalAlpha_lt_two_mul_half hρ0 hρ1

/-- For every $\rho \in (0, 1]$, there exists a resampling rate $\mu_B^\ast > 0$ above which SS
strictly improves on dKO: $\alpha_{\mathrm{SS}}(\rho, \mu_B) < \alpha_{\mathrm{dKO}}(\rho)$ for
all $\mu_B > \mu_B^\ast$. -/
theorem exists_muB_ssReconLimit_lt_dkoReconLimit {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ μB_star > 0, ∀ μB > μB_star, ssReconLimit ρ μB < dkoReconLimit ρ := by
  have hlt : dtCriticalAlpha ρ < dkoReconLimit ρ := dtCriticalAlpha_lt_dkoReconLimit hρ0 hρ1
  have hev : ∀ᶠ μB in atTop, ssReconLimit ρ μB < dkoReconLimit ρ :=
    (tendsto_ssReconLimit_atTop ρ).eventually (Iio_mem_nhds hlt)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun μB hμ ↦ ?_⟩
  exact hM μB ((le_max_left M 1).trans hμ.le)

/-! ### Certified quantitative algorithm comparisons at $\rho = 1/2$ and $\rho = 1$ -/

private lemma expNegTaylorPoly_four (t : ℝ) :
    Real.expNegTaylorPoly 4 t = 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
  simp only [Real.expNegTaylorPoly_succ, Real.expNegTaylorPoly_zero, Nat.factorial]
  norm_num; ring

private lemma expNegTaylorPoly_five (t : ℝ) :
    Real.expNegTaylorPoly 5 t = 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
  rw [Real.expNegTaylorPoly_succ, expNegTaylorPoly_four]
  simp only [Nat.factorial]; norm_num; ring

private lemma expNegTaylorPoly_six_one : Real.expNegTaylorPoly 6 1 = 11 / 30 := by
  simp only [Real.expNegTaylorPoly_succ, Real.expNegTaylorPoly_zero, Nat.factorial]; norm_num

private lemma expNegTaylorPoly_seven_one : Real.expNegTaylorPoly 7 1 = 53 / 144 := by
  rw [Real.expNegTaylorPoly_succ, expNegTaylorPoly_six_one]
  simp only [Nat.factorial]; norm_num

private lemma gaussianTailTaylorPoly_four (x : ℝ) :
    Real.gaussianTailTaylorPoly 4 x = x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 := by
  simp only [Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_zero, Nat.factorial]
  norm_num; ring

private lemma gaussianTailTaylorPoly_five (x : ℝ) :
    Real.gaussianTailTaylorPoly 5 x =
      x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 := by
  rw [Real.gaussianTailTaylorPoly_succ, gaussianTailTaylorPoly_four]
  simp only [Nat.factorial]; norm_num

private lemma gaussianQ_lt_taylor_two {x : ℝ} (hx : 0 < x)
    (hnn : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336) :
    gaussianQ x < 1 / 2 - 0.3989422804 * (x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336) := by
  have hint : Real.gaussianTailTaylorPoly 4 x < ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    Real.gaussianTailTaylorPoly_even_lt_integral 2 hx
  rw [gaussianTailTaylorPoly_four] at hint
  have hq := gaussianQ_eq_half_sub_intervalIntegral x
  have hinv := Real.inv_sqrt_two_pi_gt
  nlinarith

private lemma taylor_lt_gaussianQ_two {x : ℝ} (hx : 0 < x) :
    1 / 2 - 0.3989422805 * (x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456) <
      gaussianQ x := by
  have hint : (∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) < Real.gaussianTailTaylorPoly 5 x :=
    Real.integral_lt_gaussianTailTaylorPoly_odd 2 hx
  rw [gaussianTailTaylorPoly_five] at hint
  have hint_pos : 0 < ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_pos hx (Continuous.continuousOn (by fun_prop))
      (fun u _ ↦ (Real.exp_pos _).le) ⟨x, Set.right_mem_Icc.mpr hx.le, Real.exp_pos _⟩
  have hq := gaussianQ_eq_half_sub_intervalIntegral x
  have hinv := Real.inv_sqrt_two_pi_lt
  have hsp : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

private lemma taylor_lt_gaussianPDFReal_two {x : ℝ} (hx : x ≠ 0)
    (hnn : 0 ≤ 1 - (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6) :
    0.3989422804 * (1 - (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6) <
      gaussianPDFReal 0 1 x := by
  have ht : 0 < x ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hx) two_pos
  have hexp := Real.expNegTaylorPoly_even_lt_exp_neg 2 ht
  rw [expNegTaylorPoly_four] at hexp
  have hφ := TauCeti.Probability.gaussianPDFReal_zero_one x
  have hinv := Real.inv_sqrt_two_pi_gt
  nlinarith

private lemma gaussianPDFReal_lt_taylor_two {x : ℝ} (hx : x ≠ 0) :
    gaussianPDFReal 0 1 x <
      0.3989422805 *
        (1 - (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 +
          (x ^ 2 / 2) ^ 4 / 24) := by
  have ht : 0 < x ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hx) two_pos
  have hexp := Real.exp_neg_lt_expNegTaylorPoly_odd 2 ht
  rw [expNegTaylorPoly_five] at hexp
  have hφ := TauCeti.Probability.gaussianPDFReal_zero_one x
  have hinv := Real.inv_sqrt_two_pi_lt
  have hexp_pos : 0 < Real.exp (-(x ^ 2 / 2)) := Real.exp_pos _
  nlinarith

private lemma dtCriticalAlpha_gt_of_dtPhiDeriv_pos {ρ b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb : 0 < dtPhiDeriv ρ b) :
    2 * (1 - ρ) * gaussianQ b + ρ < dtCriticalAlpha ρ := by
  have hlt : dtThreshold ρ < b := (dtPhiDeriv_pos_iff_dtThreshold_lt hρ0 hρ1).mp hb
  have hq : gaussianQ b < gaussianQ (dtThreshold ρ) := strictAnti_gaussianQ hlt
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [dtCriticalAlpha_eq_kwt hρ0 hρ1]
  nlinarith

private lemma eleven_div_thirty_lt_exp_neg_one : (11 / 30 : ℝ) < Real.exp (-1) := by
  have h := Real.expNegTaylorPoly_even_lt_exp_neg 3 zero_lt_one
  rwa [show 2 * 3 = 6 by rfl, expNegTaylorPoly_six_one] at h

private lemma exp_neg_one_lt_fifty_three_div_144 : Real.exp (-1) < (53 / 144 : ℝ) := by
  have h := Real.exp_neg_lt_expNegTaylorPoly_odd 3 zero_lt_one
  rwa [show 2 * 3 + 1 = 7 by rfl, expNegTaylorPoly_seven_one] at h

private lemma exp_neg_two_lt_sq : Real.exp (-2) < (53 / 144 : ℝ) ^ 2 := by
  have hexp2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [show (-2 : ℝ) = (2 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
  rw [hexp2]
  have hpos : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  nlinarith [exp_neg_one_lt_fifty_three_div_144]

private lemma dtPhiDeriv_half_two_fifths_neg : dtPhiDeriv (1 / 2) (2 / 5) < 0 := by
  have hq := gaussianQ_lt_taylor_two (x := 2 / 5) (by norm_num) (by norm_num)
  have hφ := taylor_lt_gaussianPDFReal_two (x := 2 / 5) (by norm_num) (by norm_num)
  rw [dtPhiDeriv_def]; linarith

private lemma dtPhiDeriv_half_half_pos : 0 < dtPhiDeriv (1 / 2) (1 / 2) := by
  have hq := taylor_lt_gaussianQ_two (x := 1 / 2) (by norm_num)
  have hφ := gaussianPDFReal_lt_taylor_two (x := 1 / 2) (by norm_num)
  rw [dtPhiDeriv_def]; linarith

private lemma dtPhiDeriv_quarter_three_quarters_neg : dtPhiDeriv (1 / 4) (3 / 4) < 0 := by
  have hq := gaussianQ_lt_taylor_two (x := 3 / 4) (by norm_num) (by norm_num)
  have hφ := taylor_lt_gaussianPDFReal_two (x := 3 / 4) (by norm_num) (by norm_num)
  rw [dtPhiDeriv_def]; linarith

private lemma dtPhiDeriv_quarter_four_fifths_pos : 0 < dtPhiDeriv (1 / 4) (4 / 5) := by
  have hq := taylor_lt_gaussianQ_two (x := 4 / 5) (by norm_num)
  have hφ := gaussianPDFReal_lt_taylor_two (x := 4 / 5) (by norm_num)
  rw [dtPhiDeriv_def]; linarith

/-- Certified lower bound $2/5 < t^\ast(1/2)$ on the critical threshold at sparsity
$\rho = 1/2$. -/
theorem dtThreshold_half_gt : (2 / 5 : ℝ) < dtThreshold (1 / 2) :=
  (dtPhiDeriv_neg_iff_lt_dtThreshold (by norm_num) (by norm_num)).mp dtPhiDeriv_half_two_fifths_neg

/-- Certified upper bound $t^\ast(1/2) < 1/2$ on the critical threshold at sparsity
$\rho = 1/2$. -/
theorem dtThreshold_half_lt : dtThreshold (1 / 2) < 1 / 2 :=
  (dtPhiDeriv_pos_iff_dtThreshold_lt (by norm_num) (by norm_num)).mp dtPhiDeriv_half_half_pos

/-- Certified lower bound $3/4 < t^\ast(1/4)$ on the critical threshold at sparsity
$\rho = 1/4$. -/
theorem dtThreshold_quarter_gt : (3 / 4 : ℝ) < dtThreshold (1 / 4) :=
  (dtPhiDeriv_neg_iff_lt_dtThreshold (by norm_num) (by norm_num)).mp
    dtPhiDeriv_quarter_three_quarters_neg

/-- Certified upper bound $t^\ast(1/4) < 4/5$ on the critical threshold at sparsity
$\rho = 1/4$. -/
theorem dtThreshold_quarter_lt : dtThreshold (1 / 4) < 4 / 5 :=
  (dtPhiDeriv_pos_iff_dtThreshold_lt (by norm_num) (by norm_num)).mp
    dtPhiDeriv_quarter_four_fifths_pos

/-- Certified lower bound $4/5 < \alpha_{\mathrm{crit}}(1/2)$. -/
theorem dtCriticalAlpha_half_gt : (4 / 5 : ℝ) < dtCriticalAlpha (1 / 2) := by
  have hq := taylor_lt_gaussianQ_two (x := 1 / 2) (by norm_num)
  have hcrit := dtCriticalAlpha_gt_of_dtPhiDeriv_pos (by norm_num) (by norm_num)
    dtPhiDeriv_half_half_pos
  linarith

/-- Certified upper bound $\alpha_{\mathrm{crit}}(1/2) < 21/25$. -/
theorem dtCriticalAlpha_half_lt : dtCriticalAlpha (1 / 2) < 21 / 25 := by
  have hq := gaussianQ_lt_taylor_two (x := 1 / 2) (by norm_num) (by norm_num)
  have hφ := taylor_lt_gaussianPDFReal_two (x := 1 / 2) (by norm_num) (by norm_num)
  have hle := dtCriticalAlpha_le_dtPhi (ρ := 1 / 2) (by norm_num) (by norm_num) (1 / 2)
  rw [dtPhi_def] at hle; linarith

/-- Certified lower bound $14/25 < \alpha_{\mathrm{crit}}(1/4)$. -/
theorem dtCriticalAlpha_quarter_gt : (14 / 25 : ℝ) < dtCriticalAlpha (1 / 4) := by
  have hq := taylor_lt_gaussianQ_two (x := 4 / 5) (by norm_num)
  have hcrit := dtCriticalAlpha_gt_of_dtPhiDeriv_pos (by norm_num) (by norm_num)
    dtPhiDeriv_quarter_four_fifths_pos
  linarith

/-- Certified upper bound $\alpha_{\mathrm{crit}}(1/4) < 59/100$. -/
theorem dtCriticalAlpha_quarter_lt : dtCriticalAlpha (1 / 4) < 59 / 100 := by
  have hq := gaussianQ_lt_taylor_two (x := 3 / 4) (by norm_num) (by norm_num)
  have hφ := taylor_lt_gaussianPDFReal_two (x := 3 / 4) (by norm_num) (by norm_num)
  have hle := dtCriticalAlpha_le_dtPhi (ρ := 1 / 4) (by norm_num) (by norm_num) (3 / 4)
  rw [dtPhi_def] at hle; linarith

/-- Certified comparison at $\rho = 1/2$: stability selection with oversampling rate
$\mu_B = 2$ strictly outperforms derandomized knockoffs,
$\alpha_{\mathrm{SS}}(1/2, 2) < \alpha_{\mathrm{dKO}}(1/2)$. -/
theorem ssReconLimit_two_lt_dkoReconLimit_half :
    ssReconLimit (1 / 2) 2 < dkoReconLimit (1 / 2) := by
  have hden : (0 : ℝ) < 1 - Real.exp (-2) := by linarith [exp_neg_two_lt_sq]
  have hden_lb : 1 - (53 / 144 : ℝ) ^ 2 < 1 - Real.exp (-2) := by linarith [exp_neg_two_lt_sq]
  have hss : ssReconLimit (1 / 2) 2 < (21 / 25 : ℝ) / (1 - (53 / 144 : ℝ) ^ 2) := by
    rw [ssReconLimit_def]
    calc
      dtCriticalAlpha (1 / 2) / (1 - Real.exp (-2))
          < (21 / 25 : ℝ) / (1 - Real.exp (-2)) :=
        div_lt_div_of_pos_right dtCriticalAlpha_half_lt hden
      _ < (21 / 25 : ℝ) / (1 - (53 / 144 : ℝ) ^ 2) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_lb
  have hdko : (28 / 25 : ℝ) < dkoReconLimit (1 / 2) := by
    rw [dkoReconLimit_def, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    linarith [dtCriticalAlpha_quarter_gt]
  have hgap : (21 / 25 : ℝ) / (1 - (53 / 144 : ℝ) ^ 2) < 28 / 25 := by norm_num
  exact hss.trans (hgap.trans hdko)

/-- Certified comparison at $\rho = 1/2$: derandomized knockoffs strictly outperform standard
stability selection with $\mu_B = 1$,
$\alpha_{\mathrm{dKO}}(1/2) < \alpha_{\mathrm{SS}}(1/2, 1)$. -/
theorem dkoReconLimit_lt_ssReconLimit_one_half :
    dkoReconLimit (1 / 2) < ssReconLimit (1 / 2) 1 := by
  have hdko : dkoReconLimit (1 / 2) < 59 / 50 := by
    rw [dkoReconLimit_def, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    linarith [dtCriticalAlpha_quarter_lt]
  have hden_pos : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hden_ub : 1 - Real.exp (-1) < 1 - 11 / 30 := by
    linarith [eleven_div_thirty_lt_exp_neg_one]
  have hss : (4 / 5 : ℝ) / (1 - 11 / 30) < ssReconLimit (1 / 2) 1 := by
    rw [ssReconLimit_def]
    calc
      (4 / 5 : ℝ) / (1 - 11 / 30) < (4 / 5 : ℝ) / (1 - Real.exp (-1)) :=
        div_lt_div_of_pos_left (by norm_num) hden_pos hden_ub
      _ < dtCriticalAlpha (1 / 2) / (1 - Real.exp (-1)) :=
        div_lt_div_of_pos_right dtCriticalAlpha_half_gt hden_pos
  have hgap : (59 / 50 : ℝ) < (4 / 5 : ℝ) / (1 - 11 / 30) := by norm_num
  exact hdko.trans (hgap.trans hss)

/-- Certified reversal near $\rho = 1$: at $\rho = 1$, standard stability selection with
$\mu_B = 1$ strictly outperforms derandomized knockoffs,
$\alpha_{\mathrm{SS}}(1, 1) < \alpha_{\mathrm{dKO}}(1)$. -/
theorem ssReconLimit_one_lt_dkoReconLimit_one :
    ssReconLimit 1 1 < dkoReconLimit 1 := by
  have hden_lb : 1 - (53 / 144 : ℝ) < 1 - Real.exp (-1) := by
    linarith [exp_neg_one_lt_fifty_three_div_144]
  have hss : ssReconLimit 1 1 < 1 / (1 - (53 / 144 : ℝ)) := by
    rw [ssReconLimit_def, dtCriticalAlpha_one]
    exact div_lt_div_of_pos_left one_pos (by norm_num) hden_lb
  have hdko : (8 / 5 : ℝ) < dkoReconLimit 1 := by
    rw [dkoReconLimit_def]
    linarith [dtCriticalAlpha_half_gt]
  have hgap : (1 : ℝ) / (1 - (53 / 144 : ℝ)) < 8 / 5 := by norm_num
  exact hss.trans (hgap.trans hdko)

end Papers.arxiv_2408_16799
end
