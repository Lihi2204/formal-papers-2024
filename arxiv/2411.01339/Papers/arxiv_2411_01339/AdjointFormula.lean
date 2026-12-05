module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Viet Hai, Waleed Noor, Osmar Reis
   Severiano, "Cyclicity of composition operators on the Paley-Wiener spaces", arXiv:2411.01339,
   https://arxiv.org/abs/2411.01339v1, DOI: https://doi.org/10.5802/crmath.765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01339.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fourier Intertwining and Adjoint Formula for Composition Operators

This module formalizes Section 2.3 of `arXiv:2411.01339v1`, showing that every bounded composition
operator $C_\phi$ ($\phi(z) = a z + b$, $a \in \mathbb{R}$, $0 < |a| \le 1$, $b \in \mathbb{C}$) on
the Paley–Wiener space $B^2_\sigma$ is unitarily equivalent via the angular-frequency Fourier
isometry $\mathfrak{F}$ (`MeasureTheory.PaleyWienerSpace.paleyWienerFourier`) to an explicit
weighted composition operator $\widehat{C}_\phi$ on $L^2[-\sigma, \sigma]$, with explicit adjoint
$(\widehat{C}_\phi^\dagger F)(t) = \overline{e^{i b t}} F(a t)$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01339.fourierCompOp`: the weighted composition operator
  $(\widehat{C}_\phi F)(t) = |a|^{-1} \chi_{(-|a|\sigma, |a|\sigma)}(t) e^{i b t / a} F(t / a)$
  defined directly on `Lp ℂ 2 (volume.restrict (Icc (-σ) σ))`, with `coeFn_fourierCompOp` and
  exact squared-norm integral `norm_fourierCompOp_sq`.
- `Papers.arxiv_2411_01339.fourierCompOpAdjoint`: the explicit adjoint operator
  $(\widehat{C}_\phi^* F)(t) = \overline{e^{i b t}} F(a t)$ on
  `Lp ℂ 2 (volume.restrict (Icc (-σ) σ))`, with `coeFn_fourierCompOpAdjoint`.
- Fourier intertwining and adjoint formula: `paleyWienerFourier_compOp_of_pos` ($0 < a \le 1$),
  `paleyWienerFourier_compOp_neg_one_zero` ($\eta(z) = -z$), `fourierCompOp_neg_factor`
  ($\widehat{C}_\phi = \widehat{C}_\eta \widehat{C}_\psi$ for $-1 \le a < 0$),
  `paleyWienerFourier_compOp_apply`, `paleyWienerFourier_compOp`, `adjoint_fourierCompOp`, and
  `paleyWienerFourier_adjoint_compOp`.
- Boundary specializations and exact norms: `coeFn_fourierCompOp_of_abs_eq_one`,
  `coeFn_fourierCompOp_one`, `coeFn_fourierCompOp_neg_one`, `coeFn_fourierCompOpAdjoint_one`,
  `coeFn_fourierCompOpAdjoint_neg_one`, `norm_compOp_apply_of_im_eq_zero`,
  `opNorm_fourierCompOp`, `opNorm_compOp`, and `opNorm_compOp_of_im_eq_zero`.
- Normalization counterexample: `reproducingKernel_fourier_missing_two_pi_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.01339v1`), Section 2.3 and
Section 3:
- Proposition 2.1 (`\label{adjoint formula}`, `main.tex:271–301`, including `\eqref{eqc3}` at
  `main.tex:283–285`): `fourierCompOp`, `fourierCompOpAdjoint`,
  `paleyWienerFourier_compOp_neg_one_zero`, `fourierCompOp_neg_factor`,
  `paleyWienerFourier_compOp`, `paleyWienerFourier_compOp_apply`, `adjoint_fourierCompOp`,
  `paleyWienerFourier_adjoint_compOp`.
- Section 3 specializations for $a = \pm 1$ (`main.tex:497–499`):
  `coeFn_fourierCompOp_of_abs_eq_one`, `coeFn_fourierCompOp_one`, `coeFn_fourierCompOp_neg_one`.
- Preliminary kernel Fourier normalization note (`main.tex:241, 535`):
  `reproducingKernel_fourier_missing_two_pi_counterexample`.

## Formalization Notes

In `main.tex:241` (and `main.tex:535`), under the unitary convention
$(\mathfrak{F}^{-1} F)(z) = (2\pi)^{-1/2} \int_{-\sigma}^\sigma F(t) e^{i z t}\,\mathrm{d}t$, the
Fourier transform of $k_w$ is $(2\pi)^{-1/2} e^{-i \overline{w} t}$ rather than
$e^{-i \overline{w} t}$; `reproducingKernel_fourier_missing_two_pi_counterexample` witnesses the
missing $(2\pi)^{-1/2}$ factor at $\sigma = \pi$, $w = 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01339

open ContinuousLinearMap Filter MeasureTheory Metric Real Set
open scoped ContinuousLinearMap ENNReal InnerProduct InnerProductSpace Topology

/-! ### 1. Weighted Composition Operator `fourierCompOp` on `L²[-σ, σ]` -/

private lemma lp_norm_sq {σ : ℝ} (u : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    ‖u‖ ^ 2 = ∫ t in Icc (-σ) σ, ‖u t‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u t))

private lemma abs_rpow_neg_half_sq (a : ℝ) : (|a| ^ (-(1 / 2 : ℝ))) ^ 2 = |a|⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a),
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

private lemma norm_sq_exp_I_mul_real (b : ℂ) (u : ℝ) :
    ‖Complex.exp (Complex.I * b * (u : ℂ))‖ ^ 2 = Real.exp (-2 * b.im * u) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have hre : (Complex.I * b * (u : ℂ)).re = -(b.im * u) := by simp [Complex.mul_re, Complex.mul_im]
  rw [hre]; push_cast; ring

private lemma exp_neg_two_im_mul_le {σ : ℝ} (b : ℂ) {u : ℝ} (hu : u ∈ Icc (-σ) σ) :
    Real.exp (-2 * b.im * u) ≤ Real.exp (2 * σ * |b.im|) := by
  refine Real.exp_le_exp.mpr ?_
  calc -2 * b.im * u ≤ |-2 * b.im * u| := le_abs_self _
    _ = 2 * |b.im| * |u| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]
    _ ≤ 2 * |b.im| * σ := mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by positivity)
    _ = 2 * σ * |b.im| := by ring

private def fourierCompRaw (σ a : ℝ) (b : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((|a| : ℝ) : ℂ)⁻¹ * (Ioo (-|a| * σ) (|a| * σ)).indicator
    (fun s ↦ Complex.exp (Complex.I * b * (s : ℂ) / (a : ℂ)) * g (s / a)) t

private lemma mem_Ioo_abs_mul_iff {σ a : ℝ} (ha0 : a ≠ 0) (s : ℝ) :
    s ∈ Ioo (-|a| * σ) (|a| * σ) ↔ a⁻¹ * s ∈ Ioo (-σ) σ := by
  simp only [mem_Ioo, ← abs_lt, neg_mul]
  rw [abs_mul, abs_inv, inv_mul_lt_iff₀ (abs_pos.mpr ha0)]

private lemma div_mem_Icc_of_mem_Ioo {σ a : ℝ} (ha0 : a ≠ 0) {s : ℝ}
    (hs : s ∈ Ioo (-|a| * σ) (|a| * σ)) : s / a ∈ Icc (-σ) σ := by
  rw [div_eq_inv_mul]; exact Ioo_subset_Icc_self ((mem_Ioo_abs_mul_iff ha0 s).mp hs)

private lemma Ioo_abs_mul_subset_Icc {σ a : ℝ} (hσ : 0 ≤ σ) (ha1 : |a| ≤ 1) :
    Ioo (-|a| * σ) (|a| * σ) ⊆ Icc (-σ) σ := fun _ hs ↦ by
  have habs : |a| * σ ≤ σ := (mul_le_mul_of_nonneg_right ha1 hσ).trans_eq (one_mul σ)
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma fourierCompRaw_congr_ae {σ a : ℝ} (ha0 : a ≠ 0) (b : ℂ) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Icc (-σ) σ)] g₂) :
    fourierCompRaw σ a b g₁ =ᵐ[volume.restrict (Icc (-σ) σ)] fourierCompRaw σ a b g₂ := by
  have hae_vol := (ae_restrict_iff' measurableSet_Icc).mp h
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha0)
  filter_upwards [ae_restrict_of_ae (hqmp.ae hae_vol)] with s hs
  dsimp only [fourierCompRaw]
  by_cases hmem : s ∈ Ioo (-|a| * σ) (|a| * σ)
  · rw [indicator_of_mem hmem, indicator_of_mem hmem]
    have hdiv : a⁻¹ • s = s / a := by rw [smul_eq_mul, div_eq_inv_mul]
    have hval := hs (hdiv ▸ div_mem_Icc_of_mem_Ioo ha0 hmem)
    rw [hdiv] at hval; rw [hval]
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]

private lemma aestronglyMeasurable_fourierCompRaw {σ a : ℝ} (ha0 : a ≠ 0) (b : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    AEStronglyMeasurable (fourierCompRaw σ a b ⇑F) (volume.restrict (Icc (-σ) σ)) := by
  let Fext : ℝ → ℂ := (Icc (-σ) σ).indicator ⇑F
  have hFext_l2 : MemLp Fext 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha0)
  have hcomp_meas := hFext_l2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hexp_meas : AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (Complex.I * b * (s : ℂ) / (a : ℂ))) (volume : Measure ℝ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hraw_eq : fourierCompRaw σ a b ⇑F =
      fun t : ℝ ↦ ((|a| : ℝ) : ℂ)⁻¹ * (Ioo (-|a| * σ) (|a| * σ)).indicator
        (fun s ↦ Complex.exp (Complex.I * b * (s : ℂ) / (a : ℂ)) * (Fext ∘ (a⁻¹ • ·)) s) t := by
    ext t; dsimp only [fourierCompRaw, Fext, Function.comp_apply]
    by_cases ht : t ∈ Ioo (-|a| * σ) (|a| * σ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, ← div_eq_inv_mul t a,
        indicator_of_mem (div_mem_Icc_of_mem_Ioo ha0 ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht]
  rw [hraw_eq]
  exact (aestronglyMeasurable_const.mul ((hexp_meas.mul hcomp_meas).indicator measurableSet_Ioo))
    |>.restrict

private lemma integral_norm_sq_fourierCompRaw {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (∫ s in Icc (-σ) σ, ‖fourierCompRaw σ a b ⇑F s‖ ^ 2) =
      |a|⁻¹ * ∫ u in Icc (-σ) σ, Real.exp (-2 * b.im * u) * ‖F u‖ ^ 2 := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  let H : ℝ → ℝ := (Ioo (-σ) σ).indicator
    (fun u ↦ |a|⁻¹ ^ 2 * (Real.exp (-2 * b.im * u) * ‖F u‖ ^ 2))
  have hpt : ∀ s : ℝ, (Icc (-σ) σ).indicator (fun s ↦ ‖fourierCompRaw σ a b ⇑F s‖ ^ 2) s =
      H (a⁻¹ * s) := fun s ↦ by
    by_cases hs : s ∈ Ioo (-|a| * σ) (|a| * σ)
    · have hs_Icc : s ∈ Icc (-σ) σ := Ioo_abs_mul_subset_Icc hσ ha1 hs
      have hu : a⁻¹ * s ∈ Ioo (-σ) σ := (mem_Ioo_abs_mul_iff ha0 s).mp hs
      dsimp only [H, fourierCompRaw]
      rw [indicator_of_mem hs_Icc, indicator_of_mem hs, indicator_of_mem hu,
        norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        mul_pow, mul_pow]
      have hdiv : (s : ℂ) / (a : ℂ) = ((a⁻¹ * s : ℝ) : ℂ) := by push_cast; rw [div_eq_inv_mul]
      rw [mul_div_assoc, hdiv, norm_sq_exp_I_mul_real, ← div_eq_inv_mul s a]
    · have hu : a⁻¹ * s ∉ Ioo (-σ) σ := fun h ↦ hs ((mem_Ioo_abs_mul_iff ha0 s).mpr h)
      dsimp only [H, fourierCompRaw]; rw [indicator_of_notMem hu]
      by_cases hs_Icc : s ∈ Icc (-σ) σ
      · rw [indicator_of_mem hs_Icc, indicator_of_notMem hs]; simp
      · rw [indicator_of_notMem hs_Icc]
  rw [← integral_indicator measurableSet_Icc, funext hpt,
    Measure.integral_comp_mul_left H a⁻¹, inv_inv, smul_eq_mul]
  dsimp only [H]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Icc, ← mul_assoc]
  congr 1; field_simp [ha_pos.ne']

private lemma memLp_fourierCompRaw {σ a : ℝ} (ha0 : a ≠ 0) (b : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    MemLp (fourierCompRaw σ a b ⇑F) 2 (volume.restrict (Icc (-σ) σ)) := by
  refine (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_fourierCompRaw ha0 b F)).mpr ?_
  let Fext : ℝ → ℂ := (Icc (-σ) σ).indicator ⇑F
  have hFext_l2 : MemLp Fext 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)
  have hint_dom : Integrable
      (fun s : ℝ ↦ |a|⁻¹ ^ 2 * Real.exp (2 * σ * |b.im|) * ‖Fext (a⁻¹ * s)‖ ^ 2)
      (volume.restrict (Icc (-σ) σ)) :=
    ((hFext_l2.norm.integrable_sq.comp_mul_left' (inv_ne_zero ha0)).const_mul _).restrict
  refine hint_dom.mono' ((aestronglyMeasurable_fourierCompRaw ha0 b F).norm.pow 2)
    (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hs : s ∈ Ioo (-|a| * σ) (|a| * σ)
  · have hu_Icc : s / a ∈ Icc (-σ) σ := div_mem_Icc_of_mem_Ioo ha0 hs
    dsimp only [fourierCompRaw, Fext]
    rw [indicator_of_mem hs, ← div_eq_inv_mul s a, indicator_of_mem hu_Icc,
      norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg a),
      mul_pow, mul_pow, show Complex.I * b * (s : ℂ) / (a : ℂ) =
        Complex.I * b * ((s / a : ℝ) : ℂ) by push_cast; ring,
      norm_sq_exp_I_mul_real, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_neg_two_im_mul_le b hu_Icc) (sq_nonneg _)) (sq_nonneg _)
  · dsimp only [fourierCompRaw]
    rw [indicator_of_notMem hs, mul_zero, norm_zero, zero_pow two_ne_zero]; positivity

private lemma norm_toLp_fourierCompRaw_le {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    ‖(memLp_fourierCompRaw ha0 b F).toLp (fourierCompRaw σ a b ⇑F)‖ ≤
      |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖F‖ := by
  let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  let G := (memLp_fourierCompRaw ha0 b F).toLp (fourierCompRaw σ a b ⇑F)
  have hG_sq : ‖G‖ ^ 2 = |a|⁻¹ * ∫ u in Icc (-σ) σ, Real.exp (-2 * b.im * u) * ‖F u‖ ^ 2 := by
    rw [lp_norm_sq G, ← integral_norm_sq_fourierCompRaw hσ ha0 ha1 b F]
    exact integral_congr_ae ((memLp_fourierCompRaw ha0 b F).coeFn_toLp.mono fun s hs ↦ by
      dsimp only [G]; rw [hs])
  have hbound_sq : ‖G‖ ^ 2 ≤ (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖F‖) ^ 2 := by
    rw [hG_sq, mul_assoc, mul_pow, abs_rpow_neg_half_sq, mul_pow, lp_norm_sq F]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg a))
    rw [← integral_const_mul]
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * b.im * u) * ‖F u‖ ^ 2)
        (Icc (-σ) σ) volume := by
      simpa [IntegrableOn, μ, mul_comm] using IntegrableOn.mul_continuousOn
        (Lp.memLp F).norm.integrable_sq (Continuous.continuousOn (by fun_prop)) isCompact_Icc
    refine integral_mono_ae hexp_int ((Lp.memLp F).norm.integrable_sq.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (σ * |b.im|) = 2 * σ * |b.im| by push_cast; ring]
    exact exp_neg_two_im_mul_le b hu
  exact (abs_le_of_sq_le_sq' hbound_sq (by positivity)).2

/-- The weighted composition operator $\widehat{C}_\phi$ on $L^2[-\sigma, \sigma]$ defined directly
by $(\widehat{C}_\phi F)(t) = |a|^{-1} \chi_{(-|a|\sigma, |a|\sigma)}(t) e^{i b t / a} F(t / a)$
for $0 \le \sigma$, $a \ne 0$, $|a| \le 1$, and $b \in \mathbb{C}$. -/
def fourierCompOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (memLp_fourierCompRaw ha0 b F).toLp (fourierCompRaw σ a b ⇑F)
      map_add' := fun F G ↦ Lp.ext (by
        filter_upwards [(memLp_fourierCompRaw ha0 b (F + G)).coeFn_toLp,
          fourierCompRaw_congr_ae (σ := σ) ha0 b (Lp.coeFn_add F G),
          Lp.coeFn_add ((memLp_fourierCompRaw ha0 b F).toLp _)
            ((memLp_fourierCompRaw ha0 b G).toLp _),
          (memLp_fourierCompRaw ha0 b F).coeFn_toLp,
          (memLp_fourierCompRaw ha0 b G).coeFn_toLp] with s hFG hc hadd hF hG
        rw [hFG, hc, hadd, Pi.add_apply, hF, hG]; dsimp only [fourierCompRaw, Pi.add_apply]
        by_cases hs : s ∈ Ioo (-|a| * σ) (|a| * σ)
        · rw [indicator_of_mem hs, indicator_of_mem hs, indicator_of_mem hs]; ring
        · rw [indicator_of_notMem hs, indicator_of_notMem hs, indicator_of_notMem hs]; ring)
      map_smul' := fun c F ↦ Lp.ext (by
        dsimp only [RingHom.id_apply]
        filter_upwards [(memLp_fourierCompRaw ha0 b (c • F)).coeFn_toLp,
          fourierCompRaw_congr_ae (σ := σ) ha0 b (Lp.coeFn_smul c F),
          Lp.coeFn_smul c ((memLp_fourierCompRaw ha0 b F).toLp _),
          (memLp_fourierCompRaw ha0 b F).coeFn_toLp] with s hcF hc hsmul hF
        rw [hcF, hc, hsmul, Pi.smul_apply, hF]
        dsimp only [fourierCompRaw, Pi.smul_apply, smul_eq_mul]
        by_cases hs : s ∈ Ioo (-|a| * σ) (|a| * σ)
        · rw [indicator_of_mem hs, indicator_of_mem hs]; ring
        · rw [indicator_of_notMem hs, indicator_of_notMem hs]; ring) }
    (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|))
    (norm_toLp_fourierCompRaw_le hσ ha0 ha1 b)

/-- Almost-everywhere formula for `fourierCompOp` on $[-\sigma, \sigma]$:
$(\widehat{C}_\phi F)(t) = |a|^{-1} \chi_{(-|a|\sigma, |a|\sigma)}(t) e^{i b t / a} F(t / a)$. -/
theorem coeFn_fourierCompOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOp hσ ha0 ha1 b F : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ ((|a| : ℝ) : ℂ)⁻¹ * (Ioo (-|a| * σ) (|a| * σ)).indicator
        (fun s ↦ Complex.exp (Complex.I * b * (s : ℂ) / (a : ℂ)) * F (s / a)) t := by
  unfold fourierCompOp; exact (memLp_fourierCompRaw ha0 b F).coeFn_toLp

/-- Exact squared $L^2[-\sigma, \sigma]$ norm formula for `fourierCompOp`:
$\|\widehat{C}_\phi F\|^2 = |a|^{-1} \int_{-\sigma}^\sigma
e^{-2 \mathrm{Im}(b) u} |F(u)|^2\,\mathrm{d}u$. -/
theorem norm_fourierCompOp_sq {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    ‖fourierCompOp hσ ha0 ha1 b F‖ ^ 2 =
      |a|⁻¹ * ∫ u in Icc (-σ) σ, Real.exp (-2 * b.im * u) * ‖F u‖ ^ 2 := by
  rw [lp_norm_sq, ← integral_norm_sq_fourierCompRaw hσ ha0 ha1 b F]
  exact integral_congr_ae ((coeFn_fourierCompOp hσ ha0 ha1 b F).mono fun s hs ↦ by
    dsimp only; rw [hs, fourierCompRaw])

/-! ### 2. Explicit Adjoint Operator `fourierCompOpAdjoint` on `L²[-σ, σ]` -/

private def fourierCompAdjointRaw (a : ℝ) (b : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  star (Complex.exp (Complex.I * b * (t : ℂ))) * g (a * t)

private lemma mul_mem_Icc_of_mem_Icc {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha1 : |a| ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (-σ) σ) : a * t ∈ Icc (-σ) σ := by
  refine abs_le.mp ?_
  rw [mul_comm, abs_mul]
  exact (mul_le_mul (abs_le.mpr ht) ha1 (abs_nonneg a) hσ).trans_eq (mul_one σ)

private lemma fourierCompAdjointRaw_congr_ae {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) {g₁ g₂ : ℝ → ℂ} (h : g₁ =ᵐ[volume.restrict (Icc (-σ) σ)] g₂) :
    fourierCompAdjointRaw a b g₁ =ᵐ[volume.restrict (Icc (-σ) σ)] fourierCompAdjointRaw a b g₂ := by
  have hae_vol := (ae_restrict_iff' measurableSet_Icc).mp h
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha0
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hqmp.ae hae_vol)]
    with t ht hmul
  dsimp only [fourierCompAdjointRaw]
  have hsmul : a • t = a * t := smul_eq_mul a t
  rw [← hsmul, hmul (hsmul.symm ▸ mul_mem_Icc_of_mem_Icc hσ ha1 ht)]

private lemma aestronglyMeasurable_fourierCompAdjointRaw {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    AEStronglyMeasurable (fourierCompAdjointRaw a b ⇑F) (volume.restrict (Icc (-σ) σ)) := by
  let Fext : ℝ → ℂ := (Icc (-σ) σ).indicator ⇑F
  have hFext_l2 : MemLp Fext 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha0
  have hcomp_meas := hFext_l2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hexp_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ star (Complex.exp (Complex.I * b * (t : ℂ)))) (volume : Measure ℝ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine ((hexp_meas.mul hcomp_meas).restrict).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [fourierCompAdjointRaw, Fext, Pi.mul_apply, Function.comp_apply]
  rw [smul_eq_mul, indicator_of_mem (mul_mem_Icc_of_mem_Icc hσ ha1 ht)]

private lemma memLp_fourierCompAdjointRaw {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    MemLp (fourierCompAdjointRaw a b ⇑F) 2 (volume.restrict (Icc (-σ) σ)) := by
  have hmeas := aestronglyMeasurable_fourierCompAdjointRaw hσ ha0 ha1 b F
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let Fext : ℝ → ℂ := (Icc (-σ) σ).indicator ⇑F
  have hFext_l2 : MemLp Fext 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)
  refine (((hFext_l2.norm.integrable_sq.comp_mul_left' ha0).const_mul
      (Real.exp (2 * σ * |b.im|))).restrict).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [fourierCompAdjointRaw, Fext]
  rw [Real.norm_of_nonneg (sq_nonneg _), indicator_of_mem (mul_mem_Icc_of_mem_Icc hσ ha1 ht),
    norm_mul, norm_star, mul_pow, norm_sq_exp_I_mul_real]
  exact mul_le_mul_of_nonneg_right (exp_neg_two_im_mul_le b ht) (sq_nonneg _)

private lemma norm_toLp_fourierCompAdjointRaw_le {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    ‖(memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).toLp (fourierCompAdjointRaw a b ⇑F)‖ ≤
      |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖F‖ := by
  let G := (memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).toLp (fourierCompAdjointRaw a b ⇑F)
  let Fext : ℝ → ℂ := (Icc (-σ) σ).indicator ⇑F
  have hFext_l2 : MemLp Fext 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)
  have hFext_int : ∫ u : ℝ, ‖Fext u‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [lp_norm_sq F, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Icc (-σ) σ <;> simp [Fext, hu]
  have hstep1 : (∫ t in Icc (-σ) σ, ‖G t‖ ^ 2) ≤
      Real.exp (2 * σ * |b.im|) * ∫ t in Icc (-σ) σ, ‖Fext (a * t)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (Lp.memLp G).norm.integrable_sq
      (((hFext_l2.norm.integrable_sq.comp_mul_left' ha0).const_mul _).restrict) ?_
    filter_upwards [(memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t htG ht
    rw [htG]; dsimp only [fourierCompAdjointRaw, Fext]
    rw [indicator_of_mem (mul_mem_Icc_of_mem_Icc hσ ha1 ht), norm_mul, norm_star, mul_pow,
      norm_sq_exp_I_mul_real]
    exact mul_le_mul_of_nonneg_right (exp_neg_two_im_mul_le b ht) (sq_nonneg _)
  have hstep2 : (∫ t in Icc (-σ) σ, ‖Fext (a * t)‖ ^ 2) ≤ |a|⁻¹ * ‖F‖ ^ 2 :=
    (setIntegral_le_integral (hFext_l2.norm.integrable_sq.comp_mul_left' ha0)
      (.of_forall fun _ ↦ sq_nonneg _)).trans_eq (by
        rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖Fext u‖ ^ 2) a, abs_inv, smul_eq_mul,
          hFext_int])
  have hbound_sq : ‖G‖ ^ 2 ≤ (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) * ‖F‖) ^ 2 := by
    rw [lp_norm_sq G, mul_assoc, mul_pow, abs_rpow_neg_half_sq]
    refine hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 (Real.exp_nonneg _)).trans_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
  exact (abs_le_of_sq_le_sq' hbound_sq (by positivity)).2

/-- The explicit adjoint weighted composition operator $\widehat{C}_\phi^*$ on
$L^2[-\sigma, \sigma]$ defined directly by $(\widehat{C}_\phi^* F)(t) = \overline{e^{i b t}} F(a t)$
for $0 \le \sigma$, $a \ne 0$, $|a| \le 1$, and $b \in \mathbb{C}$. -/
def fourierCompOpAdjoint {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        (memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).toLp (fourierCompAdjointRaw a b ⇑F)
      map_add' := fun F G ↦ Lp.ext (by
        filter_upwards [(memLp_fourierCompAdjointRaw hσ ha0 ha1 b (F + G)).coeFn_toLp,
          fourierCompAdjointRaw_congr_ae hσ ha0 ha1 b (Lp.coeFn_add F G),
          Lp.coeFn_add ((memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).toLp _)
            ((memLp_fourierCompAdjointRaw hσ ha0 ha1 b G).toLp _),
          (memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).coeFn_toLp,
          (memLp_fourierCompAdjointRaw hσ ha0 ha1 b G).coeFn_toLp] with t hFG hc hadd hF hG
        rw [hFG, hc, hadd, Pi.add_apply, hF, hG]
        simp only [fourierCompAdjointRaw, Pi.add_apply]; ring)
      map_smul' := fun c F ↦ Lp.ext (by
        dsimp only [RingHom.id_apply]
        filter_upwards [(memLp_fourierCompAdjointRaw hσ ha0 ha1 b (c • F)).coeFn_toLp,
          fourierCompAdjointRaw_congr_ae hσ ha0 ha1 b (Lp.coeFn_smul c F),
          Lp.coeFn_smul c ((memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).toLp _),
          (memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).coeFn_toLp] with t hcF hc hsmul hF
        rw [hcF, hc, hsmul, Pi.smul_apply, hF]
        simp only [fourierCompAdjointRaw, Pi.smul_apply, smul_eq_mul]; ring) }
    (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|))
    (norm_toLp_fourierCompAdjointRaw_le hσ ha0 ha1 b)

/-- Almost-everywhere formula for `fourierCompOpAdjoint` on $[-\sigma, \sigma]$:
$(\widehat{C}_\phi^* F)(t) = \overline{e^{i b t}} F(a t)$. -/
theorem coeFn_fourierCompOpAdjoint {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOpAdjoint hσ ha0 ha1 b F : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ star (Complex.exp (Complex.I * b * (t : ℂ))) * F (a * t) := by
  unfold fourierCompOpAdjoint
  exact (memLp_fourierCompAdjointRaw hσ ha0 ha1 b F).coeFn_toLp

/-! ### 3. Unitary Intertwining and Adjoint Formula -/

private lemma ae_mem_Ioo_of_restrict_Icc (σ : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc (-σ) σ)), t ∈ Ioo (-σ) σ := by
  rw [ae_restrict_iff' measurableSet_Icc]
  refine measure_mono_null (fun t ht ↦ ?_)
    (Set.Countable.measure_zero (Set.toFinite ({-σ, σ} : Set ℝ)).countable volume)
  change ¬ (t ∈ Icc (-σ) σ → t ∈ Ioo (-σ) σ) at ht
  push Not at ht
  rcases ht with ⟨⟨h1, h2⟩, hno⟩
  by_contra hpair
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpair
  exact hno ⟨lt_of_le_of_ne h1 (Ne.symm hpair.1), lt_of_le_of_ne h2 hpair.2⟩

/-- Positive-dilation case ($0 < a \le 1$) of the Fourier intertwining
$\mathfrak{F}(C_\phi f) = \widehat{C}_\phi(\mathfrak{F} f)$. -/
theorem paleyWienerFourier_compOp_of_pos {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha_pos : 0 < a)
    (ha1 : |a| ≤ 1) (b : ℂ) (f : PaleyWienerSpace σ) :
    PaleyWienerSpace.paleyWienerFourier hσ (compOp hσ ha_pos.ne' ha1 b f) =
      fourierCompOp hσ ha_pos.ne' ha1 b (PaleyWienerSpace.paleyWienerFourier hσ f) := by
  let F := PaleyWienerSpace.paleyWienerFourier hσ f
  apply (PaleyWienerSpace.paleyWienerFourier hσ).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine PaleyWienerSpace.ext fun z ↦ ?_
  rw [compOp_apply, PaleyWienerSpace.paleyWienerFourier_symm_apply,
    PaleyWienerSpace.apply_eq_integral_paleyWienerFourier hσ f (affineSymbol a b z)]
  congr 1; symm
  have hint_eq : (∫ s in Icc (-σ) σ, fourierCompOp hσ ha_pos.ne' ha1 b F s *
        Complex.exp (Complex.I * z * (s : ℂ))) =
      ∫ s in Icc (-σ) σ, fourierCompRaw σ a b ⇑F s * Complex.exp (Complex.I * z * (s : ℂ)) :=
    integral_congr_ae ((coeFn_fourierCompOp hσ ha_pos.ne' ha1 b F).mono fun s hs ↦ by
      dsimp only; rw [hs, fourierCompRaw])
  rw [hint_eq, ← integral_indicator measurableSet_Icc]
  let K : ℝ → ℂ := (Ioo (-σ) σ).indicator fun t ↦
    (a : ℂ)⁻¹ * (F t * Complex.exp (Complex.I * affineSymbol a b z * (t : ℂ)))
  have hpt : ∀ s : ℝ, (Icc (-σ) σ).indicator
      (fun s ↦ fourierCompRaw σ a b ⇑F s * Complex.exp (Complex.I * z * (s : ℂ))) s =
      K (a⁻¹ * s) := fun s ↦ by
    by_cases hs : s ∈ Ioo (-|a| * σ) (|a| * σ)
    · have hs_Icc : s ∈ Icc (-σ) σ := Ioo_abs_mul_subset_Icc hσ ha1 hs
      have ht : a⁻¹ * s ∈ Ioo (-σ) σ := (mem_Ioo_abs_mul_iff ha_pos.ne' s).mp hs
      dsimp only [K, fourierCompRaw]
      rw [indicator_of_mem hs_Icc, indicator_of_mem hs, indicator_of_mem ht, abs_of_pos ha_pos,
        ← div_eq_inv_mul s a, affineSymbol_apply, mul_assoc,
        show Complex.exp (Complex.I * b * (s : ℂ) / (a : ℂ)) * F (s / a) *
            Complex.exp (Complex.I * z * (s : ℂ)) =
          F (s / a) * (Complex.exp (Complex.I * b * (s : ℂ) / (a : ℂ)) *
            Complex.exp (Complex.I * z * (s : ℂ))) by ring, ← Complex.exp_add]
      congr 2
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      push_cast; field_simp [haC]; ring
    · have ht : a⁻¹ * s ∉ Ioo (-σ) σ := fun h ↦ hs ((mem_Ioo_abs_mul_iff ha_pos.ne' s).mpr h)
      dsimp only [K, fourierCompRaw]; rw [indicator_of_notMem ht]
      by_cases hs_Icc : s ∈ Icc (-σ) σ
      · rw [indicator_of_mem hs_Icc, indicator_of_notMem hs]; ring
      · rw [indicator_of_notMem hs_Icc]
  rw [funext hpt, Measure.integral_comp_mul_left K a⁻¹, inv_inv, abs_of_pos ha_pos]
  dsimp only [K]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Icc, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha_pos.ne'), one_mul]

/-- Reflection case $\eta(z) = -z$ ($a = -1$, $b = 0$) of the Fourier intertwining
$\mathfrak{F}(C_\eta f) = \widehat{C}_\eta(\mathfrak{F} f)$. -/
theorem paleyWienerFourier_compOp_neg_one_zero {σ : ℝ} (hσ : 0 ≤ σ) (f : PaleyWienerSpace σ) :
    PaleyWienerSpace.paleyWienerFourier hσ
        (compOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0 f) =
      fourierCompOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0
        (PaleyWienerSpace.paleyWienerFourier hσ f) := by
  let F := PaleyWienerSpace.paleyWienerFourier hσ f
  let Fn : ℝ → ℂ := ⇑F
  apply (PaleyWienerSpace.paleyWienerFourier hσ).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine PaleyWienerSpace.ext fun z ↦ ?_
  rw [compOp_apply, PaleyWienerSpace.paleyWienerFourier_symm_apply,
    PaleyWienerSpace.apply_eq_integral_paleyWienerFourier hσ f (affineSymbol (-1) 0 z)]
  congr 1; symm
  have hint_eq : (∫ s in Icc (-σ) σ,
        fourierCompOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0 F s *
          Complex.exp (Complex.I * z * (s : ℂ))) =
      ∫ s in Ioo (-σ) σ, Fn (-s) * Complex.exp (Complex.I * z * (s : ℂ)) := by
    refine (integral_congr_ae ?_).trans (setIntegral_congr_set Ioo_ae_eq_Icc).symm
    filter_upwards [coeFn_fourierCompOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0 F,
      ae_mem_Ioo_of_restrict_Icc σ] with s hs hs_Ioo
    have hs_ind : s ∈ Ioo (-|-1| * σ) (|-1| * σ) := by simpa using hs_Ioo
    rw [hs, indicator_of_mem hs_ind]; simp [Fn, div_neg]
  rw [hint_eq, ← integral_indicator measurableSet_Ioo]
  let L : ℝ → ℂ := (Ioo (-σ) σ).indicator fun t ↦
    Fn t * Complex.exp (Complex.I * affineSymbol (-1) 0 z * (t : ℂ))
  have hneg : (fun s : ℝ ↦ (Ioo (-σ) σ).indicator
      (fun s ↦ Fn (-s) * Complex.exp (Complex.I * z * (s : ℂ))) s) = fun s ↦ L (-s) := by
    ext s
    have hmem : -s ∈ Ioo (-σ) σ ↔ s ∈ Ioo (-σ) σ := by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    by_cases hs : s ∈ Ioo (-σ) σ
    · simp only [L, indicator_of_mem hs, indicator_of_mem (hmem.mpr hs), affineSymbol_apply]
      congr 2; push_cast; ring
    · simp [L, indicator_of_notMem hs, indicator_of_notMem (mt hmem.mp hs)]
  rw [hneg, integral_neg_eq_self L volume]
  dsimp only [L]
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Icc]

/-- Factorization $\widehat{C}_\phi = \widehat{C}_\eta \circ \widehat{C}_\psi$ on
$L^2[-\sigma, \sigma]$ for $-1 \le a < 0$, where $\eta(z) = -z$ and $\psi(z) = -a z + b$. -/
theorem fourierCompOp_neg_factor {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha_neg : a < 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    (fourierCompOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0).comp
        (fourierCompOp hσ (neg_ne_zero.mpr ha_neg.ne) (by simpa using ha1) b) =
      fourierCompOp hσ ha_neg.ne ha1 b := by
  ext F : 1; apply Lp.ext
  let G := fourierCompOp hσ (neg_ne_zero.mpr ha_neg.ne) (by simpa using ha1) b F
  have hG_vol := (ae_restrict_iff' measurableSet_Icc).mp
    (coeFn_fourierCompOp hσ (neg_ne_zero.mpr ha_neg.ne) (by simpa using ha1) b F)
  have hqmp_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_fourierCompOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0 G,
    coeFn_fourierCompOp hσ ha_neg.ne ha1 b F, ae_mem_Ioo_of_restrict_Icc σ,
    ae_restrict_of_ae (hqmp_neg.ae hG_vol)] with t ht_eta ht_phi ht_Ioo htG
  rw [ContinuousLinearMap.comp_apply, ht_eta, ht_phi]
  have ht_ind1 : t ∈ Ioo (-|-1| * σ) (|-1| * σ) := by simpa using ht_Ioo
  have hG_at_neg : G (t / (-1 : ℝ)) = fourierCompRaw σ (-a) b ⇑F (-t) := by
    rw [show t / (-1 : ℝ) = -t by ring]
    exact htG ⟨by linarith [ht_Ioo.2], by linarith [ht_Ioo.1]⟩
  rw [indicator_of_mem ht_ind1, hG_at_neg]
  simp only [abs_neg, abs_one, Complex.ofReal_one, inv_one, one_mul, mul_zero, zero_mul, zero_div,
    Complex.exp_zero]
  dsimp only [fourierCompRaw]; rw [abs_neg]
  have hmem_iff : -t ∈ Ioo (-|a| * σ) (|a| * σ) ↔ t ∈ Ioo (-|a| * σ) (|a| * σ) := by
    simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  by_cases ht_a : t ∈ Ioo (-|a| * σ) (|a| * σ)
  · rw [indicator_of_mem (hmem_iff.mpr ht_a), indicator_of_mem ht_a, neg_div_neg_eq t a]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_neg.ne
    congr 2; push_cast; field_simp [haC]
  · rw [indicator_of_notMem (mt hmem_iff.mp ht_a), indicator_of_notMem ht_a]

/-- **Unitary Fourier Intertwining**: for every $0 \le \sigma$, $a \ne 0$ with $|a| \le 1$,
$b \in \mathbb{C}$, and $f \in B^2_\sigma$,
$\mathfrak{F}(C_\phi f) = \widehat{C}_\phi(\mathfrak{F} f)$. -/
@[simp]
theorem paleyWienerFourier_compOp_apply {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (f : PaleyWienerSpace σ) :
    PaleyWienerSpace.paleyWienerFourier hσ (compOp hσ ha0 ha1 b f) =
      fourierCompOp hσ ha0 ha1 b (PaleyWienerSpace.paleyWienerFourier hσ f) := by
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · have hpsi_pos : 0 < -a := neg_pos.mpr ha_neg
    have hcomp_op : compOp hσ ha0 ha1 b =
        (compOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 0).comp
          (compOp hσ hpsi_pos.ne' (by simpa using ha1) b) := by
      rw [compOp_comp]; ext g z; simp [compOp_apply, affineSymbol_apply]
    rw [hcomp_op, ContinuousLinearMap.comp_apply, paleyWienerFourier_compOp_neg_one_zero,
      paleyWienerFourier_compOp_of_pos hσ hpsi_pos (by simpa using ha1) b f,
      ← ContinuousLinearMap.comp_apply, fourierCompOp_neg_factor hσ ha_neg ha1 b]
  · exact paleyWienerFourier_compOp_of_pos hσ ha_pos ha1 b f

/-- Operator-level unitary intertwining
$\mathfrak{F} \circ C_\phi = \widehat{C}_\phi \circ \mathfrak{F}$ between `compOp` on
`PaleyWienerSpace σ` and `fourierCompOp` on `L²[-σ, σ]`. -/
theorem paleyWienerFourier_compOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    (PaleyWienerSpace.paleyWienerFourier hσ).toLinearIsometry.toContinuousLinearMap.comp
        (compOp hσ ha0 ha1 b) =
      (fourierCompOp hσ ha0 ha1 b).comp
        (PaleyWienerSpace.paleyWienerFourier hσ).toLinearIsometry.toContinuousLinearMap := by
  ext f : 1; exact paleyWienerFourier_compOp_apply hσ ha0 ha1 b f

/-- Inverse Fourier intertwining
$\mathfrak{F}^{-1}(\widehat{C}_\phi F) = C_\phi(\mathfrak{F}^{-1} F)$. -/
theorem paleyWienerFourier_symm_fourierCompOp_apply {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (PaleyWienerSpace.paleyWienerFourier hσ).symm (fourierCompOp hσ ha0 ha1 b F) =
      compOp hσ ha0 ha1 b ((PaleyWienerSpace.paleyWienerFourier hσ).symm F) := by
  apply (PaleyWienerSpace.paleyWienerFourier hσ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, paleyWienerFourier_compOp_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Adjoint Formula on `L²[-σ, σ]`**: the Hilbert-space adjoint of $\widehat{C}_\phi$ is
$(\widehat{C}_\phi^\dagger F)(t) = \overline{e^{i b t}} F(a t)$, proved via the change of variables
$t = s / a$. -/
@[simp]
theorem adjoint_fourierCompOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    (fourierCompOp hσ ha0 ha1 b).adjoint = fourierCompOpAdjoint hσ ha0 ha1 b := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro F G
  let Fn : ℝ → ℂ := ⇑F; let Gn : ℝ → ℂ := ⇑G
  rw [L2.inner_def, L2.inner_def]
  have hlhs : (∫ t in Icc (-σ) σ, ⟪fourierCompOpAdjoint hσ ha0 ha1 b F t, G t⟫_ℂ) =
      ∫ t in Ioo (-σ) σ, Complex.exp (Complex.I * b * (t : ℂ)) * star (Fn (a * t)) * Gn t := by
    refine (integral_congr_ae ?_).trans (setIntegral_congr_set Ioo_ae_eq_Icc).symm
    filter_upwards [coeFn_fourierCompOpAdjoint hσ ha0 ha1 b F] with t ht
    rw [ht, RCLike.inner_apply, Complex.star_def.symm, star_mul', star_star]
    dsimp only [Fn, Gn]; ring
  have hrhs_ind : (∫ s in Icc (-σ) σ, ⟪F s, fourierCompOp hσ ha0 ha1 b G s⟫_ℂ) =
      ∫ s : ℝ, (Icc (-σ) σ).indicator (fun s ↦ star (Fn s) * fourierCompRaw σ a b Gn s) s := by
    rw [integral_indicator measurableSet_Icc]; refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierCompOp hσ ha0 ha1 b G] with s hs
    rw [hs, fourierCompRaw, RCLike.inner_apply, Complex.star_def]; dsimp only [Fn, Gn]; ring
  rw [hlhs, hrhs_ind]; symm
  let Q : ℝ → ℂ := (Ioo (-σ) σ).indicator fun t ↦
    ((|a| : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * b * (t : ℂ)) * star (Fn (a * t)) * Gn t)
  have hpt : ∀ s : ℝ, (Icc (-σ) σ).indicator
      (fun s ↦ star (Fn s) * fourierCompRaw σ a b Gn s) s = Q (a⁻¹ * s) := fun s ↦ by
    by_cases hs : s ∈ Ioo (-|a| * σ) (|a| * σ)
    · have hs_Icc : s ∈ Icc (-σ) σ := Ioo_abs_mul_subset_Icc hσ ha1 hs
      have ht : a⁻¹ * s ∈ Ioo (-σ) σ := (mem_Ioo_abs_mul_iff ha0 s).mp hs
      dsimp only [Q, fourierCompRaw]
      rw [indicator_of_mem hs_Icc, indicator_of_mem hs, indicator_of_mem ht,
        mul_inv_cancel_left₀ ha0 s, show Complex.I * b * (s : ℂ) / (a : ℂ) =
          Complex.I * b * ((a⁻¹ * s : ℝ) : ℂ) by
            have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
            push_cast; field_simp [haC],
        ← div_eq_inv_mul s a]; ring
    · have ht : a⁻¹ * s ∉ Ioo (-σ) σ := fun h ↦ hs ((mem_Ioo_abs_mul_iff ha0 s).mpr h)
      dsimp only [Q, fourierCompRaw]; rw [indicator_of_notMem ht]
      by_cases hs_Icc : s ∈ Icc (-σ) σ
      · rw [indicator_of_mem hs_Icc, indicator_of_notMem hs]; ring
      · rw [indicator_of_notMem hs_Icc]
  rw [funext hpt, Measure.integral_comp_mul_left Q a⁻¹, inv_inv]; dsimp only [Q]
  have ha_ne : ((|a| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ha0)
  rw [integral_indicator measurableSet_Ioo, integral_const_mul, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ ha_ne, one_mul]

/-- **Adjoint Fourier Intertwining**:
$\mathfrak{F}(C_\phi^\dagger f) = \widehat{C}_\phi^*(\mathfrak{F} f)$ for every
$f \in B^2_\sigma$. -/
@[simp]
theorem paleyWienerFourier_adjoint_compOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) (f : PaleyWienerSpace σ) :
    PaleyWienerSpace.paleyWienerFourier hσ ((compOp hσ ha0 ha1 b).adjoint f) =
      fourierCompOpAdjoint hσ ha0 ha1 b (PaleyWienerSpace.paleyWienerFourier hσ f) := by
  rw [← adjoint_fourierCompOp]; refine ext_inner_right ℂ fun H ↦ ?_
  obtain ⟨g, rfl⟩ := (PaleyWienerSpace.paleyWienerFourier hσ).surjective H
  rw [(PaleyWienerSpace.paleyWienerFourier hσ).inner_map_map,
    ContinuousLinearMap.adjoint_inner_left,
    ← (PaleyWienerSpace.paleyWienerFourier hσ).inner_map_map,
    paleyWienerFourier_compOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Inverse Fourier intertwining for adjoints:
$\mathfrak{F}^{-1}(\widehat{C}_\phi^* F) = C_\phi^\dagger(\mathfrak{F}^{-1} F)$. -/
theorem paleyWienerFourier_symm_fourierCompOpAdjoint_apply {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (PaleyWienerSpace.paleyWienerFourier hσ).symm (fourierCompOpAdjoint hσ ha0 ha1 b F) =
      (compOp hσ ha0 ha1 b).adjoint ((PaleyWienerSpace.paleyWienerFourier hσ).symm F) := by
  apply (PaleyWienerSpace.paleyWienerFourier hσ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, paleyWienerFourier_adjoint_compOp,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### 4. Boundary Specializations (`|a| = 1`), Exact Norms, and Normalization Witness -/

/-- When $|a| = 1$, the open indicator on $(-|a|\sigma, |a|\sigma) = (-\sigma, \sigma)$ agrees
almost everywhere with $[-\sigma, \sigma]$, simplifying $\widehat{C}_\phi$ to
$(\widehat{C}_\phi F)(t) = e^{i b t / a} F(t / a)$ a.e. on $[-\sigma, \sigma]$. -/
theorem coeFn_fourierCompOp_of_abs_eq_one {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (habs : |a| = 1) (b : ℂ) (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOp hσ ha0 ha1 b F : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp (Complex.I * b * (t : ℂ) / (a : ℂ)) * F (t / a) := by
  filter_upwards [coeFn_fourierCompOp hσ ha0 ha1 b F, ae_mem_Ioo_of_restrict_Icc σ] with t ht ht_Ioo
  rw [ht, habs]
  have ht1 : t ∈ Ioo (-1 * σ) (1 * σ) := by simpa using ht_Ioo
  rw [indicator_of_mem ht1]; simp

/-- Specialization of `fourierCompOp` for $a = 1$: multiplication by $e^{i b t}$ a.e. on
$[-\sigma, \sigma]$. -/
theorem coeFn_fourierCompOp_one {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOp hσ one_ne_zero (by norm_num) b F : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp (Complex.I * b * (t : ℂ)) * F t := by
  filter_upwards [coeFn_fourierCompOp_of_abs_eq_one hσ one_ne_zero (by norm_num) abs_one b F]
    with t ht
  simpa using ht

/-- Specialization of `fourierCompOp` for $a = -1$:
$(\widehat{C}_{-z+b} F)(t) = e^{-i b t} F(-t)$ a.e. on $[-\sigma, \sigma]$. -/
theorem coeFn_fourierCompOp_neg_one {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOp hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) b F : ℝ → ℂ)
      =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp (-Complex.I * b * (t : ℂ)) * F (-t) := by
  filter_upwards [coeFn_fourierCompOp_of_abs_eq_one hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num)
    (by norm_num) b F] with t ht
  rw [ht, show (t : ℝ) / (-1 : ℝ) = -t by ring]; congr 2; push_cast; ring

/-- Specialization of `fourierCompOpAdjoint` for $a = 1$: multiplication by $\overline{e^{i b t}}$
a.e. on $[-\sigma, \sigma]$. -/
theorem coeFn_fourierCompOpAdjoint_one {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOpAdjoint hσ one_ne_zero (by norm_num) b F : ℝ → ℂ)
      =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ star (Complex.exp (Complex.I * b * (t : ℂ))) * F t := by
  filter_upwards [coeFn_fourierCompOpAdjoint hσ one_ne_zero (by norm_num) b F] with t ht
  simpa using ht

/-- Specialization of `fourierCompOpAdjoint` for $a = -1$:
$(\widehat{C}_{-z+b}^* F)(t) = \overline{e^{i b t}} F(-t)$ a.e. on $[-\sigma, \sigma]$. -/
theorem coeFn_fourierCompOpAdjoint_neg_one {σ : ℝ} (hσ : 0 ≤ σ) (b : ℂ)
    (F : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    (fourierCompOpAdjoint hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) b F : ℝ → ℂ)
      =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ star (Complex.exp (Complex.I * b * (t : ℂ))) * F (-t) := by
  filter_upwards [coeFn_fourierCompOpAdjoint hσ (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) b F]
    with t ht
  simpa using ht

/-- When $b \in \mathbb{R}$ ($\mathrm{Im}(b) = 0$), `compOp` scales the norm of every
$f \in B^2_\sigma$ by the exact factor $|a|^{-1/2}$: $\|C_\phi f\| = |a|^{-1/2} \|f\|$. -/
theorem norm_compOp_apply_of_im_eq_zero {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) {b : ℂ} (hb : b.im = 0) (f : PaleyWienerSpace σ) :
    ‖compOp hσ ha0 ha1 b f‖ = |a| ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← (PaleyWienerSpace.paleyWienerFourier hσ).norm_map (compOp hσ ha0 ha1 b f),
    paleyWienerFourier_compOp_apply, norm_fourierCompOp_sq, hb]
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul,
    ← lp_norm_sq (PaleyWienerSpace.paleyWienerFourier hσ f),
    (PaleyWienerSpace.paleyWienerFourier hσ).norm_map, mul_pow, abs_rpow_neg_half_sq]

private lemma opNorm_compOp_eq_opNorm_fourierCompOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) :
    ‖compOp hσ ha0 ha1 b‖ = ‖fourierCompOp hσ ha0 ha1 b‖ := by
  let U := PaleyWienerSpace.paleyWienerFourier hσ
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [← U.norm_map (compOp hσ ha0 ha1 b f), paleyWienerFourier_compOp_apply]
      exact (ContinuousLinearMap.le_opNorm _ (U f)).trans_eq (by rw [U.norm_map]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ by
      rw [← U.symm.norm_map (fourierCompOp hσ ha0 ha1 b F),
        paleyWienerFourier_symm_fourierCompOp_apply]
      exact (ContinuousLinearMap.le_opNorm _ (U.symm F)).trans_eq (by rw [U.symm.norm_map]))

private lemma opNorm_fourierCompOp_ge_of_subinterval {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) {c d M : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ Icc (-σ) σ)
    (hM : ∀ u ∈ Icc c d, M ≤ -(b.im * u)) :
    |a| ^ (-(1 / 2 : ℝ)) * Real.exp M ≤ ‖fourierCompOp hσ ha0 ha1 b‖ := by
  let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hind_mem : MemLp ((Icc c d).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 μ :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top μ _))
  let F : Lp ℂ 2 μ := hind_mem.toLp ((Icc c d).indicator (fun _ : ℝ ↦ (1 : ℂ)))
  have hF_sq : ‖F‖ ^ 2 = d - c := by
    have h2 : (∫ u in Icc (-σ) σ, ‖F u‖ ^ 2) =
        ∫ u in Icc (-σ) σ, (Icc c d).indicator (fun _ : ℝ ↦ (1 : ℝ)) u :=
      integral_congr_ae (hind_mem.coeFn_toLp.mono fun u hu ↦ by
        dsimp only [F]; rw [hu]; by_cases hucd : u ∈ Icc c d <;> simp [hucd])
    rw [lp_norm_sq F, h2, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right hsub, setIntegral_const, Real.volume_real_Icc_of_le hcd.le,
      smul_eq_mul, mul_one]
  have hF_pos : 0 < ‖F‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖F‖ = 0 := le_antisymm hle (norm_nonneg F)
    linarith [show ‖F‖ ^ 2 = 0 by rw [h0]; ring]
  have hTF_sq : (|a| ^ (-(1 / 2 : ℝ)) * Real.exp M * ‖F‖) ^ 2 ≤
      ‖fourierCompOp hσ ha0 ha1 b F‖ ^ 2 := by
    rw [norm_fourierCompOp_sq, mul_pow, mul_pow, abs_rpow_neg_half_sq, hF_sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg a))
    have hlow : Real.exp M ^ 2 * (d - c) =
        ∫ u in Icc (-σ) σ, (Icc c d).indicator (fun _ : ℝ ↦ Real.exp (2 * M)) u := by
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub,
        setIntegral_const, Real.volume_real_Icc_of_le hcd.le, smul_eq_mul, mul_comm (d - c),
        ← Real.exp_nat_mul]
      congr 2
    rw [hlow]
    have hint_rhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * b.im * u) * ‖F u‖ ^ 2)
        (Icc (-σ) σ) volume := by
      simpa [IntegrableOn, μ, mul_comm] using IntegrableOn.mul_continuousOn
        (Lp.memLp F).norm.integrable_sq (Continuous.continuousOn (by fun_prop)) isCompact_Icc
    refine integral_mono_ae ((integrable_const (μ := μ) _).indicator measurableSet_Icc) hint_rhs ?_
    filter_upwards [hind_mem.coeFn_toLp] with u hu
    rw [hu]
    by_cases hucd : u ∈ Icc c d
    · simp only [indicator_of_mem hucd, norm_one, one_pow, mul_one]
      exact Real.exp_le_exp.mpr (by linarith [hM u hucd])
    · simp [hucd]
  exact le_of_mul_le_mul_right
    (((abs_le_of_sq_le_sq' hTF_sq (norm_nonneg _)).2).trans (ContinuousLinearMap.le_opNorm _ F))
    hF_pos

/-- **Exact Operator Norm of `fourierCompOp`**: for $\sigma > 0$, $a \ne 0$ with $|a| \le 1$, and
$b \in \mathbb{C}$, $\|\widehat{C}_\phi\| = |a|^{-1/2} e^{\sigma |\mathrm{Im}(b)|}$. -/
theorem opNorm_fourierCompOp {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    ‖fourierCompOp hσ.le ha0 ha1 b‖ = |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) := by
  refine le_antisymm (opNorm_compOp_eq_opNorm_fourierCompOp hσ.le ha0 ha1 b ▸
      opNorm_compOp_le hσ.le ha0 ha1 b) ?_
  have htend : Tendsto (fun δ : ℝ ↦ |a| ^ (-(1 / 2 : ℝ)) * Real.exp ((σ - δ) * |b.im|))
      (𝓝[>] 0) (𝓝 (|a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|))) :=
    Tendsto.mono_left (by simpa using (Continuous.tendsto (by fun_prop :
      Continuous fun δ : ℝ ↦ |a| ^ (-(1 / 2 : ℝ)) * Real.exp ((σ - δ) * |b.im|)) 0))
      nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hσ] with δ hδ
  rcases le_total 0 b.im with hbim | hbim
  · refine opNorm_fourierCompOp_ge_of_subinterval hσ.le ha0 ha1 b (c := -σ) (d := -σ + δ)
      (by linarith [hδ.1]) (fun u hu ↦ ⟨hu.1, by linarith [hu.2, hδ.2]⟩) fun u hu ↦ ?_
    rw [abs_of_nonneg hbim]; nlinarith [hu.2]
  · refine opNorm_fourierCompOp_ge_of_subinterval hσ.le ha0 ha1 b (c := σ - δ) (d := σ)
      (by linarith [hδ.1]) (fun u hu ↦ ⟨by linarith [hu.1, hδ.2], hu.2⟩) fun u hu ↦ ?_
    rw [abs_of_nonpos hbim]; nlinarith [hu.1]

/-- **Exact Operator Norm of `compOp`**: for $\sigma > 0$, $a \ne 0$ with $|a| \le 1$, and
$b \in \mathbb{C}$, $\|C_\phi\| = |a|^{-1/2} e^{\sigma |\mathrm{Im}(b)|}$. -/
theorem opNorm_compOp {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    ‖compOp hσ.le ha0 ha1 b‖ = |a| ^ (-(1 / 2 : ℝ)) * Real.exp (σ * |b.im|) := by
  rw [opNorm_compOp_eq_opNorm_fourierCompOp, opNorm_fourierCompOp hσ ha0 ha1 b]

/-- When $\sigma > 0$ and $b \in \mathbb{R}$ ($\mathrm{Im}(b) = 0$), $\|C_\phi\| = |a|^{-1/2}$. -/
theorem opNorm_compOp_of_im_eq_zero {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    {b : ℂ} (hb : b.im = 0) :
    ‖compOp hσ.le ha0 ha1 b‖ = |a| ^ (-(1 / 2 : ℝ)) := by
  rw [opNorm_compOp hσ ha0 ha1 b, hb, abs_zero, mul_zero, Real.exp_zero, mul_one]

/-- Every unnormalized exponential $t \mapsto e^{-i \overline{w} t}$ belongs to
$L^2[-\sigma, \sigma]$. -/
theorem memLp_exp_neg_I_star_mul (σ : ℝ) (w : ℂ) :
    MemLp (fun t : ℝ ↦ Complex.exp (-Complex.I * star w * (t : ℂ)))
      2 (volume.restrict (Icc (-σ) σ)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-σ) σ)) := ⟨by simp⟩
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
    (Real.exp (|σ| * |w.im|)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Complex.norm_exp, show (-Complex.I * star w * (t : ℂ)).re = -(w.im * t) by
    simp [Complex.mul_re, Complex.mul_im]]
  refine Real.exp_le_exp.mpr ?_
  have ht_abs : |t| ≤ |σ| :=
    abs_le.mpr ⟨by linarith [ht.1, le_abs_self σ], by linarith [ht.2, le_abs_self σ]⟩
  calc -(w.im * t) ≤ |-(w.im * t)| := le_abs_self _
    _ = |w.im| * |t| := by rw [abs_neg, abs_mul]
    _ ≤ |w.im| * |σ| := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
    _ = |σ| * |w.im| := mul_comm _ _

/-- **Counterexample to Unnormalized Reproducing-Kernel Fourier Formula**: under the unitary
synthesis map
$(\mathfrak{F}^{-1} F)(z) = (2\pi)^{-1/2} \int_{-\sigma}^\sigma F(t) e^{i z t}\,\mathrm{d}t$ at
$\sigma = \pi$ and $w = 0$, the inverse Fourier transform of the unnormalized exponential
$t \mapsto e^{-i \overline{0} t} = 1$ evaluates to $\sqrt{2\pi} \ne 1 = k_0(0)$, witnessing the
missing $(2\pi)^{-1/2}$ factor in $(\mathfrak{F} k_w)(t) = (2\pi)^{-1/2} e^{-i \overline{w} t}$. -/
theorem reproducingKernel_fourier_missing_two_pi_counterexample :
    (PaleyWienerSpace.paleyWienerFourier Real.pi_pos.le).symm
        ((memLp_exp_neg_I_star_mul Real.pi 0).toLp
          (fun t : ℝ ↦ Complex.exp (-Complex.I * star (0 : ℂ) * (t : ℂ)))) ≠
      PaleyWienerSpace.reproducingKernel Real.pi_pos.le 0 := by
  intro heq
  have heval := congr_arg (fun g : PaleyWienerSpace Real.pi ↦ g 0) heq
  rw [PaleyWienerSpace.reproducingKernel_pi_zero_apply_zero,
    PaleyWienerSpace.paleyWienerFourier_symm_apply] at heval
  have hint : (∫ t in Icc (-Real.pi) Real.pi,
      ((memLp_exp_neg_I_star_mul Real.pi 0).toLp
        (fun t : ℝ ↦ Complex.exp (-Complex.I * star (0 : ℂ) * (t : ℂ)))) t *
        Complex.exp (Complex.I * 0 * (t : ℂ))) = (2 * Real.pi : ℂ) := by
    have hcongr : (∫ t in Icc (-Real.pi) Real.pi,
        ((memLp_exp_neg_I_star_mul Real.pi 0).toLp
          (fun t : ℝ ↦ Complex.exp (-Complex.I * star (0 : ℂ) * (t : ℂ)))) t *
          Complex.exp (Complex.I * 0 * (t : ℂ))) = ∫ _ in Icc (-Real.pi) Real.pi, (1 : ℂ) :=
      integral_congr_ae ((memLp_exp_neg_I_star_mul Real.pi 0).coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht]; simp)
    rw [hcongr, setIntegral_const, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]),
      sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]; push_cast; rfl
  rw [hint] at heval
  have hre := congr_arg Complex.re heval
  have hlhs_re : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (2 * Real.pi : ℂ)).re =
      Real.sqrt (2 * Real.pi) := by
    rw [show (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (2 * Real.pi : ℂ)) =
        (((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, inv_mul_eq_div, Real.div_sqrt]
  rw [hlhs_re, Complex.one_re] at hre
  have hgt : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]; linarith [Real.two_le_pi]
  linarith

end Papers.arxiv_2411_01339
