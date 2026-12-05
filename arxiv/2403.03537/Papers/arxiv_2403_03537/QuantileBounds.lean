module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03537.GeneralizedChiSquare

import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.ChiSquared.Support
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Local Lipschitz Regularity and Quantile Comparison Inequalities

This module establishes local Lipschitz regularity of the inverse generalized chi-square
survival function $\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}$ and its square root on $(0, 1)$,
together with strict stochastic dominance and quantile comparison inequalities between standard
normal, chi-square, and generalized chi-square distributions.

## Main declarations

* `Papers.«arxiv-2403.03537».exists_lipschitz_genChiSqInvTail` and
  `Papers.«arxiv-2403.03537».exists_lipschitz_sqrt_genChiSqInvTail`: local Lipschitz regularity of
  $\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}$ and its square root on $(0, 1)$.
* `Papers.«arxiv-2403.03537».stdNormalTail_div_sqrt_lt_genChiSqTail_sq` and
  `Papers.«arxiv-2403.03537».stdNormalInvTail_lt_sqrt_genChiSqInvTail_div_sqrt`: single-coordinate
  comparison between $\mathcal{N}(0, 1)$ and $\chi^2_{\mathbf{w}, m}$ quantiles.
* `Papers.«arxiv-2403.03537».mul_chiSqInvTail_le_genChiSqInvTail`,
  `Papers.«arxiv-2403.03537».genChiSqInvTail_le_mul_chiSqInvTail`,
  `Papers.«arxiv-2403.03537».mul_chiSqInvTail_lt_genChiSqInvTail`, and
  `Papers.«arxiv-2403.03537».genChiSqInvTail_lt_mul_chiSqInvTail`: non-strict and strict extremal
  weight sandwiches for $\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}$ in terms of
  $\mathsf{Q}^{-1}_{\chi^2_m}$.
* `Papers.«arxiv-2403.03537».stdNormalInvTail_lt_sqrt_chiSqInvTail`: comparison between
  $\mathsf{Q}^{-1}_{\mathcal{N}}(\varepsilon)$ and
  $\sqrt{\mathsf{Q}^{-1}_{\chi^2_{k-1}}(\varepsilon)}$.
* `Papers.«arxiv-2403.03537».chiSqTail_pred_lt` and
  `Papers.«arxiv-2403.03537».chiSqInvTail_lt_succ`: strict degree monotonicity of chi-square
  survival and inverse survival functions.

## Source correspondence

* `results.tex:149, 153, 157` (`\eqref{eq:qcomp1}`, `\eqref{eq:qcomp2}`), `apdx_compchino.tex:3-9`:
  `stdNormalTail_div_sqrt_lt_genChiSqTail_sq`,
  `stdNormalInvTail_lt_sqrt_genChiSqInvTail_div_sqrt`.
* `results.tex:185` (`\eqref{eq:q_fun_g}`): `stdNormalInvTail_lt_sqrt_chiSqInvTail`.
* `Proposition \ref{chis_coro}` (`results.tex:188-208`, `\eqref{eq:ind3}`):
  `chiSqTail_pred_lt`, `chiSqInvTail_lt_succ`.
* `part1proof.tex:217` (`\eqref{eq:ts}`), `part2proof.tex:65` (`Lemma \ref{spectrum}`):
  `exists_lipschitz_genChiSqInvTail`, `exists_lipschitz_sqrt_genChiSqInvTail`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_03537

local instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

local instance : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one

local instance : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.nullSingletonClass_chiSquaredMeasure one_pos

local instance (d : ℕ) : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)

@[fun_prop]
private lemma measurable_weightedSum {m : ℕ} (w : Fin m → ℝ) :
    Measurable fun u : Fin m → ℝ ↦ ∑ i : Fin m, w i * u i :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

@[fun_prop]
private lemma measurable_weightedSqSum {m : ℕ} (w : Fin m → ℝ) :
    Measurable fun y : Fin m → ℝ ↦ ∑ i : Fin m, w i * (y i) ^ 2 :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).pow_const 2)

private lemma chiSquaredMeasure_Ioo_pos {k l r : ℝ} (hk : 0 < k) (hl : 0 ≤ l) (hlr : l < r) :
    0 < TauCeti.Probability.chiSquaredMeasure k (Ioo l r) := by
  have hmid : (l + r) / 2 ∈ (TauCeti.Probability.chiSquaredMeasure k).support := by
    rw [TauCeti.Probability.support_chiSquaredMeasure, ite_eq_right hk.ne', ite_eq_left hk]
    exact mem_Ici.mpr (by linarith)
  exact (Measure.mem_support_iff_forall _).mp hmid (Ioo l r)
    (Ioo_mem_nhds (by linarith) (by linarith))

private lemma nullSingletonClass_chiSqNat {d : ℕ} (hd : 0 < d) :
    NullSingletonClass (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
  TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr hd)

private lemma ae_nonneg_pi_chiSquared_one (m : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1),
      ∀ i : Fin m, 0 ≤ u i :=
  Filter.eventually_all.mpr fun _ ↦
    Measure.tendsto_eval_ae_ae.eventually (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1)

/-! ### Section 1: Local Lipschitz continuity of `genChiSqInvTail` and its square root -/

private lemma chiSquaredPDFReal_one_ge_of_Ioc {M t : ℝ} (ht0 : 0 < t) (htM : t ≤ M) :
    TauCeti.Probability.chiSquaredPDFReal 1 M ≤ TauCeti.Probability.chiSquaredPDFReal 1 t := by
  have hM0 : 0 < M := ht0.trans_le htM
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hM0.le,
    TauCeti.Probability.chiSquaredPDFReal_of_nonneg ht0.le]
  have hpow : M ^ ((1 : ℝ) / 2 - 1) ≤ t ^ ((1 : ℝ) / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos ht0 htM (by norm_num)
  have hexp : Real.exp (-M / 2) ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith)
  have hdenom : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.Gamma (1 / 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  exact div_le_div_of_nonneg_right
    (mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos ht0 _).le) hdenom.le

private lemma chiSquaredPDFReal_one_pos {M : ℝ} (hM : 0 < M) :
    0 < TauCeti.Probability.chiSquaredPDFReal 1 M := by
  rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hM.le]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _))
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by norm_num)))

private lemma cdf_chiSquared_one_sub_ge {M a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbM : b ≤ M) :
    TauCeti.Probability.chiSquaredPDFReal 1 M * (b - a) ≤
      cdf (TauCeti.Probability.chiSquaredMeasure 1) b -
        cdf (TauCeti.Probability.chiSquaredMeasure 1) a := by
  have hdens : TauCeti.Probability.chiSquaredMeasure 1 =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.Probability.chiSquaredPDFReal 1 t) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity one_pos,
      funext (TauCeti.Probability.chiSquaredPDF_eq_ofReal 1)]
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.chiSquaredPDFReal 1 :=
    ae_of_all _ (TauCeti.Probability.chiSquaredPDFReal_nonneg zero_le_one)
  have hint : Integrable (TauCeti.Probability.chiSquaredPDFReal 1) volume := by
    rw [funext (TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal 1)]
    exact TauCeti.Probability.integrable_gammaPDFReal (by norm_num) (by norm_num)
  rw [TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hdens (by fun_prop) hnn,
    intervalIntegral.integral_of_le hab]
  calc TauCeti.Probability.chiSquaredPDFReal 1 M * (b - a)
      = TauCeti.Probability.chiSquaredPDFReal 1 M * volume.real (Ioc a b) := by
        rw [Real.volume_real_Ioc_of_le hab]
    _ ≤ ∫ t in Ioc a b, TauCeti.Probability.chiSquaredPDFReal 1 t :=
        setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
          (fun t ht ↦ chiSquaredPDFReal_one_ge_of_Ioc (ha0.trans ht.1) (ht.2.trans hbM))
          hint.integrableOn

private lemma exists_linear_lower_bound_genChiSqTail_sub {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c₀ > 0, ∀ x y, x₀ / 2 ≤ x → x ≤ y → y ≤ 2 * x₀ →
      c₀ * (y - x) ≤ genChiSqTail w x - genChiSqTail w y := by
  let i₀ : Fin m := ⟨0, hm⟩
  set u_max := 2 * x₀ / w i₀
  set c_pdf := TauCeti.Probability.chiSquaredPDFReal 1 u_max
  have hc_pdf : 0 < c_pdf := chiSquaredPDFReal_one_pos (div_pos (by linarith) (hw i₀))
  obtain ⟨p₀, hp₀, hp₀_bound⟩ :=
    exists_pos_cdf_genChiSquaredUnitMeasure_sub_ge hm hw (δ := x₀ / 4) (by linarith)
  refine ⟨(c_pdf / w i₀) * p₀, mul_pos (div_pos hc_pdf (hw i₀)) hp₀, fun x y hx hxy hy ↦ ?_⟩
  rw [genChiSqTail_eq_one_sub_cdf hm hw x, genChiSqTail_eq_one_sub_cdf hm hw y]
  have hsub : 1 - cdf (genChiSquaredUnitMeasure w) x - (1 - cdf (genChiSquaredUnitMeasure w) y) =
      cdf (genChiSquaredUnitMeasure w) y - cdf (genChiSquaredUnitMeasure w) x := by ring
  rw [hsub, show (c_pdf / w i₀) * p₀ * (y - x) = ((c_pdf / w i₀) * (y - x)) * p₀ by ring]
  refine hp₀_bound x y ((c_pdf / w i₀) * (y - x)) hxy fun s hs ↦ ?_
  have hxs_pos : 0 < (x - s) / w i₀ := div_pos (by linarith [hs.2]) (hw i₀)
  have hxys : (x - s) / w i₀ ≤ (y - s) / w i₀ :=
    div_le_div_of_nonneg_right (by linarith) (hw i₀).le
  have hys_max : (y - s) / w i₀ ≤ u_max :=
    div_le_div_of_nonneg_right (by linarith [hs.1]) (hw i₀).le
  have hinc := cdf_chiSquared_one_sub_ge hxs_pos hxys hys_max
  rwa [show (y - s) / w i₀ - (x - s) / w i₀ = (y - x) / w i₀ by ring,
    show c_pdf * ((y - x) / w i₀) = (c_pdf / w i₀) * (y - x) by ring] at hinc

/-- Local Lipschitz continuity of `genChiSqInvTail w` at every interior level
$\varepsilon_0 \in (0, 1)$ when $m > 0$ and all weights $w_i > 0$. -/
theorem exists_lipschitz_genChiSqInvTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 1) :
    ∃ δ > 0, ∃ L > 0, ∀ ε', |ε' - ε₀| < δ →
      ε' ∈ Ioo 0 1 ∧ |genChiSqInvTail w ε' - genChiSqInvTail w ε₀| ≤ L * |ε' - ε₀| := by
  set x₀ := genChiSqInvTail w ε₀
  have hx₀ : 0 < x₀ := genChiSqInvTail_pos hm hw hε₀
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_linear_lower_bound_genChiSqTail_sub hm hw hx₀
  set ε_low := genChiSqTail w (2 * x₀)
  set ε_high := genChiSqTail w (x₀ / 2)
  have hε₀_eq : genChiSqTail w x₀ = ε₀ := genChiSqTail_genChiSqInvTail hm hw hε₀
  have hlow_pos : 0 < ε_low := genChiSqTail_pos hm hw (2 * x₀)
  have hhigh_lt : ε_high < 1 := genChiSqTail_lt_one hm hw (half_pos hx₀)
  have hlow_lt_ε₀ : ε_low < ε₀ :=
    hε₀_eq ▸ genChiSqTail_lt_genChiSqTail hm hw hx₀.le (by linarith)
  have hε₀_lt_high : ε₀ < ε_high :=
    hε₀_eq ▸ genChiSqTail_lt_genChiSqTail hm hw (half_pos hx₀).le (by linarith)
  set δ := min (ε₀ - ε_low) (ε_high - ε₀)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hlow_lt_ε₀) (sub_pos.mpr hε₀_lt_high)
  refine ⟨δ, hδ, c₀⁻¹, inv_pos.mpr hc₀_pos, fun ε' hε' ↦ ?_⟩
  have habs := abs_lt.mp hε'
  have h₁ : ε_low < ε' := by linarith [min_le_left (ε₀ - ε_low) (ε_high - ε₀)]
  have h₂ : ε' < ε_high := by linarith [min_le_right (ε₀ - ε_low) (ε_high - ε₀)]
  have hε'_mem : ε' ∈ Ioo 0 1 := ⟨hlow_pos.trans h₁, h₂.trans hhigh_lt⟩
  refine ⟨hε'_mem, ?_⟩
  set x' := genChiSqInvTail w ε'
  have hx'_low : x₀ / 2 ≤ x' := by
    have hlt := strictAntiOn_genChiSqInvTail hm hw hε'_mem ⟨hε₀.1.trans hε₀_lt_high, hhigh_lt⟩ h₂
    rw [genChiSqInvTail_genChiSqTail hm hw (half_pos hx₀)] at hlt
    exact hlt.le
  have hx'_high : x' ≤ 2 * x₀ := by
    have hlt := strictAntiOn_genChiSqInvTail hm hw ⟨hlow_pos, hlow_lt_ε₀.trans hε₀.2⟩ hε'_mem h₁
    rw [genChiSqInvTail_genChiSqTail hm hw (by linarith : 0 < 2 * x₀)] at hlt
    exact hlt.le
  have hε'_eq : genChiSqTail w x' = ε' := genChiSqTail_genChiSqInvTail hm hw hε'_mem
  have habs_bound : c₀ * |x' - x₀| ≤ |ε' - ε₀| := by
    rcases le_total x' x₀ with hle | hle
    · have hb := hc₀_bound x' x₀ hx'_low hle (by linarith)
      rw [hε'_eq, hε₀_eq] at hb
      have hnn : 0 ≤ ε' - ε₀ := (mul_nonneg hc₀_pos.le (sub_nonneg.mpr hle)).trans hb
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_of_nonneg hnn]
      exact hb
    · have hb := hc₀_bound x₀ x' (by linarith) hle hx'_high
      rw [hε'_eq, hε₀_eq] at hb
      have hnp : ε' - ε₀ ≤ 0 := by
        linarith [mul_nonneg hc₀_pos.le (sub_nonneg.mpr hle)]
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos hnp, neg_sub]
      exact hb
  exact (le_inv_mul_iff₀ hc₀_pos).mpr habs_bound

/-- Local Lipschitz continuity of $\varepsilon \mapsto \sqrt{\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w},
m}}(\varepsilon)}$ at every interior level $\varepsilon_0 \in (0, 1)$ when $m > 0$ and all weights
$w_i > 0$. -/
theorem exists_lipschitz_sqrt_genChiSqInvTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 1) :
    ∃ δ > 0, ∃ L > 0, ∀ ε', |ε' - ε₀| < δ →
      |√(genChiSqInvTail w ε') - √(genChiSqInvTail w ε₀)| ≤ L * |ε' - ε₀| := by
  obtain ⟨δ, hδ, L, hL, hlip⟩ := exists_lipschitz_genChiSqInvTail hm hw hε₀
  set x₀ := genChiSqInvTail w ε₀
  have hx₀ : 0 < x₀ := genChiSqInvTail_pos hm hw hε₀
  have hsqrt_x₀ : 0 < √x₀ := Real.sqrt_pos.mpr hx₀
  refine ⟨δ, hδ, L / √x₀, div_pos hL hsqrt_x₀, fun ε' hε' ↦ ?_⟩
  obtain ⟨hε'_mem, hdiff⟩ := hlip ε' hε'
  set x' := genChiSqInvTail w ε'
  have hx' : 0 ≤ x' := (genChiSqInvTail_pos hm hw hε'_mem).le
  have hsq_id : (√x' - √x₀) * (√x' + √x₀) = x' - x₀ := by
    nlinarith [Real.sq_sqrt hx', Real.sq_sqrt hx₀.le]
  have hsum_ge : √x₀ ≤ √x' + √x₀ := le_add_of_nonneg_left (Real.sqrt_nonneg x')
  have hprod : |√x' - √x₀| * √x₀ ≤ |x' - x₀| := by
    calc |√x' - √x₀| * √x₀
        ≤ |√x' - √x₀| * (√x' + √x₀) := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |(√x' - √x₀) * (√x' + √x₀)| := by
          rw [abs_mul, abs_of_pos (hsqrt_x₀.trans_le hsum_ge)]
      _ = |x' - x₀| := by rw [hsq_id]
  calc |√x' - √x₀| ≤ |x' - x₀| / √x₀ := (le_div_iff₀ hsqrt_x₀).mpr hprod
    _ ≤ (L * |ε' - ε₀|) / √x₀ := div_le_div_of_nonneg_right hdiff hsqrt_x₀.le
    _ = (L / √x₀) * |ε' - ε₀| := by ring

/-! ### Section 2: Quantile comparison propositions -/

/-- Single-coordinate survival comparison: for positive weights $w_i > 0$, any coordinate $j$, and
$y \ge 0$, $\mathsf{Q}_{\mathcal{N}}(y / \sqrt{w_j}) < \mathsf{Q}_{\chi^2_{\mathbf{w}, m}}(y^2)$. -/
theorem stdNormalTail_div_sqrt_lt_genChiSqTail_sq {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 < w i) (j : Fin m) {y : ℝ} (hy : 0 ≤ y) :
    stdNormalTail (y / √(w j)) < genChiSqTail w (y ^ 2) := by
  set d := y / √(w j)
  have hd : 0 ≤ d := div_nonneg hy (Real.sqrt_nonneg (w j))
  have hd_sq : d ^ 2 = y ^ 2 / w j := by dsimp [d]; rw [div_pow, Real.sq_sqrt (hw j).le]
  have hlt_two : stdNormalTail d < 2 * stdNormalTail d := by linarith [stdNormalTail_pos d]
  rw [← measureReal_sq_ge_sq_gaussianReal hd, hd_sq] at hlt_two
  let P := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have heval : (gaussianReal 0 1).real {z : ℝ | z ^ 2 ≥ y ^ 2 / w j} =
      P.real {z : Fin m → ℝ | (z j) ^ 2 ≥ y ^ 2 / w j} := by
    have hmp := (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j).map_eq
    have hmeas : MeasurableSet {z : ℝ | z ^ 2 ≥ y ^ 2 / w j} :=
      measurableSet_le measurable_const (measurable_id.pow_const 2)
    rw [← hmp, map_measureReal_apply (measurable_pi_apply j) hmeas]
    rfl
  have hmono : P.real {z : Fin m → ℝ | (z j) ^ 2 ≥ y ^ 2 / w j} ≤ genChiSqTail w (y ^ 2) := by
    rw [genChiSqTail_def, tailProb_def, ← map_sum_mul_sq_pi_gaussianReal w,
      map_measureReal_apply (measurable_weightedSqSum w) measurableSet_Ici]
    refine measureReal_mono fun z hz ↦ ?_
    simp only [ge_iff_le, mem_ofPred_eq] at hz
    simp only [mem_preimage, mem_Ici]
    exact ((div_le_iff₀' (hw j)).mp hz).trans
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg (z i))) (Finset.mem_univ j))
  exact hlt_two.trans_le (heval.trans_le hmono)

/-- Single-coordinate inverse tail bound: for positive weights $w_i > 0$, any coordinate $j$, and
$\varepsilon \in (0, 1)$,
$\mathsf{Q}^{-1}_{\mathcal{N}}(\varepsilon) <
\sqrt{\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}(\varepsilon)} / \sqrt{w_j}$. -/
theorem stdNormalInvTail_lt_sqrt_genChiSqInvTail_div_sqrt {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 < w i) (j : Fin m) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    stdNormalInvTail ε < √(genChiSqInvTail w ε) / √(w j) := by
  have hm : 0 < m := j.pos
  set y := √(genChiSqInvTail w ε)
  have hy_sq : y ^ 2 = genChiSqInvTail w ε :=
    Real.sq_sqrt (genChiSqInvTail_pos hm hw hε).le
  rw [stdNormalInvTail_lt_iff hε]
  have hcomp := stdNormalTail_div_sqrt_lt_genChiSqTail_sq hw j (y := y)
    (Real.sqrt_nonneg (genChiSqInvTail w ε))
  rwa [hy_sq, genChiSqTail_genChiSqInvTail hm hw hε] at hcomp

/-- Pointwise weight monotonicity of `genChiSqTail`: if $v_i \le w_i$ for all $i$, then
`genChiSqTail v c ≤ genChiSqTail w c`. -/
theorem genChiSqTail_mono_weights {m : ℕ} {v w : Fin m → ℝ} (hvw : ∀ i : Fin m, v i ≤ w i)
    (c : ℝ) : genChiSqTail v c ≤ genChiSqTail w c := by
  rw [genChiSqTail_def, genChiSqTail_def, tailProb_def, tailProb_def,
    genChiSquaredUnitMeasure_eq_map, genChiSquaredUnitMeasure_eq_map,
    map_measureReal_apply (measurable_weightedSum v) measurableSet_Ici,
    map_measureReal_apply (measurable_weightedSum w) measurableSet_Ici]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_nonneg_pi_chiSquared_one m] with u hu hv_mem
  simp only [mem_preimage, mem_Ici] at hv_mem ⊢
  exact hv_mem.trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hvw i) (hu i))

/-- Pointwise weight monotonicity of `genChiSqInvTail` on $(0, 1)$. -/
theorem genChiSqInvTail_mono_weights {m : ℕ} {v w : Fin m → ℝ}
    (hm : 0 < m) (hv : ∀ i : Fin m, 0 < v i) (hvw : ∀ i : Fin m, v i ≤ w i)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    genChiSqInvTail v ε ≤ genChiSqInvTail w ε := by
  have hw : ∀ i : Fin m, 0 < w i := fun i ↦ (hv i).trans_le (hvw i)
  rw [← not_lt, genChiSqInvTail_lt_iff hm hw hε, not_lt]
  calc ε = genChiSqTail v (genChiSqInvTail v ε) := (genChiSqTail_genChiSqInvTail hm hv hε).symm
    _ ≤ genChiSqTail w (genChiSqInvTail v ε) := genChiSqTail_mono_weights hvw _

/-- Strict stochastic dominance of `genChiSqTail` for positive weight vectors: if $0 < v_i \le w_i$
for all $i$ and $v_j < w_j$ for some $j$, then `genChiSqTail v c < genChiSqTail w c` for $c > 0$. -/
theorem genChiSqTail_lt_of_le_of_exists_lt {m : ℕ} {v w : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) (hvw : ∀ i : Fin m, v i ≤ w i)
    (hlt : ∃ j : Fin m, v j < w j) {c : ℝ} (hc : 0 < c) :
    genChiSqTail v c < genChiSqTail w c := by
  classical
  obtain ⟨j, hj⟩ := hlt
  have hm : 0 < m := j.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hwj : 0 < w j := (hv j).trans hj
  let P := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1
  let Ev : Set (Fin m → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ c ≤ ∑ i, v i * u i}
  let Ew : Set (Fin m → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ c ≤ ∑ i, w i * u i}
  have hEv_meas : MeasurableSet Ev := by
    rw [show Ev = (⋂ i : Fin m, {u : Fin m → ℝ | 0 ≤ u i}) ∩
      {u | c ≤ ∑ i, v i * u i} by ext; simp [Ev]]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i))
      |>.inter (measurableSet_le measurable_const (measurable_weightedSum v))
  have htail_eq (z : Fin m → ℝ) :
      P.real {u | (∀ i, 0 ≤ u i) ∧ c ≤ ∑ i, z i * u i} = genChiSqTail z c := by
    rw [genChiSqTail_def, tailProb_def, genChiSquaredUnitMeasure_eq_map,
      map_measureReal_apply (measurable_weightedSum z) measurableSet_Ici]
    exact measureReal_congr ((ae_nonneg_pi_chiSquared_one m).mono fun _ hu ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩)
  have hsub : Ev ⊆ Ew := fun _ ⟨hu0, huc⟩ ↦
    ⟨hu0, huc.trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hvw i) (hu0 i))⟩
  rw [← htail_eq v, ← htail_eq w]
  have hsdiff : P.real Ew - P.real Ev = P.real (Ew \ Ev) := (measureReal_sdiff hsub hEv_meas).symm
  suffices hpos : 0 < P.real (Ew \ Ev) by linarith
  have hdiv_lt : c / w j < c / v j := div_lt_div_of_pos_left hc (hv j) hj
  set a := (2 * (c / w j) + c / v j) / 3 with ha_def
  set b := (c / w j + 2 * (c / v j)) / 3 with hb_def
  have ha_gt : c / w j < a := by linarith [ha_def]
  have hab : a < b := by linarith [ha_def, hb_def]
  have hb_lt : b < c / v j := by linarith [hb_def]
  set δ := c - v j * b with hδ_def
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀' (hv j)).mp hb_lt)
  let v_max := Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ v
  have hv_max_pos : 0 < v_max := (hv j).trans_le (Finset.le_sup' v (Finset.mem_univ j))
  let box : Set (Fin m → ℝ) :=
    univ.pi fun i ↦ if i = j then Ioo a b else Ioo 0 (δ / ((m : ℝ) * v_max))
  have hbox_sub : box ⊆ Ew \ Ev := by
    intro u hu
    have hu' (i : Fin m) : u i ∈ if i = j then Ioo a b else Ioo 0 (δ / ((m : ℝ) * v_max)) :=
      hu i (mem_univ i)
    have huj : u j ∈ Ioo a b := by simpa using hu' j
    have hui_pos (i : Fin m) : 0 ≤ u i := by
      by_cases hij : i = j
      · subst hij; exact ((div_pos hc hwj).trans ha_gt |>.trans huj.1).le
      · have hi := hu' i; rw [ite_eq_right hij] at hi; exact hi.1.le
    refine ⟨⟨hui_pos, ?_⟩, fun ⟨_, hsum⟩ ↦ ?_⟩
    · exact (((div_lt_iff₀' hwj).mp ha_gt).trans (mul_lt_mul_of_pos_left huj.1 hwj)).le.trans
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg ((hv i).trans_le (hvw i)).le (hui_pos i))
          (Finset.mem_univ j))
    · have hrest : ∑ i ∈ Finset.univ.erase j, v i * u i ≤ ((m - 1 : ℕ) : ℝ) * (δ / m) := by
        calc ∑ i ∈ Finset.univ.erase j, v i * u i
            ≤ ∑ _ ∈ Finset.univ.erase j, (δ / (m : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
              have hui := hu' i; rw [ite_eq_right (Finset.ne_of_mem_erase hi)] at hui
              calc v i * u i ≤ v_max * (δ / ((m : ℝ) * v_max)) :=
                    mul_le_mul (Finset.le_sup' v (Finset.mem_univ i)) hui.2.le
                      (hui_pos i) hv_max_pos.le
                _ = δ / (m : ℝ) := by have hne := hv_max_pos.ne'; field_simp [hne]
          _ = ((m - 1 : ℕ) : ℝ) * (δ / m) := by
              simp [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j)]
      have hlt_m : ((m - 1 : ℕ) : ℝ) < m := by exact_mod_cast Nat.sub_lt hm one_pos
      have hrest_lt : ((m - 1 : ℕ) : ℝ) * (δ / m) < δ :=
        (mul_lt_mul_of_pos_right hlt_m (div_pos hδ hm_pos)).trans_eq (mul_div_cancel₀ δ hm_pos.ne')
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
      linarith [mul_lt_mul_of_pos_left huj.2 (hv j)]
  have hbox_pos : 0 < P box := by
    rw [Measure.pi_pi]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun i _ ↦ ?_
    split_ifs
    · exact chiSquaredMeasure_Ioo_pos one_pos ((div_pos hc hwj).le.trans ha_gt.le) hab
    · exact chiSquaredMeasure_Ioo_pos one_pos le_rfl (div_pos hδ (mul_pos hm_pos hv_max_pos))
  exact ENNReal.toReal_pos (hbox_pos.trans_le (measure_mono hbox_sub)).ne' (measure_ne_top _ _)

/-- Strict dominance of `genChiSqInvTail` for positive weight vectors on $(0, 1)$. -/
theorem genChiSqInvTail_lt_of_le_of_exists_lt {m : ℕ} {v w : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) (hvw : ∀ i : Fin m, v i ≤ w i)
    (hlt : ∃ j : Fin m, v j < w j) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    genChiSqInvTail v ε < genChiSqInvTail w ε := by
  obtain ⟨j, hj⟩ := hlt
  have hm : 0 < m := j.pos
  let _ := nullSingletonClass_genChiSquaredUnitMeasure hm hv
  let _ := nullSingletonClass_genChiSquaredUnitMeasure hm (fun i ↦ (hv i).trans_le (hvw i))
  rw [genChiSqInvTail_def, genChiSqInvTail_def]
  refine invTailProb_lt_invTailProb_of_tailProb_lt hε ?_
  rw [← genChiSqTail_def, ← genChiSqTail_def, ← genChiSqInvTail_def]
  exact genChiSqTail_lt_of_le_of_exists_lt hv hvw ⟨j, hj⟩ (genChiSqInvTail_pos hm hv hε)

/-- Non-strict lower stochastic sandwich for `genChiSqInvTail` on $(0, 1)$. -/
theorem mul_chiSqInvTail_le_genChiSqInvTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w) * chiSqInvTail m ε ≤
      genChiSqInvTail w ε := by
  set hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩
  have hw_min : 0 < Finset.univ.inf' hne w := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hw i
  rw [← genChiSqInvTail_const hw_min.le hε]
  exact genChiSqInvTail_mono_weights hm (fun _ ↦ hw_min)
    (fun i ↦ Finset.inf'_le w (Finset.mem_univ i)) hε

/-- Non-strict upper stochastic sandwich for `genChiSqInvTail` on $(0, 1)$. -/
theorem genChiSqInvTail_le_mul_chiSqInvTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    genChiSqInvTail w ε ≤
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w) * chiSqInvTail m ε := by
  have hw_max : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w :=
    (hw ⟨0, hm⟩).trans_le (Finset.le_sup' w (Finset.mem_univ ⟨0, hm⟩))
  rw [← genChiSqInvTail_const hw_max.le hε]
  exact genChiSqInvTail_mono_weights hm hw (fun i ↦ Finset.le_sup' w (Finset.mem_univ i)) hε

/-- Strict lower stochastic sandwich when $w$ is not constant: for $m > 0$, $w_i > 0$,
$\exists i, j,\, w_i < w_j$, and $\varepsilon \in (0, 1)$,
$(\min_i w_i)\,\mathsf{Q}^{-1}_{\chi^2_m}(\varepsilon) <
\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}(\varepsilon)$. -/
theorem mul_chiSqInvTail_lt_genChiSqInvTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) (hnc : ∃ i j : Fin m, w i < w j)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w) * chiSqInvTail m ε <
      genChiSqInvTail w ε := by
  set hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩
  have hw_min : 0 < Finset.univ.inf' hne w := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hw i
  obtain ⟨i, j, hij⟩ := hnc
  rw [← genChiSqInvTail_const hw_min.le hε]
  exact genChiSqInvTail_lt_of_le_of_exists_lt (fun _ ↦ hw_min)
    (fun l ↦ Finset.inf'_le w (Finset.mem_univ l))
    ⟨j, (Finset.inf'_le w (Finset.mem_univ i)).trans_lt hij⟩ hε

/-- Strict upper stochastic sandwich when $w$ is not constant: for $m > 0$, $w_i > 0$,
$\exists i, j,\, w_i < w_j$, and $\varepsilon \in (0, 1)$,
$\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}(\varepsilon) <
(\max_i w_i)\,\mathsf{Q}^{-1}_{\chi^2_m}(\varepsilon)$. -/
theorem genChiSqInvTail_lt_mul_chiSqInvTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) (hnc : ∃ i j : Fin m, w i < w j)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    genChiSqInvTail w ε <
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w) * chiSqInvTail m ε := by
  obtain ⟨i, j, hij⟩ := hnc
  have hw_max : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) w :=
    (hw j).trans_le (Finset.le_sup' w (Finset.mem_univ j))
  rw [← genChiSqInvTail_const hw_max.le hε]
  exact genChiSqInvTail_lt_of_le_of_exists_lt hw (fun l ↦ Finset.le_sup' w (Finset.mem_univ l))
    ⟨i, hij.trans_le (Finset.le_sup' w (Finset.mem_univ j))⟩ hε

/-- Standard normal versus $\chi^2_d$ quantile comparison on $(0, 1)$ for $d > 0$. -/
theorem stdNormalInvTail_lt_sqrt_chiSqInvTail_of_pos {d : ℕ} (hd : 0 < d)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) : stdNormalInvTail ε < √(chiSqInvTail d ε) := by
  simpa [genChiSqInvTail_const zero_le_one hε] using
    stdNormalInvTail_lt_sqrt_genChiSqInvTail_div_sqrt
      (w := fun _ : Fin d ↦ (1 : ℝ)) (fun _ ↦ one_pos) ⟨0, hd⟩ hε

/-- Standard normal versus $\chi^2_{k-1}$ quantile comparison: for $k \ge 2$ and
$\varepsilon \in (0, 1)$,
$\mathsf{Q}^{-1}_{\mathcal{N}}(\varepsilon) <
\sqrt{\mathsf{Q}^{-1}_{\chi^2_{k-1}}(\varepsilon)}$. -/
theorem stdNormalInvTail_lt_sqrt_chiSqInvTail {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    stdNormalInvTail ε < √(chiSqInvTail (k - 1) ε) :=
  stdNormalInvTail_lt_sqrt_chiSqInvTail_of_pos (by omega) hε

/-- Strict degree monotonicity of `chiSqTail`: for $d \in \mathbb{N}$ and $y > 0$,
$\mathsf{Q}_{\chi^2_d}(y) < \mathsf{Q}_{\chi^2_{d+1}}(y)$. -/
theorem chiSqTail_lt_succ {d : ℕ} {y : ℝ} (hy : 0 < y) :
    chiSqTail d y < chiSqTail (d + 1) y := by
  let μB := TauCeti.Probability.chiSquaredMeasure (d : ℝ)
  let μC := TauCeti.Probability.chiSquaredMeasure 1
  let Q := μB.prod μC
  have hconv : TauCeti.Probability.chiSquaredMeasure ((d + 1 : ℕ) : ℝ) =
      Q.map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    rw [Nat.cast_add, Nat.cast_one, ← TauCeti.Probability.chiSquaredMeasure_conv_chiSquaredMeasure
      (Nat.cast_nonneg d) zero_le_one]; rfl
  rw [chiSqTail_def, chiSqTail_def, tailProb_def, tailProb_def, hconv,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  let B' : Set (ℝ × ℝ) := Ici y ×ˢ Ici 0
  let C' : Set (ℝ × ℝ) := Ico 0 y ×ˢ Ici y
  have hdisj : Disjoint B' C' := Set.disjoint_left.mpr fun _ hpB hpC ↦ (not_lt_of_ge hpB.1) hpC.1.2
  have hsub : B' ∪ C' ⊆ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ici y := by
    rintro ⟨u, v⟩ (hp | hp)
    · simp only [B', mem_prod, mem_Ici] at hp; simp only [mem_preimage, mem_Ici]; linarith
    · simp only [C', mem_prod, mem_Ico, mem_Ici] at hp; simp only [mem_preimage, mem_Ici]; linarith
  have hQB' : Q.real B' = μB.real (Ici y) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
    have h1 := chiSqTail_of_nonpos 1 (c := 0) le_rfl
    rw [chiSqTail_def, tailProb_def, Nat.cast_one] at h1; rw [h1, mul_one]
  have hQC'_pos : 0 < Q.real C' := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
    have hCy := chiSqTail_pos one_pos y
    rw [chiSqTail_def, tailProb_def, Nat.cast_one] at hCy
    have hBy : 0 < μB.real (Ico 0 y) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [μB, Measure.real, Measure.dirac_apply' _ measurableSet_Ico, hy]
      · exact ENNReal.toReal_pos
          ((chiSquaredMeasure_Ioo_pos (Nat.cast_pos.mpr hd) le_rfl hy).trans_le
            (measure_mono Ioo_subset_Ico_self)).ne' (measure_ne_top _ _)
    exact mul_pos hBy hCy
  calc μB.real (Ici y) < μB.real (Ici y) + Q.real C' := lt_add_of_pos_right _ hQC'_pos
    _ = Q.real B' + Q.real C' := by rw [hQB']
    _ = Q.real (B' ∪ C') :=
        (measureReal_union hdisj (measurableSet_Ico.prod measurableSet_Ici)).symm
    _ ≤ Q.real ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ici y) := measureReal_mono hsub

/-- Strict degree monotonicity of the chi-square survival function for $k \ge 2$ and $y > 0$:
$\mathsf{Q}_{\chi^2_{k-1}}(y) < \mathsf{Q}_{\chi^2_k}(y)$. -/
theorem chiSqTail_pred_lt {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    chiSqTail (k - 1) y < chiSqTail k y := by
  have hk_eq : k - 1 + 1 = k := by omega
  simpa only [hk_eq] using chiSqTail_lt_succ (d := k - 1) hy

/-- Strict degree monotonicity of `chiSqInvTail` for $d > 0$ on $(0, 1)$. -/
theorem chiSqInvTail_lt_add_one {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    chiSqInvTail d ε < chiSqInvTail (d + 1) ε := by
  let _ := nullSingletonClass_chiSqNat hd
  let _ := nullSingletonClass_chiSqNat (Nat.succ_pos d)
  rw [chiSqInvTail_def, chiSqInvTail_def]
  refine invTailProb_lt_invTailProb_of_tailProb_lt hε ?_
  rw [← chiSqTail_def, ← chiSqTail_def, ← chiSqInvTail_def]
  exact chiSqTail_lt_succ (chiSqInvTail_pos hd hε)

/-- Strict degree monotonicity of the inverse chi-square survival function: for every $k \ge 2$ and
$\varepsilon \in (0, 1)$,
$\mathsf{Q}^{-1}_{\chi^2_{k-1}}(\varepsilon) < \mathsf{Q}^{-1}_{\chi^2_k}(\varepsilon)$. -/
theorem chiSqInvTail_lt_succ {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    chiSqInvTail (k - 1) ε < chiSqInvTail k ε := by
  have hk_eq : k - 1 + 1 = k := by omega
  simpa only [hk_eq] using chiSqInvTail_lt_add_one (d := k - 1) (by omega) hε

end Papers.arxiv_2403_03537
