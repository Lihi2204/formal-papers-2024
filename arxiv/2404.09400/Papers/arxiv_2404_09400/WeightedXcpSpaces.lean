module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.Katugampola.Basic
public import PaperLib.Analysis.FractionalCalculus.Katugampola.Limits

import Papers.arxiv_2404_09400.FractionalOperators
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Weighted $X_c^p(a, b)$ Spaces, Operator Boundedness, and Limiting Recovery

Formalization of Section 3 (lines 354–363 and 373–375) of Peter Olamide Olanipekun, *"Fractional
Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces"*
(`arXiv:2404.09400v1`, `main.tex`), built on
`PaperLib.Analysis.FractionalCalculus.Katugampola.Basic` and
`PaperLib.Analysis.FractionalCalculus.Katugampola.Limits`:

1. **Weighted spaces $X_c^p(a, b)$ on `ℂ` and `ℝ` (lines 354–363)**:
   `MeasureTheory.Katugampola.MemXcp`, `MeasureTheory.Katugampola.xcpENorm`,
   `MeasureTheory.Katugampola.xcpNorm`, complex/real integral & `essSup` formulas,
   $X_{1/p}^p(a, b) = L^p(a, b)$ isometries, and `ℂ`/`ℝ` membership/norm witnesses.
2. **Well-definedness & limiting recovery (lines 373–375)**: $X_c^p(a, b)$ boundedness on `ℂ` and
   `ℝ` ($0 < a \le b$, $c \le \rho$, $1 \le p$; $0 \le a \le b$ when $c < \rho$), $L^p$ invariance
   for $\rho \ge 1$, $a = 0$, $c = \rho = 1$ sharpness, and $\rho \to 1$, $\rho \to 0^+$ limits
   under bare Riemann–Liouville / Hadamard integrability (without continuity assumptions) as well as
   almost everywhere on $X_c^p(a, b)$.

## Main declarations (all in `Papers.arxiv_2404_09400`)

- **Weighted $X_c^p$**: `memXcp_complex_iff`, `memXcp_complex_top_iff`,
  `xcpNorm_complex_eq_intervalIntegral`, `xcpNorm_real_eq_intervalIntegral`,
  `xcpNorm_complex_eq_essSup_Icc`, `xcpNorm_real_eq_essSup_Icc`,
  `memXcp_one_div_ofReal_iff_memLp_complex`, `xcpNorm_one_div_ofReal_eq_eLpNorm_complex`,
  `memXcp_zero_top_iff_memLp_Icc_complex`, `xcpNorm_zero_top_eq_eLpNorm_Icc_complex`,
  `memXcp_one_div_ofReal_iff_memLp_real`, `xcpNorm_one_div_ofReal_eq_eLpNorm_real`,
  `xcp_complex_witness`, `xcp_real_witness`.
- **Well-definedness & limits**: `katugampolaIntegral_wellDefined_xcp_complex`,
  `katugampolaIntegralRight_wellDefined_xcp_complex`,
  `katugampolaIntegral_wellDefined_xcp_real`, `katugampolaIntegralRight_wellDefined_xcp_real`,
  `katugampolaIntegral_wellDefined_xcp_of_lt_complex`,
  `katugampolaIntegral_wellDefined_xcp_of_lt_real`, `katugampolaIntegral_memLp_of_one_le_complex`,
  `katugampolaIntegralRight_memLp_of_one_le_complex`,
  `exists_memXcp_not_katugampolaIntegrable_at_zero_complex`, `katugampolaIntegral_limits_complex`,
  `katugampolaIntegralRight_limits_complex`, `katugampolaIntegral_limits_real`,
  `katugampolaIntegralRight_limits_real`, `katugampolaIntegral_ae_limits_xcp_complex`,
  `katugampolaIntegralRight_ae_limits_xcp_complex`, `katugampola_limits_complex_witness`.

## Source correspondence

Corresponds to Section 3 (lines 354–363 and 373–375) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory MeasureTheory.Katugampola Set
open scoped ENNReal Topology

private lemma gamma_three_halves_eq : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

private lemma complex_rpow_smul_eq_mul (r : ℝ) (z : ℂ) : r • z = ((r : ℂ) * z) :=
  Complex.real_smul

private lemma norm_complex_rpow_mul {t c : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖((t ^ c : ℝ) : ℂ) * z‖ = t ^ c * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht c).le]

/-! ### 1. Weighted Space $X_c^p(a, b)$ on `ℂ` and `ℝ` -/

section XcpSpace

/-- Complex-valued characterization of $f \in X_c^p(a, b)$ for $0 \le a$ and $1 \le p < \infty$:
$f : \mathbb{R} \to \mathbb{C}$ is Lebesgue measurable on $(a, b)$ and
$t \mapsto |t^c f(t)|^p / t$ is integrable on $(a, b)$. -/
theorem memXcp_complex_iff {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 ≤ a) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    MemXcp c p a b f ↔
      AEMeasurable f (volume.restrict (Ioo a b)) ∧
        IntegrableOn (fun t ↦ ‖((t ^ c : ℝ) : ℂ) * f t‖ ^ p.toReal / t) (Ioo a b) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top
  rw [memXcp_iff_integrableOn_rpow ha hp_pos, aestronglyMeasurable_iff_aemeasurable]
  refine and_congr_right fun _ ↦ ?_
  have hcongr : EqOn (fun t ↦ (t ^ c * ‖f t‖) ^ p.toReal / t)
      (fun t ↦ ‖((t ^ c : ℝ) : ℂ) * f t‖ ^ p.toReal / t) (Ioo a b) := fun t ht ↦ by
    dsimp only; rw [norm_complex_rpow_mul (ha.trans_lt ht.1)]
  exact ⟨fun h ↦ h.congr_fun hcongr measurableSet_Ioo,
    fun h ↦ h.congr_fun hcongr.symm measurableSet_Ioo⟩

/-- Complex-valued characterization of $f \in X_c^\infty(a, b)$ for $0 < a$:
$f : \mathbb{R} \to \mathbb{C}$ is Lebesgue measurable on $(a, b)$ and $t \mapsto |t^c f(t)|$ is
a.e. bounded on $(a, b)$. -/
theorem memXcp_complex_top_iff {c a b : ℝ} {f : ℝ → ℂ} (ha : 0 < a) :
    MemXcp c ⊤ a b f ↔
      AEMeasurable f (volume.restrict (Ioo a b)) ∧
        ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖((t ^ c : ℝ) : ℂ) * f t‖ ≤ M := by
  rw [memXcp_iff, aestronglyMeasurable_iff_aemeasurable]
  refine and_congr_right fun hm ↦ ?_
  have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := c) ha.le).mpr hm.aestronglyMeasurable
  rw [xcpENorm_def, eLpNorm_exponent_top hgm, eLpNormEssSup_eq_essSup_eNorm]
  have h_ae_eq : ae (xcpMeasure a b) = ae (volume.restrict (Ioo a b)) :=
    le_antisymm (Measure.ae_le_iff_absolutelyContinuous.mpr (xcpMeasure_absolutelyContinuous a b))
      (Measure.ae_le_iff_absolutelyContinuous.mpr
        (volume_restrict_absolutelyContinuous_xcpMeasure ha.le))
  constructor
  · intro hlt
    refine ⟨(essSup (fun s ↦ ‖(s ^ c) • f s‖ₑ) (xcpMeasure a b)).toReal, ?_⟩
    have hle := ENNReal.ae_le_essSup (fun s ↦ ‖(s ^ c) • f s‖ₑ) (μ := xcpMeasure a b)
    rw [h_ae_eq] at hle
    filter_upwards [hle] with t ht_le; rw [← complex_rpow_smul_eq_mul]
    exact (ENNReal.toReal_mono hlt.ne ht_le).trans_eq' (by simp [eNorm_eq_nnNorm])
  · rintro ⟨M, hM⟩
    refine (essSup_le_of_ae_le (ENNReal.ofReal M) ?_).trans_lt ENNReal.ofReal_lt_top
    rw [h_ae_eq]
    filter_upwards [hM] with t ht_le
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, complex_rpow_smul_eq_mul]
    exact ENNReal.ofReal_le_ofReal ht_le

/-- Exact interval-integral norm formula on `ℂ` for $0 \le a \le b$ and $1 \le p < \infty$:
$\|f\|_{X_c^p(a, b)} = \left(\int_a^b \frac{|t^c f(t)|^p}{t}\,\mathrm{d}t\right)^{1/p}$. -/
theorem xcpNorm_complex_eq_intervalIntegral {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (hf : MemXcp c p a b f) :
    xcpNorm c p a b f =
      (∫ t in a..b, ‖((t ^ c : ℝ) : ℂ) * f t‖ ^ p.toReal / t) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top
  rw [xcpNorm_eq_integral_rpow ha hab hp_pos hf, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo
      (g := fun t ↦ ‖((t ^ c : ℝ) : ℂ) * f t‖ ^ p.toReal / t) fun t ht ↦ by
      dsimp only; rw [norm_complex_rpow_mul (ha.trans_lt ht.1)]]

/-- Exact interval-integral norm formula on `ℝ` for $0 \le a \le b$ and $1 \le p < \infty$:
$\|f\|_{X_c^p(a, b)} = \left(\int_a^b \frac{|t^c f(t)|^p}{t}\,\mathrm{d}t\right)^{1/p}$. -/
theorem xcpNorm_real_eq_intervalIntegral {c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) (hf : MemXcp c p a b f) :
    xcpNorm c p a b f = (∫ t in a..b, |t ^ c * f t| ^ p.toReal / t) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top
  rw [xcpNorm_eq_integral_rpow ha hab hp_pos hf, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo
      (g := fun t ↦ |t ^ c * f t| ^ p.toReal / t) fun t ht ↦ by
      dsimp only; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ha.trans_lt ht.1) c),
        Real.norm_eq_abs]]

/-- Essential-supremum norm formula on $[a, b]$ for complex-valued functions in $X_c^\infty(a, b)$
($0 < a \le b$). -/
theorem xcpNorm_complex_eq_essSup_Icc {c a b : ℝ} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hf : MemXcp c ⊤ a b f) :
    xcpNorm c ⊤ a b f = essSup (fun t ↦ ‖((t ^ c : ℝ) : ℂ) * f t‖) (volume.restrict (Icc a b)) := by
  rw [xcpNorm_eq_essSup ha hab hf, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]
  refine essSup_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_complex_rpow_mul (ha.trans ht.1)]

/-- Essential-supremum norm formula on $[a, b]$ for real-valued functions in $X_c^\infty(a, b)$
($0 < a \le b$). -/
theorem xcpNorm_real_eq_essSup_Icc {c a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : MemXcp c ⊤ a b f) :
    xcpNorm c ⊤ a b f = essSup (fun t ↦ |t ^ c * f t|) (volume.restrict (Icc a b)) := by
  rw [xcpNorm_eq_essSup ha hab hf, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]
  refine essSup_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ha.trans ht.1) c), Real.norm_eq_abs]

/-- Identification $X_{1/p}^p(a, b) = L^p(a, b)$ on `ℂ` ($a \ge 0$, $1 \le p < \infty$). -/
theorem memXcp_one_div_ofReal_iff_memLp_complex {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (f : ℝ → ℂ) :
    MemXcp (1 / p) (ENNReal.ofReal p) a b f ↔
      MemLp f (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b)),
    ← memXcp_inv_iff_memLp ha f, one_div, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

/-- Norm equality $\|f\|_{X_{1/p}^p(a, b)} = \|f\|_{L^p(a, b)}$ on `ℂ`
($a \ge 0$, $1 \le p < \infty$). -/
theorem xcpNorm_one_div_ofReal_eq_eLpNorm_complex {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (f : ℝ → ℂ) :
    xcpNorm (1 / p) (ENNReal.ofReal p) a b f =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b))).toReal := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b)),
    ← xcpNorm_inv_eq_eLpNorm_toReal ha f, one_div, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

/-- Isometric identification $X_0^\infty(a, b) = L^\infty(a, b)$ on `ℂ` ($a \ge 0$). -/
theorem memXcp_zero_top_iff_memLp_Icc_complex {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → ℂ) :
    MemXcp 0 ⊤ a b f ↔ MemLp f ⊤ (volume.restrict (Icc a b)) := by
  rw [memXcp_zero_top_iff_memLp ha f, Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]

/-- Norm equality $\|f\|_{X_0^\infty(a, b)} = \|f\|_{L^\infty(a, b)}$ on `ℂ` ($a \ge 0$). -/
theorem xcpNorm_zero_top_eq_eLpNorm_Icc_complex {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → ℂ) :
    xcpNorm 0 ⊤ a b f = (eLpNorm f ⊤ (volume.restrict (Icc a b))).toReal := by
  rw [xcpNorm_zero_top_eq_eLpNorm_toReal ha f,
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]

/-- Identification $X_{1/p}^p(a, b) = L^p(a, b)$ on `ℝ` ($a \ge 0$, $1 \le p < \infty$). -/
theorem memXcp_one_div_ofReal_iff_memLp_real {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (f : ℝ → ℝ) :
    MemXcp (1 / p) (ENNReal.ofReal p) a b f ↔
      MemLp f (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b)),
    ← memXcp_inv_iff_memLp ha f, one_div, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

/-- Norm equality $\|f\|_{X_{1/p}^p(a, b)} = \|f\|_{L^p(a, b)}$ on `ℝ`
($a \ge 0$, $1 \le p < \infty$). -/
theorem xcpNorm_one_div_ofReal_eq_eLpNorm_real {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (f : ℝ → ℝ) :
    xcpNorm (1 / p) (ENNReal.ofReal p) a b f =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b))).toReal := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b)),
    ← xcpNorm_inv_eq_eLpNorm_toReal ha f, one_div, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

private lemma integral_inv_one_exp_one : ∫ t in (1 : ℝ)..Real.exp 1, t⁻¹ = 1 := by
  rw [integral_inv_of_pos zero_lt_one (Real.exp_pos 1), div_one, Real.log_exp]

private lemma norm_one_add_I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, show (1 + Complex.I : ℂ) = (1 : ℝ) + (1 : ℝ) * Complex.I by norm_num,
    Complex.normSq_add_mul_I]; norm_num

private lemma not_memXcp_sub_inv_smul_one_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {v : E} (hv : ‖v‖ = 1) :
    ¬ MemXcp c p 1 2 (fun t : ℝ ↦ (t ^ (-c : ℝ) * (t - 1)⁻¹ : ℝ) • v) := by
  intro h
  have heq : (fun t : ℝ ↦ (t ^ (-c : ℝ) * (t - 1)⁻¹ : ℝ) • v) =
      fun t : ℝ ↦ (t ^ (-c : ℝ) * (t - 1) ^ (-1 : ℝ)) • v := by ext t; rw [Real.rpow_neg_one]
  rw [heq] at h
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [memXcp_iff, xcpENorm_def, eLpNorm_exponent_top
      ((aestronglyMeasurable_xcpMeasure_iff zero_le_one).mpr h.1),
      eLpNormEssSup_eq_essSup_eNorm] at h
    set φ : ℝ → ℝ≥0∞ := fun t ↦ ‖(t ^ c) • ((t ^ (-c : ℝ) * (t - 1) ^ (-1 : ℝ)) • v)‖ₑ
    set M := essSup φ (xcpMeasure 1 2)
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) 2), (t - 1)⁻¹ ≤ M.toReal := by
      filter_upwards [(volume_restrict_absolutelyContinuous_xcpMeasure zero_le_one).ae_le
        (ENNReal.ae_le_essSup φ), ae_restrict_mem measurableSet_Ioo] with t ht_le ht
      have h1t : 0 < t - 1 := sub_pos.mpr ht.1; dsimp only [φ] at ht_le
      rw [smul_smul, ← mul_assoc, ← Real.rpow_add (zero_lt_one.trans ht.1), add_neg_cancel,
        Real.rpow_zero, one_mul, Real.rpow_neg_one, eNorm_smul,
        Real.eNorm_of_nonneg (inv_nonneg.mpr h1t.le), eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, hv, ENNReal.ofReal_one, mul_one] at ht_le
      simpa [ENNReal.toReal_ofReal (inv_nonneg.mpr h1t.le)] using ENNReal.toReal_mono h.2.ne ht_le
    have hsub : Ioo (1 : ℝ) (min 2 (1 + (M.toReal + 1)⁻¹)) ⊆
        {t | ¬ (t ∈ Ioo 1 2 → (t - 1)⁻¹ ≤ M.toReal)} := fun t ht ↦ by
      simp only [Set.mem_ofPred_eq, not_imp, not_le]
      refine ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ?_⟩
      have hMnn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      calc M.toReal < M.toReal + 1 := lt_add_one _
        _ = (M.toReal + 1)⁻¹⁻¹ := (inv_inv _).symm
        _ < (t - 1)⁻¹ := (inv_lt_inv₀ (by positivity) (sub_pos.mpr ht.1)).mpr
            (by linarith [ht.2.trans_le (min_le_right _ _)])
    have hnull := measure_mono_null hsub
      (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hbound))
    have hpos : 0 < min 2 (1 + (M.toReal + 1)⁻¹) - 1 := sub_pos.mpr (lt_min one_lt_two
      (by linarith [inv_pos.mpr (by linarith [ENNReal.toReal_nonneg (a := M)] : 0 < M.toReal + 1)]))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp_top
    have hp_ge : 1 ≤ p.toReal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    have hcongr : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ (-p.toReal)) (Ioo 1 2) := by
      refine ((memXcp_iff_integrableOn_rpow zero_le_one hp_pos).mp h).2.mono'
        (ContinuousOn.aestronglyMeasurable (continuousOn_const.mul (ContinuousOn.rpow_const
          (continuousOn_id.sub continuousOn_const) fun _ ht ↦ Or.inl (sub_pos.mpr ht.1).ne'))
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht.1; have h1t : 0 < t - 1 := sub_pos.mpr ht.1
      have h_eq : t ^ c * ‖(t ^ (-c : ℝ) * (t - 1) ^ (-1 : ℝ)) • v‖ = (t - 1) ^ (-1 : ℝ) := by
        rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity), ← mul_assoc,
          ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [Real.norm_of_nonneg (by positivity), h_eq, ← Real.rpow_mul h1t.le, neg_one_mul]
      calc (1 / 2 : ℝ) * (t - 1) ^ (-p.toReal) ≤ (1 / t) * (t - 1) ^ (-p.toReal) := by
            gcongr; exact ht.2.le
        _ = (t - 1) ^ (-p.toReal) / t := by ring
    have hpow_int : IntegrableOn (fun t : ℝ ↦ (t - 1) ^ (-p.toReal)) (Ioo 1 2) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num)) _).mp hcongr
    have hIoo : IntegrableOn (fun u : ℝ ↦ u ^ (-p.toReal)) (Ioo 0 1) := by
      have him : (fun u : ℝ ↦ u + 1) '' Ioo 0 1 = Ioo 1 2 := by
        ext t; exact ⟨fun ⟨u, hu, _⟩ ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
          fun ht ↦ ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩
      rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
        (fun u _ ↦ ((hasDerivAt_id' u).add_const 1).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ by gcongr)] at hpow_int
      simpa [add_sub_cancel_right] using hpow_int
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hIoo; linarith

/-- Concrete `ℂ`-valued $X_c^p$ membership, exact norm computation ($p = 2$ and $p = \infty$), and
non-membership witnesses. -/
theorem xcp_complex_witness (c : ℝ) :
    MemXcp c 2 1 (Real.exp 1) (fun t : ℝ ↦ (t ^ (-c : ℝ) : ℝ) • (1 + Complex.I : ℂ)) ∧
      xcpNorm c 2 1 (Real.exp 1) (fun t : ℝ ↦ (t ^ (-c : ℝ) : ℝ) • (1 + Complex.I : ℂ)) =
        Real.sqrt 2 ∧
      MemXcp c ⊤ 1 (Real.exp 1) (fun t : ℝ ↦ (t ^ (-c : ℝ) : ℝ) • (1 + Complex.I : ℂ)) ∧
      xcpNorm c ⊤ 1 (Real.exp 1) (fun t : ℝ ↦ (t ^ (-c : ℝ) : ℝ) • (1 + Complex.I : ℂ)) =
        Real.sqrt 2 ∧
      ¬ MemXcp c 2 1 2 (fun t : ℝ ↦ (t ^ (-c : ℝ) * (t - 1)⁻¹ : ℝ) • Complex.I) ∧
      ¬ MemXcp c ⊤ 1 2 (fun t : ℝ ↦ (t ^ (-c : ℝ) * (t - 1)⁻¹ : ℝ) • Complex.I) := by
  let f : ℝ → ℂ := fun t ↦ (t ^ (-c : ℝ) : ℝ) • (1 + Complex.I : ℂ)
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hf_cont : ContinuousOn f (Icc 1 (Real.exp 1)) :=
    ((continuousOn_id : ContinuousOn id (Icc 1 (Real.exp 1))).rpow_const fun t ht ↦
      Or.inl (zero_lt_one.trans_le ht.1).ne').smul continuousOn_const
  have hf2 : MemXcp c 2 1 (Real.exp 1) f := ContinuousOn.memXcp zero_lt_one hf_cont
  have hf_top : MemXcp c ⊤ 1 (Real.exp 1) f := ContinuousOn.memXcp zero_lt_one hf_cont
  have hnorm_pt : ∀ t ∈ Ioo (1 : ℝ) (Real.exp 1), ‖((t ^ c : ℝ) : ℂ) * f t‖ = Real.sqrt 2 := by
    intro t ht; dsimp only [f]
    rw [← complex_rpow_smul_eq_mul, smul_smul, ← Real.rpow_add (zero_lt_one.trans ht.1),
      add_neg_cancel, Real.rpow_zero, one_smul, norm_one_add_I]
  refine ⟨hf2, ?_, hf_top, ?_, not_memXcp_sub_inv_smul_one_two c (by norm_num) Complex.norm_I,
    not_memXcp_sub_inv_smul_one_two c le_top Complex.norm_I⟩
  · rw [xcpNorm_complex_eq_intervalIntegral zero_le_one h1e.le (by norm_num) (by simp) hf2,
      show ((2 : ℝ≥0∞).toReal) = 2 by simp, intervalIntegral.integral_of_le h1e.le,
      integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ (2 : ℝ) * t⁻¹) fun t ht ↦ by
        rw [hnorm_pt t ht, Real.rpow_two, Real.sq_sqrt zero_le_two, div_eq_mul_inv],
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1e.le,
      integral_inv_one_exp_one, mul_one, ← Real.sqrt_eq_rpow]
  · rw [xcpNorm_eq_essSup zero_lt_one h1e.le hf_top]
    have h_ae : (fun t ↦ t ^ c * ‖f t‖) =ᵐ[volume.restrict (Ioo 1 (Real.exp 1))]
        fun _ ↦ Real.sqrt 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [← norm_complex_rpow_mul (zero_lt_one.trans ht.1), hnorm_pt t ht]
    have hne : volume.restrict (Ioo (1 : ℝ) (Real.exp 1)) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun m : Measure ℝ ↦ m univ) h0
      simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, FunLike.coe_zero,
        Pi.zero_apply, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1; linarith
    rw [essSup_congr_ae h_ae, essSup_const _ hne]

/-- Concrete `ℝ`-valued $X_c^p$ membership, exact norm computation, and non-membership witnesses. -/
theorem xcp_real_witness (c : ℝ) :
    MemXcp c 2 1 (Real.exp 1) (fun t : ℝ ↦ 3 * t ^ (-c)) ∧
      xcpNorm c 2 1 (Real.exp 1) (fun t : ℝ ↦ 3 * t ^ (-c)) = 3 ∧
      ¬ MemXcp c 2 1 2 (fun t : ℝ ↦ t ^ (-c) * (t - 1)⁻¹) := by
  let f : ℝ → ℝ := fun t ↦ 3 * t ^ (-c)
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hf2 : MemXcp c 2 1 (Real.exp 1) f := ContinuousOn.memXcp zero_lt_one (continuousOn_const.mul
    ((continuousOn_id : ContinuousOn id (Icc 1 (Real.exp 1))).rpow_const fun t ht ↦
      Or.inl (zero_lt_one.trans_le ht.1).ne'))
  refine ⟨hf2, ?_, ?_⟩
  · rw [xcpNorm_real_eq_intervalIntegral zero_le_one h1e.le (by norm_num) (by simp) hf2,
      show ((2 : ℝ≥0∞).toReal) = 2 by simp, intervalIntegral.integral_of_le h1e.le,
      integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ (9 : ℝ) * t⁻¹) fun t ht ↦ by
        dsimp only [f]; rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans ht.1),
          add_neg_cancel, Real.rpow_zero, mul_one, abs_of_pos (by norm_num), Real.rpow_two,
          div_eq_mul_inv]; norm_num,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1e.le,
      integral_inv_one_exp_one, mul_one, ← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · simpa [smul_eq_mul] using
      not_memXcp_sub_inv_smul_one_two (E := ℝ) c (by norm_num) (by norm_num : ‖(1 : ℝ)‖ = 1)

end XcpSpace

/-! ### 2. Well-Definedness on $X_c^p(a, b)$ and Limiting Recovery -/

section WellDefinedAndLimits

/-- Well-definedness of `katugampolaIntegral` on complex $X_c^p(a, b)$
($0 < a \le b$, $c \le \rho$, $1 \le p$). -/
theorem katugampolaIntegral_wellDefined_xcp_complex {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrable ρ α a f x) ∧
      MemXcp c p a b (katugampolaIntegral ρ α a f) ∧
      xcpNorm c p a b (katugampolaIntegral ρ α a f) ≤ (b / a) ^ (max c 0 * (1 - 1 / p.toReal)) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) * xcpNorm c p a b f :=
  ⟨ae_katugampolaIntegrable_of_memXcp ha hab hα hρ hc hp hf,
    memXcp_katugampolaIntegral ha hab hα hρ hc hp hf,
    xcpNorm_katugampolaIntegral_le ha hab hα hρ hc hp hf⟩

/-- Well-definedness of `katugampolaIntegralRight` on complex $X_c^p(a, b)$
($0 < a \le b$, $c \le \rho$, $1 \le p$). -/
theorem katugampolaIntegralRight_wellDefined_xcp_complex {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrableRight ρ α b f x) ∧
      MemXcp c p a b (katugampolaIntegralRight ρ α b f) ∧
      xcpNorm c p a b (katugampolaIntegralRight ρ α b f) ≤
        (b / a) ^ (max (-c) 0 * (1 - 1 / p.toReal) + (ρ - c) * (1 / p.toReal)) *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) * xcpNorm c p a b f :=
  ⟨ae_katugampolaIntegrableRight_of_memXcp ha hab hα hρ hc hp hf,
    memXcp_katugampolaIntegralRight ha hab hα hρ hc hp hf,
    xcpNorm_katugampolaIntegralRight_le ha hab hα hρ hc hp hf⟩

/-- Well-definedness of `katugampolaIntegral` on real $X_c^p(a, b)$
($0 < a \le b$, $c \le \rho$, $1 \le p$). -/
theorem katugampolaIntegral_wellDefined_xcp_real {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrable ρ α a f x) ∧
      MemXcp c p a b (katugampolaIntegral ρ α a f) ∧
      xcpNorm c p a b (katugampolaIntegral ρ α a f) ≤ (b / a) ^ (max c 0 * (1 - 1 / p.toReal)) *
        ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) * xcpNorm c p a b f :=
  ⟨ae_katugampolaIntegrable_of_memXcp ha hab hα hρ hc hp hf,
    memXcp_katugampolaIntegral ha hab hα hρ hc hp hf,
    xcpNorm_katugampolaIntegral_le ha hab hα hρ hc hp hf⟩

/-- Well-definedness of `katugampolaIntegralRight` on real $X_c^p(a, b)$
($0 < a \le b$, $c \le \rho$, $1 \le p$). -/
theorem katugampolaIntegralRight_wellDefined_xcp_real {ρ α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c ≤ ρ) (hp : 1 ≤ p)
    (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrableRight ρ α b f x) ∧
      MemXcp c p a b (katugampolaIntegralRight ρ α b f) ∧
      xcpNorm c p a b (katugampolaIntegralRight ρ α b f) ≤
        (b / a) ^ (max (-c) 0 * (1 - 1 / p.toReal) + (ρ - c) * (1 / p.toReal)) *
          ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) * xcpNorm c p a b f :=
  ⟨ae_katugampolaIntegrableRight_of_memXcp ha hab hα hρ hc hp hf,
    memXcp_katugampolaIntegralRight ha hab hα hρ hc hp hf,
    xcpNorm_katugampolaIntegralRight_le ha hab hα hρ hc hp hf⟩

/-- Well-definedness of `katugampolaIntegral` on complex $X_c^p(a, b)$
($0 \le a \le b$, $c < \rho$, $1 \le p$). -/
theorem katugampolaIntegral_wellDefined_xcp_of_lt_complex {ρ α c a b : ℝ} {p : ℝ≥0∞}
    {f : ℝ → ℂ} (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ)
    (hp : 1 ≤ p) (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrable ρ α a f x) ∧
      MemXcp c p a b (katugampolaIntegral ρ α a f) ∧
      xcpNorm c p a b (katugampolaIntegral ρ α a f) ≤
        (b ^ (ρ * α) * Real.Gamma (1 - c / ρ) / (ρ ^ α * Real.Gamma (1 - c / ρ + α))) ^
          (1 - 1 / p.toReal) * ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ^
          (1 / p.toReal) * xcpNorm c p a b f :=
  ⟨ae_katugampolaIntegrable_of_memXcp_of_lt ha hab hα hρ hc hp hf,
    memXcp_katugampolaIntegral_of_lt ha hab hα hρ hc hp hf,
    xcpNorm_katugampolaIntegral_le_of_lt ha hab hα hρ hc hp hf⟩

/-- Well-definedness of `katugampolaIntegral` on real $X_c^p(a, b)$
($0 \le a \le b$, $c < \rho$, $1 \le p$). -/
theorem katugampolaIntegral_wellDefined_xcp_of_lt_real {ρ α c a b : ℝ} {p : ℝ≥0∞}
    {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 < α) (hρ : 0 < ρ) (hc : c < ρ)
    (hp : 1 ≤ p) (hf : MemXcp c p a b f) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), KatugampolaIntegrable ρ α a f x) ∧
      MemXcp c p a b (katugampolaIntegral ρ α a f) ∧
      xcpNorm c p a b (katugampolaIntegral ρ α a f) ≤
        (b ^ (ρ * α) * Real.Gamma (1 - c / ρ) / (ρ ^ α * Real.Gamma (1 - c / ρ + α))) ^
          (1 - 1 / p.toReal) * ((b ^ ρ - a ^ ρ) ^ α / (ρ ^ α * Real.Gamma (α + 1))) ^
          (1 / p.toReal) * xcpNorm c p a b f :=
  ⟨ae_katugampolaIntegrable_of_memXcp_of_lt ha hab hα hρ hc hp hf,
    memXcp_katugampolaIntegral_of_lt ha hab hα hρ hc hp hf,
    xcpNorm_katugampolaIntegral_le_of_lt ha hab hα hρ hc hp hf⟩

private lemma inv_toReal_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : p.toReal⁻¹ ≤ 1 := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp
  · exact inv_le_one_of_one_le₀ ((ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp)

/-- For $0 < a \le b$, $\rho \ge 1$, and $1 \le p \le \infty$, `katugampolaIntegral` maps $L^p$
into $L^p$ on `ℂ`. -/
theorem katugampolaIntegral_memLp_of_one_le_complex {ρ α a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 1 ≤ ρ) (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict (Icc a b))) :
    MemLp (katugampolaIntegral ρ α a f) p (volume.restrict (Icc a b)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b)),
    ← memXcp_inv_iff_memLp ha.le] at hf ⊢
  exact memXcp_katugampolaIntegral ha hab hα (zero_lt_one.trans_le hρ)
    ((inv_toReal_le_one hp).trans hρ) hp hf

/-- For $0 < a \le b$, $\rho \ge 1$, and $1 \le p \le \infty$, `katugampolaIntegralRight` maps
$L^p$ into $L^p$ on `ℂ`. -/
theorem katugampolaIntegralRight_memLp_of_one_le_complex {ρ α a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hρ : 1 ≤ ρ) (hp : 1 ≤ p)
    (hf : MemLp f p (volume.restrict (Icc a b))) :
    MemLp (katugampolaIntegralRight ρ α b f) p (volume.restrict (Icc a b)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b)),
    ← memXcp_inv_iff_memLp ha.le] at hf ⊢
  exact memXcp_katugampolaIntegralRight ha hab hα (zero_lt_one.trans_le hρ)
    ((inv_toReal_le_one hp).trans hρ) hp hf

/-- Boundary sharpness at $a = 0$, $c = \rho = 1$, $p = \infty$: $f(t) = i t^{-1}$ lies in
$X_1^\infty(0, 1)$, yet fails `KatugampolaIntegrable 1 1 0 f x` at every $x \in (0, 1)$. -/
theorem exists_memXcp_not_katugampolaIntegrable_at_zero_complex :
    ∃ f : ℝ → ℂ, MemXcp 1 ⊤ 0 1 f ∧ ∀ x ∈ Ioo (0 : ℝ) 1, ¬ KatugampolaIntegrable 1 1 0 f x := by
  refine ⟨fun t : ℝ ↦ t⁻¹ • Complex.I, ?_, fun x hx h ↦ ?_⟩
  · rw [memXcp_iff]
    refine ⟨((measurable_inv).smul_const Complex.I).aestronglyMeasurable, ?_⟩
    have hgm := (aestronglyMeasurable_xcpMeasure_iff (c := 1) (b := 1) le_rfl).mpr
      ((measurable_inv).smul_const Complex.I).aestronglyMeasurable
    rw [xcpENorm_def, eLpNorm_exponent_top hgm, eLpNormEssSup_eq_essSup_eNorm]
    refine (essSup_le_of_ae_le 1 ?_).trans_lt ENNReal.one_lt_top
    filter_upwards [(xcpMeasure_absolutelyContinuous 0 1).ae_le
      (ae_restrict_mem measurableSet_Ioo)] with t ht
    rw [Real.rpow_one, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, eNorm_eq_nnNorm,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_I, ENNReal.ofReal_one]
  · rw [katugampolaIntegrable_one_iff, riemannLiouvilleIntegrable_iff] at h
    have hnorm : IntegrableOn
        (fun t : ℝ ↦ ‖((x - t) ^ (1 - 1 : ℝ) / Real.Gamma 1) • t⁻¹ • Complex.I‖) (Ioo 0 x) :=
      h.norm
    have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
        (hnorm.congr_fun (fun t ht ↦ by dsimp only; rw [Real.Gamma_one, div_one, sub_self,
          Real.rpow_zero, one_smul, norm_smul, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]) measurableSet_Ioo)
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h0 | h1
    · linarith [hx.1]
    · exact h1 (by rw [uIcc_of_le hx.1.le]; exact ⟨le_rfl, hx.1.le⟩)

/-- Pointwise limits $\rho \to 1$ and $\rho \to 0^+$ for left-sided Katugampola integrals on `ℂ`
under bare Riemann–Liouville integrability (equivalently Hadamard integrability on $(a, x)$). -/
theorem katugampolaIntegral_limits_complex {α a x : ℝ} {f : ℝ → ℂ} (ha : 0 < a) (hax : a < x)
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrable α a f x) :
    Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝 1) (𝓝 (riemannLiouvilleIntegral α a f x)) ∧
      Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝[>] 0) (𝓝 (hadamardIntegral α a f x)) :=
  ⟨tendsto_katugampolaIntegral_nhds_one ha hax hα hf,
    tendsto_katugampolaIntegral_nhdsGT_zero ha hax hα
      ((hadamardIntegrable_iff_riemannLiouvilleIntegrable_on_pos ha hax hα).mpr hf)⟩

/-- Pointwise limits $\rho \to 1$ and $\rho \to 0^+$ for right-sided Katugampola integrals on `ℂ`
under bare right Riemann–Liouville integrability (equivalently right Hadamard integrability on
$(x, b)$). -/
theorem katugampolaIntegralRight_limits_complex {α b x : ℝ} {f : ℝ → ℂ} (hx : 0 < x) (hxb : x < b)
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrableRight α b f x) :
    Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝 1)
        (𝓝 (riemannLiouvilleIntegralRight α b f x)) ∧
      Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝[>] 0)
        (𝓝 (hadamardIntegralRight α b f x)) :=
  ⟨tendsto_katugampolaIntegralRight_nhds_one hx hxb hα hf,
    tendsto_katugampolaIntegralRight_nhdsGT_zero hx hxb hα
      ((hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight_on_pos hx hxb hα).mpr hf)⟩

/-- Pointwise limits $\rho \to 1$ and $\rho \to 0^+$ for left-sided Katugampola integrals on `ℝ`
under bare Riemann–Liouville integrability (equivalently Hadamard integrability on $(a, x)$). -/
theorem katugampolaIntegral_limits_real {α a x : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hax : a < x)
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrable α a f x) :
    Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝 1) (𝓝 (riemannLiouvilleIntegral α a f x)) ∧
      Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝[>] 0) (𝓝 (hadamardIntegral α a f x)) :=
  ⟨tendsto_katugampolaIntegral_nhds_one ha hax hα hf,
    tendsto_katugampolaIntegral_nhdsGT_zero ha hax hα
      ((hadamardIntegrable_iff_riemannLiouvilleIntegrable_on_pos ha hax hα).mpr hf)⟩

/-- Pointwise limits $\rho \to 1$ and $\rho \to 0^+$ for right-sided Katugampola integrals on `ℝ`
under bare right Riemann–Liouville integrability (equivalently right Hadamard integrability on
$(x, b)$). -/
theorem katugampolaIntegralRight_limits_real {α b x : ℝ} {f : ℝ → ℝ} (hx : 0 < x) (hxb : x < b)
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrableRight α b f x) :
    Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝 1)
        (𝓝 (riemannLiouvilleIntegralRight α b f x)) ∧
      Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝[>] 0)
        (𝓝 (hadamardIntegralRight α b f x)) :=
  ⟨tendsto_katugampolaIntegralRight_nhds_one hx hxb hα hf,
    tendsto_katugampolaIntegralRight_nhdsGT_zero hx hxb hα
      ((hadamardIntegrableRight_iff_riemannLiouvilleIntegrableRight_on_pos hx hxb hα).mpr hf)⟩

/-- Almost-everywhere $\rho \to 1$ and $\rho \to 0^+$ limiting recovery on `ℂ` for any
$f \in X_c^p(a, b)$ ($0 < a \le b$, $c \le 1$, $1 \le p$, $\alpha > 0$). -/
theorem katugampolaIntegral_ae_limits_xcp_complex {α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hc : c ≤ 1) (hp : 1 ≤ p) (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝 1)
          (𝓝 (riemannLiouvilleIntegral α a f x)) ∧
        Tendsto (fun ρ ↦ katugampolaIntegral ρ α a f x) (𝓝[>] 0)
          (𝓝 (hadamardIntegral α a f x)) :=
  ae_tendsto_katugampolaIntegral_of_memXcp ha hab hα hc hp hf

/-- Almost-everywhere right-sided $\rho \to 1$ and $\rho \to 0^+$ limiting recovery on `ℂ` for any
$f \in X_c^p(a, b)$ ($0 < a \le b$, $c \le 1$, $1 \le p$, $\alpha > 0$). -/
theorem katugampolaIntegralRight_ae_limits_xcp_complex {α c a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hc : c ≤ 1) (hp : 1 ≤ p) (hf : MemXcp c p a b f) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝 1)
          (𝓝 (riemannLiouvilleIntegralRight α b f x)) ∧
        Tendsto (fun ρ ↦ katugampolaIntegralRight ρ α b f x) (𝓝[>] 0)
          (𝓝 (hadamardIntegralRight α b f x)) :=
  ae_tendsto_katugampolaIntegralRight_of_memXcp ha hab hα hc hp hf

/-- Concrete `ℂ`-valued limiting recovery witnesses on $[1, e]$ at order $\alpha = 1 / 2$ for both
$\rho \to 1$ and $\rho \to 0^+$ (left- and right-sided). -/
theorem katugampola_limits_complex_witness :
    Tendsto (fun ρ ↦
        katugampolaIntegral ρ (1 / 2) 1 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) (Real.exp 1)) (𝓝 1)
        (𝓝 ((2 * Real.sqrt (Real.exp 1 - 1) / Real.sqrt Real.pi : ℝ) • (1 + Complex.I : ℂ))) ∧
      Tendsto (fun ρ ↦
        katugampolaIntegral ρ (1 / 2) 1 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) (Real.exp 1)) (𝓝[>] 0)
        (𝓝 ((2 / Real.sqrt Real.pi : ℝ) • (1 + Complex.I : ℂ))) ∧
      Tendsto (fun ρ ↦ katugampolaIntegralRight ρ (1 / 2) (Real.exp 1) (fun _ : ℝ ↦ Complex.I) 1)
        (𝓝 1) (𝓝 ((2 * Real.sqrt (Real.exp 1 - 1) / Real.sqrt Real.pi : ℝ) • Complex.I)) ∧
      Tendsto (fun ρ ↦ katugampolaIntegralRight ρ (1 / 2) (Real.exp 1) (fun _ : ℝ ↦ Complex.I) 1)
        (𝓝[>] 0) (𝓝 ((2 / Real.sqrt Real.pi : ℝ) • Complex.I)) := by
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨hL1, hL0⟩ := katugampolaIntegral_limits_complex (α := 1 / 2)
    (f := fun _ : ℝ ↦ (1 + Complex.I : ℂ)) zero_lt_one hexp (by norm_num)
    (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const)
  obtain ⟨hR1, hR0⟩ := katugampolaIntegralRight_limits_complex (α := 1 / 2)
    (f := fun _ : ℝ ↦ Complex.I) zero_lt_one hexp (by norm_num)
    (ContinuousOn.riemannLiouvilleIntegrableRight (by norm_num) continuousOn_const)
  rw [riemannLiouvilleIntegral_const (by norm_num) hexp.le,
    show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, gamma_three_halves_eq, ← Real.sqrt_eq_rpow,
    show (Real.sqrt (Real.exp 1 - 1) / (Real.sqrt Real.pi / 2)) =
      2 * Real.sqrt (Real.exp 1 - 1) / Real.sqrt Real.pi by ring] at hL1
  rw [riemannLiouvilleIntegralRight_const (by norm_num) hexp.le,
    show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, gamma_three_halves_eq, ← Real.sqrt_eq_rpow,
    show (Real.sqrt (Real.exp 1 - 1) / (Real.sqrt Real.pi / 2)) =
      2 * Real.sqrt (Real.exp 1 - 1) / Real.sqrt Real.pi by ring] at hR1
  rw [hadamardIntegral_complex_witness.2.1] at hL0
  rw [hadamardIntegral_complex_witness.2.2.1] at hR0
  exact ⟨hL1, hL0, hR1, hR0⟩

end WellDefinedAndLimits

end Papers.arxiv_2404_09400
