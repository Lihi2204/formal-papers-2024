module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Convolution.Young

/-!
# Riemann–Liouville Fractional Integral Operators and $C_0$-Semigroups on Bochner–Lebesgue Spaces

Develops the order-$0$ extension $J_{t_0, t}^\alpha$, almost-everywhere Bochner integrability,
Young-convolution $L^p$ boundedness, the $L^1$ fractional semigroup identity, strong
right-continuity at $0^+$, and the bundled $C_0$-semigroup structure of the left-sided
Riemann–Liouville fractional integral operators on $L^p(t_0, t_1; X)$ ($1 \le p < \infty$) for an
arbitrary real Banach space $X$.

## Main declarations

- `Papers.«arxiv-2408.10180».riemannLiouvilleIntegralExt`: left-sided Riemann–Liouville fractional
  integral extended at order $0$ by $J_{t_0, t}^0 f = f$.
- `Papers.«arxiv-2408.10180».ae_riemannLiouvilleIntegrable`: almost-everywhere Bochner
  integrability of $J_{t_0, t}^\alpha f(x)$ on $(t_0, t_1)$ for $\alpha > 0$ and
  $f \in L^1(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».eLpNorm_riemannLiouvilleIntegral_le`,
  `Papers.«arxiv-2408.10180».memLp_riemannLiouvilleIntegral`,
  `Papers.«arxiv-2408.10180».riemannLiouvilleLpCLM`,
  `Papers.«arxiv-2408.10180».norm_riemannLiouvilleLpCLM_le`: $L^p(t_0, t_1; X)$ boundedness of
  $J_{t_0, t}^\alpha$ with operator norm at most $(t_1 - t_0)^\alpha / \Gamma(\alpha + 1)$ for
  $1 \le p \le \infty$.
- `Papers.«arxiv-2408.10180».riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae`,
  `Papers.«arxiv-2408.10180».riemannLiouvilleLpCLM_add`,
  `Papers.«arxiv-2408.10180».tendsto_riemannLiouvilleLpCLM_nhdsWithin_zero_right`,
  `Papers.«arxiv-2408.10180».riemannLiouvilleC0Semigroup`: almost-everywhere semigroup law on $L^1$,
  operator semigroup law on $L^p$, strong right-continuity at $0^+$ for $1 \le p < \infty$, and the
  bundled `TauCeti.Semigroups.StronglyContinuousSemigroup` on $L^p(t_0, t_1; X)$.

## Source correspondence

* `main.tex` (Section 2, Definition 3 & `\label{remarkfracriint}`,
  lines 113–143):
  - `Papers.«arxiv-2408.10180».riemannLiouvilleIntegralExt`,
    `Papers.«arxiv-2408.10180».ae_riemannLiouvilleIntegrable`,
    `Papers.«arxiv-2408.10180».eLpNorm_riemannLiouvilleIntegral_le`,
    `Papers.«arxiv-2408.10180».memLp_riemannLiouvilleIntegral`,
    `Papers.«arxiv-2408.10180».riemannLiouvilleLpCLM`,
    `Papers.«arxiv-2408.10180».norm_riemannLiouvilleLpCLM_apply_le`,
    `Papers.«arxiv-2408.10180».norm_riemannLiouvilleLpCLM_le`,
    `Papers.«arxiv-2408.10180».riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae`,
    `Papers.«arxiv-2408.10180».riemannLiouvilleLpCLM_add`,
    `Papers.«arxiv-2408.10180».tendsto_riemannLiouvilleLpCLM_nhdsWithin_zero_right`,
    `Papers.«arxiv-2408.10180».riemannLiouvilleC0Semigroup`.

## Formalization notes

* **Duplicate LaTeX label**: `\label{fracinit}` is used twice in `main.tex` (Definition 3 line 115
  and Definition 5 line 147).
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Convolution ENNReal NNReal Topology

/-! ### Extended RL Fractional Integral and $L^p$ Boundedness -/

section RiemannLiouvilleExtAndLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extended left-sided Riemann–Liouville fractional integral $J_{t_0, t}^\alpha f$, coinciding
with the identity $f$ at $\alpha = 0$ and with `MeasureTheory.riemannLiouvilleIntegral α t₀ f` for
$\alpha \ne 0$. -/
noncomputable def riemannLiouvilleIntegralExt (α t₀ : ℝ) (f : ℝ → X) : ℝ → X :=
  if α = 0 then f else riemannLiouvilleIntegral α t₀ f

/-- Definitional unfolding of `riemannLiouvilleIntegralExt`. -/
lemma riemannLiouvilleIntegralExt_def (α t₀ : ℝ) (f : ℝ → X) :
    riemannLiouvilleIntegralExt α t₀ f = if α = 0 then f else riemannLiouvilleIntegral α t₀ f := by
  rw [riemannLiouvilleIntegralExt]

@[simp, grind =]
theorem riemannLiouvilleIntegralExt_zero (t₀ : ℝ) (f : ℝ → X) :
    riemannLiouvilleIntegralExt 0 t₀ f = f := by
  simp [riemannLiouvilleIntegralExt]

/-- For $\alpha \ne 0$, `riemannLiouvilleIntegralExt α t₀ f` equals
`MeasureTheory.riemannLiouvilleIntegral α t₀ f`. -/
theorem riemannLiouvilleIntegralExt_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t₀ : ℝ) (f : ℝ → X) :
    riemannLiouvilleIntegralExt α t₀ f = riemannLiouvilleIntegral α t₀ f := by
  simp [riemannLiouvilleIntegralExt, hα]

/-- For $\alpha > 0$, `riemannLiouvilleIntegralExt α t₀ f` equals
`MeasureTheory.riemannLiouvilleIntegral α t₀ f`. -/
theorem riemannLiouvilleIntegralExt_of_pos {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (f : ℝ → X) :
    riemannLiouvilleIntegralExt α t₀ f = riemannLiouvilleIntegral α t₀ f :=
  riemannLiouvilleIntegralExt_of_ne_zero hα.ne' t₀ f

@[simp]
theorem riemannLiouvilleIntegralExt_zero_right (α t₀ : ℝ) :
    riemannLiouvilleIntegralExt α t₀ (0 : ℝ → X) = 0 := by
  by_cases hα : α = 0 <;> ext x <;> simp [riemannLiouvilleIntegralExt, hα]

@[simp]
theorem riemannLiouvilleIntegralExt_neg (α t₀ : ℝ) (f : ℝ → X) :
    riemannLiouvilleIntegralExt α t₀ (-f) = -riemannLiouvilleIntegralExt α t₀ f := by
  by_cases hα : α = 0 <;> ext x <;> simp [riemannLiouvilleIntegralExt, hα]

@[simp]
theorem riemannLiouvilleIntegralExt_const_smul (α t₀ c : ℝ) (f : ℝ → X) :
    riemannLiouvilleIntegralExt α t₀ (c • f) = c • riemannLiouvilleIntegralExt α t₀ f := by
  by_cases hα : α = 0 <;> ext x <;> simp [riemannLiouvilleIntegralExt, hα]

/-- Almost-everywhere invariance of `MeasureTheory.riemannLiouvilleIntegral` on $(t_0, t_1)$: if
$f$ and $g$ agree almost everywhere on $(t_0, t_1)$, then so do $J_{t_0, t}^\alpha f$ and
$J_{t_0, t}^\alpha g$. -/
theorem riemannLiouvilleIntegral_ae_eq_of_ae_eq {α t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    riemannLiouvilleIntegral α t₀ f =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral α t₀ g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [ae_imp_of_ae_restrict hfg] with s hs hsx
  rw [hs ⟨hsx.1, hsx.2.trans hx.2⟩]

/-- Almost-everywhere invariance of `riemannLiouvilleIntegralExt` on $(t_0, t_1)$. -/
theorem riemannLiouvilleIntegralExt_ae_eq_of_ae_eq {α t₀ t₁ : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Ioo t₀ t₁)] g) :
    riemannLiouvilleIntegralExt α t₀ f =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegralExt α t₀ g := by
  by_cases hα : α = 0
  · simpa [hα] using hfg
  · simpa [riemannLiouvilleIntegralExt_of_ne_zero hα] using
      riemannLiouvilleIntegral_ae_eq_of_ae_eq hfg

private noncomputable def rlKernel (α d : ℝ) : ℝ → ℝ :=
  (Ioo 0 d).indicator fun u ↦ u ^ (α - 1) / Real.Gamma α

private lemma rlKernel_measurable (α d : ℝ) : Measurable (rlKernel α d) :=
  (((measurable_id.pow_const (α - 1)).div_const _).indicator measurableSet_Ioo)

private lemma rlKernel_integrand_eq_indicator {α t₀ t₁ x : ℝ} (hx : x ∈ Ioo t₀ t₁)
    (f : ℝ → X) :
    (fun s ↦ rlKernel α (t₁ - t₀) (x - s) • (Ioo t₀ t₁).indicator f s) =
      (Ioo t₀ x).indicator fun s ↦ ((x - s) ^ (α - 1) / Real.Gamma α) • f s := by
  ext s
  by_cases hsx : s ∈ Ioo t₀ x
  · have hs : s ∈ Ioo t₀ t₁ := ⟨hsx.1, hsx.2.trans hx.2⟩
    have hxs : x - s ∈ Ioo 0 (t₁ - t₀) := ⟨sub_pos.mpr hsx.2, by linarith [hsx.1, hx.2]⟩
    simp [rlKernel, indicator_of_mem hsx, indicator_of_mem hs, indicator_of_mem hxs]
  · rw [indicator_of_notMem hsx]
    by_cases hs : s ∈ Ioo t₀ t₁
    · have hnot : x - s ∉ Ioo 0 (t₁ - t₀) := fun h ↦ hsx ⟨hs.1, sub_pos.mp h.1⟩
      simp [rlKernel, indicator_of_notMem hnot]
    · simp [indicator_of_notMem hs]

private lemma riemannLiouvilleIntegral_eq_convolution_on_Ioo {α t₀ t₁ x : ℝ}
    (hx : x ∈ Ioo t₀ t₁) (f : ℝ → X) :
    riemannLiouvilleIntegral α t₀ f x =
      (rlKernel α (t₁ - t₀) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (Ioo t₀ t₁).indicator f) x := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  have hsub := integral_sub_left_eq_self
    (fun u ↦ rlKernel α (t₁ - t₀) u • (Ioo t₀ t₁).indicator f (x - u)) x (μ := volume)
  simp only [sub_sub_cancel] at hsub
  rw [← hsub, rlKernel_integrand_eq_indicator hx f, integral_indicator measurableSet_Ioo,
    riemannLiouvilleIntegral_def]

private lemma rlKernel_integrable {α d : ℝ} (hα : 0 < α) (hd : 0 ≤ d) :
    Integrable (rlKernel α d) volume := by
  rw [rlKernel, integrable_indicator_iff measurableSet_Ioo]
  rcases eq_or_lt_of_le hd with rfl | _
  · simp
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const _

private lemma eLpNorm_rlKernel_one {α d : ℝ} (hα : 0 < α) (hd : 0 ≤ d) :
    eLpNorm (rlKernel α d) 1 volume = ENNReal.ofReal (d ^ α / Real.Gamma (α + 1)) := by
  have hint := rlKernel_integrable hα hd
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  congr 1
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hnorm : (fun u ↦ ‖rlKernel α d u‖) =
      (Ioo 0 d).indicator fun u ↦ u ^ (α - 1) / Real.Gamma α := by
    ext u
    by_cases hu : u ∈ Ioo 0 d
    · simp [rlKernel, indicator_of_mem hu, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]
    · simp [rlKernel, indicator_of_notMem hu]
  rw [hnorm, integral_indicator measurableSet_Ioo]
  rcases eq_or_lt_of_le hd with rfl | _
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero, Real.Gamma_add_one hα.ne']
    field_simp [hα.ne', hG.ne']

/-- For $\alpha > 0$ and any $f$ integrable on $(t_0, t_1)$, the Riemann–Liouville fractional
integral $J_{t_0, t}^\alpha f(x)$ is Bochner-integrable at almost every $x \in (t_0, t_1)$. -/
theorem ae_riemannLiouvilleIntegrable {α t₀ t₁ : ℝ} {f : ℝ → X}
    (hα : 0 < α) (hf : IntegrableOn f (Ioo t₀ t₁)) :
    ∀ᵐ x ∂volume.restrict (Ioo t₀ t₁), RiemannLiouvilleIntegrable α t₀ f x := by
  rcases le_or_gt t₁ t₀ with hle | hlt
  · simp [Ioo_eq_empty_of_le hle]
  · have hK := rlKernel_integrable hα (sub_nonneg.mpr hlt.le)
    have hf₀ := (integrable_indicator_iff measurableSet_Ioo).mpr hf
    have hae := hK.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ (E := X)) hf₀
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with x hx hconv
    have hswap := hconv.integrable_swap
    change Integrable (fun s ↦ rlKernel α (t₁ - t₀) (x - s) • (Ioo t₀ t₁).indicator f s) volume
      at hswap
    rwa [rlKernel_integrand_eq_indicator hx f, integrable_indicator_iff measurableSet_Ioo] at hswap

/-- Young-convolution $L^p$ bound in extended nonnegative seminorm: for $\alpha > 0$, $1 \le p \le
\infty$, $t_0 \le t_1$, and $f \in L^p(t_0, t_1; X)$,
$\|J_{t_0, t}^\alpha f\|_{L^p(t_0, t_1; X)} \le
\frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)} \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem eLpNorm_riemannLiouvilleIntegral_le {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hα : 0 < α) (hp : 1 ≤ p) (ht : t₀ ≤ t₁) (hf : MemLp f p (volume.restrict (Ioo t₀ t₁))) :
    eLpNorm (riemannLiouvilleIntegral α t₀ f) p (volume.restrict (Ioo t₀ t₁)) ≤
      ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
        eLpNorm f p (volume.restrict (Ioo t₀ t₁)) := by
  let L : ℝ →L[ℝ] X →L[ℝ] X := ContinuousLinearMap.lsmul ℝ ℝ
  let K₀ := rlKernel α (t₁ - t₀)
  let f₀ := (Ioo t₀ t₁).indicator f
  have hK_meas : AEStronglyMeasurable K₀ volume :=
    (rlKernel_measurable α (t₁ - t₀)).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f₀ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hf.aestronglyMeasurable
  have hae : riemannLiouvilleIntegral α t₀ f =ᵐ[volume.restrict (Ioo t₀ t₁)]
      (K₀ ⋆[L, volume] f₀) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      riemannLiouvilleIntegral_eq_convolution_on_Ioo hx f
  have hL_le : ‖L‖ₑ ≤ 1 := by
    have hL_norm : ‖L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by simp [L, norm_smul]
    exact ofReal_norm L ▸ ENNReal.ofReal_le_one.mpr hL_norm
  calc eLpNorm (riemannLiouvilleIntegral α t₀ f) p (volume.restrict (Ioo t₀ t₁))
      = eLpNorm (K₀ ⋆[L, volume] f₀) p (volume.restrict (Ioo t₀ t₁)) := eLpNorm_congr_ae hae
    _ ≤ eLpNorm (K₀ ⋆[L, volume] f₀) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ‖L‖ₑ * eLpNorm K₀ 1 volume * eLpNorm f₀ p volume :=
        eLpNorm_convolution_le L hK_meas hf_meas hp
    _ ≤ 1 * eLpNorm K₀ 1 volume * eLpNorm f₀ p volume := by gcongr
    _ = ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
          eLpNorm f p (volume.restrict (Ioo t₀ t₁)) := by
        dsimp only [K₀, f₀]
        rw [one_mul, eLpNorm_rlKernel_one hα (sub_nonneg.mpr ht),
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]

/-- For $\alpha > 0$ and $1 \le p \le \infty$, the Riemann–Liouville fractional integral maps
$L^p(t_0, t_1; X)$ into itself. -/
theorem memLp_riemannLiouvilleIntegral {α : ℝ} {p : ℝ≥0∞} {t₀ t₁ : ℝ} {f : ℝ → X}
    (hα : 0 < α) (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict (Ioo t₀ t₁))) :
    MemLp (riemannLiouvilleIntegral α t₀ f) p (volume.restrict (Ioo t₀ t₁)) := by
  rw [memLp_iff]
  rcases le_or_gt t₁ t₀ with hle | hlt
  · simp [Ioo_eq_empty_of_le hle]
  · exact (eLpNorm_riemannLiouvilleIntegral_le hα hp hlt.le hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

private lemma toReal_eLpNorm_riemannLiouvilleIntegral_le {α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (f : Lp X p (volume.restrict (Ioo t₀ t₁))) :
    (eLpNorm (riemannLiouvilleIntegral α t₀ (⇑f)) p (volume.restrict (Ioo t₀ t₁))).toReal ≤
      ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) * ‖f‖ := by
  have hbound := eLpNorm_riemannLiouvilleIntegral_le hα Fact.out ht (Lp.memLp f)
  have hfin : ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
      eLpNorm (⇑f) p (volume.restrict (Ioo t₀ t₁)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hc_nn : 0 ≤ (t₁ - t₀) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) _)
      (Real.Gamma_pos_of_pos (by linarith)).le
  calc (eLpNorm (riemannLiouvilleIntegral α t₀ (⇑f)) p (volume.restrict (Ioo t₀ t₁))).toReal
      ≤ (ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
          eLpNorm (⇑f) p (volume.restrict (Ioo t₀ t₁))).toReal :=
        ENNReal.toReal_mono hfin hbound
    _ = ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) * ‖f‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, Lp.norm_def]

end RiemannLiouvilleExtAndLp

/-! ### Bundled $L^p$ Operators and $C_0$-Semigroup Structure -/

section RiemannLiouvilleLpCLM

private noncomputable def riemannLiouvillePosLpCLM
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    Lp X p (volume.restrict (Ioo t₀ t₁)) →L[ℝ] Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_riemannLiouvilleIntegral hα Fact.out (Lp.memLp f)).toLp
        (riemannLiouvilleIntegral α t₀ (⇑f))
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hsum : riemannLiouvilleIntegral α t₀ (⇑f + ⇑g) =ᵐ[volume.restrict (Ioo t₀ t₁)]
            riemannLiouvilleIntegral α t₀ (⇑f) + riemannLiouvilleIntegral α t₀ (⇑g) := by
          filter_upwards [ae_riemannLiouvilleIntegrable hα
              (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out)),
            ae_riemannLiouvilleIntegrable hα
              (memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent Fact.out))] with _ hfx hgx
          exact riemannLiouvilleIntegral_add hfx hgx
        refine (MemLp.coeFn_toLp _).trans ?_
        refine ((riemannLiouvilleIntegral_ae_eq_of_ae_eq (Lp.coeFn_add f g)).trans hsum).trans ?_
        exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have h2 : riemannLiouvilleIntegral α t₀ (c • ⇑f) =
            c • riemannLiouvilleIntegral α t₀ (⇑f) :=
          funext fun x ↦ riemannLiouvilleIntegral_const_smul α t₀ c (⇑f) x
        refine (MemLp.coeFn_toLp _).trans ?_
        refine ((riemannLiouvilleIntegral_ae_eq_of_ae_eq (Lp.coeFn_smul c f)).trans
          (EventuallyEq.of_eq h2)).trans ?_
        exact ((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul c _).symm }
    ((max 0 (t₁ - t₀)) ^ α / Real.Gamma (α + 1))
    (fun f ↦ by
      change ‖(memLp_riemannLiouvilleIntegral hα Fact.out (Lp.memLp f)).toLp
        (riemannLiouvilleIntegral α t₀ (⇑f))‖ ≤ _
      rcases le_or_gt t₁ t₀ with hle | hlt
      · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
        simp only [Lp.norm_toLp, h0, eLpNorm_measure_zero, ENNReal.toReal_zero]
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (le_max_left _ _) _)
          (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg _)
      · rw [max_eq_right (sub_nonneg.mpr hlt.le), Lp.norm_toLp]
        exact toReal_eLpNorm_riemannLiouvilleIntegral_le hα hlt.le f)

/-- Bundled continuous linear Riemann–Liouville fractional integral operator on
$L^p(t_0, t_1; X)$ ($1 \le p \le \infty$): equal to the identity at $\alpha = 0$, to
$[J_{t_0, t}^\alpha f]$ for $\alpha > 0$, and to $0$ for $\alpha < 0$. -/
noncomputable def riemannLiouvilleLpCLM
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    Lp X p (volume.restrict (Ioo t₀ t₁)) →L[ℝ] Lp X p (volume.restrict (Ioo t₀ t₁)) :=
  if α = 0 then ContinuousLinearMap.id ℝ _
  else if hpos : 0 < α then riemannLiouvillePosLpCLM X hpos p t₀ t₁
  else 0

@[simp]
theorem riemannLiouvilleLpCLM_zero
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    riemannLiouvilleLpCLM X 0 p t₀ t₁ = ContinuousLinearMap.id ℝ _ := by
  simp [riemannLiouvilleLpCLM]

section Props

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For $\alpha > 0$, `riemannLiouvilleLpCLM X α p t₀ t₁ f` is represented almost everywhere on
$(t_0, t_1)$ by `MeasureTheory.riemannLiouvilleIntegral α t₀ (⇑f)`. -/
theorem coeFn_riemannLiouvilleLpCLM_of_pos {α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (f : Lp X p (volume.restrict (Ioo t₀ t₁))) :
    ⇑(riemannLiouvilleLpCLM X α p t₀ t₁ f) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral α t₀ (⇑f) := by
  simp only [riemannLiouvilleLpCLM, hα.ne', ↓reduceIte, hα, ↓reduceDIte,
    riemannLiouvillePosLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Pointwise $L^p$ operator bound $\|J_{t_0, t}^\alpha f\|_{L^p} \le
\frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)} \|f\|_{L^p}$ for $\alpha > 0$ and $t_0 \le t_1$. -/
theorem norm_riemannLiouvilleLpCLM_apply_le {α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (f : Lp X p (volume.restrict (Ioo t₀ t₁))) :
    ‖riemannLiouvilleLpCLM X α p t₀ t₁ f‖ ≤
      ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) * ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_riemannLiouvilleLpCLM_of_pos hα f)]
  exact toReal_eLpNorm_riemannLiouvilleIntegral_le hα ht f

/-- Operator-norm bound $\|J_{t_0, t}^\alpha\|_{\mathcal{L}(L^p)} \le
\frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)}$ for $\alpha > 0$ and $t_0 \le t_1$. -/
theorem norm_riemannLiouvilleLpCLM_le {α : ℝ} (hα : 0 < α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ‖riemannLiouvilleLpCLM X α p t₀ t₁‖ ≤ (t₁ - t₀) ^ α / Real.Gamma (α + 1) :=
  ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) _)
      (Real.Gamma_pos_of_pos (by linarith)).le)
    (norm_riemannLiouvilleLpCLM_apply_le hα ht)

end Props

end RiemannLiouvilleLpCLM

section RiemannLiouvilleSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Almost-everywhere fractional semigroup identity on $L^1(t_0, t_1; X)$: for $\alpha > 0$,
$\beta > 0$, and $f$ integrable on $(t_0, t_1)$,
$J_{t_0, t}^\alpha (J_{t_0, t}^\beta f) = J_{t_0, t}^{\alpha + \beta} f$ almost everywhere on
$(t_0, t_1)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae {α β t₀ t₁ : ℝ} {f : ℝ → X}
    (hα : 0 < α) (hβ : 0 < β) (hf : IntegrableOn f (Ioo t₀ t₁)) :
    riemannLiouvilleIntegral α t₀ (riemannLiouvilleIntegral β t₀ f) =ᵐ[
        volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (α + β) t₀ f := by
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  let μ := volume.restrict (Ioo t₀ t₁)
  let T₁ := (riemannLiouvilleLpCLM X α 1 t₀ t₁).comp (riemannLiouvilleLpCLM X β 1 t₀ t₁)
  let T₂ := riemannLiouvilleLpCLM X (α + β) 1 t₀ t₁
  have hT_eq : T₁ = T₂ := by
    have hdense : DenseRange (BoundedContinuousFunction.toLp 1 μ ℝ : (ℝ →ᵇ X) →L[ℝ] Lp X 1 μ) :=
      BoundedContinuousFunction.toLp_denseRange X μ ℝ ENNReal.one_ne_top
    refine DFunLike.coe_injective
      (hdense.equalizer T₁.continuous T₂.continuous (funext fun g ↦ Lp.ext ?_))
    have hg_coe : ⇑(BoundedContinuousFunction.toLp 1 μ ℝ g) =ᵐ[μ] (g : ℝ → X) :=
      BoundedContinuousFunction.coeFn_toLp 1 μ ℝ g
    have h1 : ⇑(T₁ (BoundedContinuousFunction.toLp 1 μ ℝ g)) =ᵐ[μ]
        riemannLiouvilleIntegral α t₀ (riemannLiouvilleIntegral β t₀ (g : ℝ → X)) :=
      (coeFn_riemannLiouvilleLpCLM_of_pos hα _).trans
        (riemannLiouvilleIntegral_ae_eq_of_ae_eq
          ((coeFn_riemannLiouvilleLpCLM_of_pos hβ _).trans
            (riemannLiouvilleIntegral_ae_eq_of_ae_eq hg_coe)))
    have h2 : ⇑(T₂ (BoundedContinuousFunction.toLp 1 μ ℝ g)) =ᵐ[μ]
        riemannLiouvilleIntegral (α + β) t₀ (g : ℝ → X) :=
      (coeFn_riemannLiouvilleLpCLM_of_pos (add_pos hα hβ) _).trans
        (riemannLiouvilleIntegral_ae_eq_of_ae_eq hg_coe)
    have hpt : riemannLiouvilleIntegral α t₀ (riemannLiouvilleIntegral β t₀ (g : ℝ → X)) =ᵐ[μ]
        riemannLiouvilleIntegral (α + β) t₀ (g : ℝ → X) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ
        g.continuous.continuousOn (Ioo_subset_Icc_self hx)
    exact (h1.trans hpt).trans h2.symm
  let fLp : Lp X 1 μ := (memLp_one_iff_integrable.mpr hf).toLp f
  have hfLp : ⇑fLp =ᵐ[μ] f := MemLp.coeFn_toLp _
  have h1 : ⇑(T₁ fLp) =ᵐ[μ] riemannLiouvilleIntegral α t₀ (riemannLiouvilleIntegral β t₀ f) :=
    (coeFn_riemannLiouvilleLpCLM_of_pos hα _).trans
      (riemannLiouvilleIntegral_ae_eq_of_ae_eq
        ((coeFn_riemannLiouvilleLpCLM_of_pos hβ _).trans
          (riemannLiouvilleIntegral_ae_eq_of_ae_eq hfLp)))
  have h2 : ⇑(T₂ fLp) =ᵐ[μ] riemannLiouvilleIntegral (α + β) t₀ f :=
    (coeFn_riemannLiouvilleLpCLM_of_pos (add_pos hα hβ) _).trans
      (riemannLiouvilleIntegral_ae_eq_of_ae_eq hfLp)
  rw [hT_eq] at h1
  exact h1.symm.trans h2

/-- Semigroup composition law for the $L^p$ Riemann–Liouville operators ($1 \le p \le \infty$):
for $\alpha \ge 0$ and $\beta \ge 0$,
$J_{t_0, t}^{\alpha + \beta} = J_{t_0, t}^\alpha \circ J_{t_0, t}^\beta$ in
$\mathcal{L}(L^p(t_0, t_1; X))$. -/
theorem riemannLiouvilleLpCLM_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} :
    riemannLiouvilleLpCLM X (α + β) p t₀ t₁ =
      (riemannLiouvilleLpCLM X α p t₀ t₁).comp (riemannLiouvilleLpCLM X β p t₀ t₁) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  ext f
  have hf_int : IntegrableOn (⇑f) (Ioo t₀ t₁) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out)
  have h1 := coeFn_riemannLiouvilleLpCLM_of_pos (add_pos hα_pos hβ_pos) f
  have h2 := (coeFn_riemannLiouvilleLpCLM_of_pos hα_pos _).trans
    (riemannLiouvilleIntegral_ae_eq_of_ae_eq (coeFn_riemannLiouvilleLpCLM_of_pos hβ_pos f))
  exact h1.trans ((riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hα_pos hβ_pos
    hf_int).symm.trans h2.symm)

private lemma continuousAt_gamma_add_one : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α + 1)) 0 :=
  (Real.differentiableAt_Gamma (s := 1) fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp_of_eq
    (continuous_add_const 1).continuousAt (zero_add 1)

private lemma continuousAt_rpow_div_gamma_add_one {d : ℝ} (hd : 0 < d) :
    ContinuousAt (fun α : ℝ ↦ d ^ α / Real.Gamma (α + 1)) 0 :=
  (continuousAt_const.rpow continuousAt_id (Or.inl hd.ne')).div continuousAt_gamma_add_one
    (by simp)

private lemma tendsto_riemannLiouvilleIntegral_bcf_pt {t₀ t₁ x : ℝ} (hx : x ∈ Ioo t₀ t₁)
    (g : ℝ →ᵇ X) :
    Tendsto (fun α : ℝ ↦ riemannLiouvilleIntegral α t₀ (g : ℝ → X) x) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := x))
    (ε / 4) (by positivity)
  have hx0 : 0 < x - t₀ := sub_pos.mpr hx.1
  let δ := min (δ₁ / 2) ((x - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hc : Tendsto (fun α : ℝ ↦ (x - t₀) ^ α / Real.Gamma (α + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuousAt_rpow_div_gamma_add_one hx0).tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun α : ℝ ↦ ‖((x - t₀) ^ α / Real.Gamma (α + 1) - 1) • g x‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hc.sub (tendsto_const_nhds (x := (1 : ℝ)))).smul
      (tendsto_const_nhds (x := g x))).norm
  have hlim3 : Tendsto
      (fun α : ℝ ↦ (x - t₀) * (2 * ‖g‖ * δ ^ (α - 1) * (α / Real.Gamma (α + 1))))
      (𝓝[>] 0) (𝓝 0) := by
    have hδ_cont : ContinuousAt (fun α : ℝ ↦ δ ^ (α - 1)) 0 :=
      continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl hδ_pos.ne')
    have hG_cont : ContinuousAt (fun α : ℝ ↦ α / Real.Gamma (α + 1)) 0 :=
      continuousAt_id.div continuousAt_gamma_add_one (by simp)
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hδ_cont.tendsto).mul
      hG_cont.tendsto)).mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto
      (fun α : ℝ ↦ ‖((x - t₀) ^ α / Real.Gamma (α + 1) - 1) • g x‖ +
        ((ε / 4) * ((x - t₀) ^ α / Real.Gamma (α + 1)) +
          (x - t₀) * (2 * ‖g‖ * δ ^ (α - 1) * (α / Real.Gamma (α + 1)))))
      (𝓝[>] 0) (𝓝 (ε / 4)) := by
    simpa using hlim1.add ((tendsto_const_nhds.mul hc).add hlim3)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hsum_lim.eventually (gt_mem_nhds (by linarith : ε / 4 < ε))] with α hαI hα_lt
  have hα : 0 < α := hαI.1
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hsplit : riemannLiouvilleIntegral α t₀ (g : ℝ → X) x - g x =
      ((x - t₀) ^ α / Real.Gamma (α + 1) - 1) • g x +
        riemannLiouvilleIntegral α t₀ (fun s ↦ g s - g x) x := by
    have h_eq : riemannLiouvilleIntegral α t₀ (g : ℝ → X) x =
        riemannLiouvilleIntegral α t₀ ((fun _ ↦ g x) + (⇑g - fun _ ↦ g x)) x :=
      congrArg (fun h ↦ riemannLiouvilleIntegral α t₀ h x) (by ext s; simp)
    rw [h_eq, riemannLiouvilleIntegral_add
        (ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const)
        (ContinuousOn.riemannLiouvilleIntegrable hα
          (g.continuous.sub continuous_const).continuousOn),
      riemannLiouvilleIntegral_const hα hx.1.le (g x), sub_smul, one_smul]
    change ((x - t₀) ^ α / Real.Gamma (α + 1)) • g x +
        riemannLiouvilleIntegral α t₀ (fun s ↦ g s - g x) x - g x = _
    abel
  have hrem_le : ‖riemannLiouvilleIntegral α t₀ (fun s ↦ g s - g x) x‖ ≤
      (ε / 4) * ((x - t₀) ^ α / Real.Gamma (α + 1)) +
        (x - t₀) * (2 * ‖g‖ * δ ^ (α - 1) * (α / Real.Gamma (α + 1))) := by
    let c₂ : ℝ := 2 * ‖g‖ * δ ^ (α - 1) / Real.Gamma α
    have hrpow_int : IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo t₀ x) := by
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume t₀ x := by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - t₀)
            (by linarith)).comp_sub_left x).symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp h1
    have hdom : IntegrableOn
        (fun s : ℝ ↦ ((ε / 4) / Real.Gamma α) * (x - s) ^ (α - 1) + c₂) (Ioo t₀ x) :=
      (hrpow_int.const_mul _).add (integrableOn_const measure_Ioo_lt_top.ne)
    calc ‖riemannLiouvilleIntegral α t₀ (fun s ↦ g s - g x) x‖
        ≤ ∫ s in Ioo t₀ x, (((ε / 4) / Real.Gamma α) * (x - s) ^ (α - 1) + c₂) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hxs : 0 < x - s := sub_pos.mpr hs.2
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxs _),
            abs_of_pos hG]
          have hc₂_nn : 0 ≤ c₂ :=
            div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ_pos.le _)) hG.le
          by_cases hnear : x - s < δ
          · have hdist : dist s x < δ₁ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_pos hxs]; exact hnear.trans hδ_lt_δ₁
            have hgs : ‖g s - g x‖ ≤ ε / 4 := by
              simpa only [dist_eq_norm] using (hδ₁ hdist).le
            have h1 := mul_le_mul_of_nonneg_left hgs
              (div_nonneg (Real.rpow_nonneg hxs.le (α - 1)) hG.le)
            have heq : (x - s) ^ (α - 1) / Real.Gamma α * (ε / 4) =
                ((ε / 4) / Real.Gamma α) * (x - s) ^ (α - 1) := by ring
            linarith
          · have hrpow_le : (x - s) ^ (α - 1) ≤ δ ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos hδ_pos (not_lt.mp hnear) (by linarith [hαI.2])
            have hgs : ‖g s - g x‖ ≤ 2 * ‖g‖ := by
              linarith [norm_sub_le (g s) (g x), g.norm_coe_le_norm s, g.norm_coe_le_norm x]
            have h1_nn : 0 ≤ ((ε / 4) / Real.Gamma α) * (x - s) ^ (α - 1) := by positivity
            have hfar_le : (x - s) ^ (α - 1) / Real.Gamma α * ‖g s - g x‖ ≤ c₂ := by
              dsimp only [c₂]
              calc (x - s) ^ (α - 1) / Real.Gamma α * ‖g s - g x‖
                  ≤ (δ ^ (α - 1) / Real.Gamma α) * (2 * ‖g‖) :=
                    mul_le_mul (div_le_div_of_nonneg_right hrpow_le hG.le) hgs
                      (norm_nonneg _) (div_nonneg (Real.rpow_nonneg hδ_pos.le _) hG.le)
                _ = 2 * ‖g‖ * δ ^ (α - 1) / Real.Gamma α := by ring
            linarith
      _ = (ε / 4) * ((x - t₀) ^ α / Real.Gamma (α + 1)) +
            (x - t₀) * (2 * ‖g‖ * δ ^ (α - 1) * (α / Real.Gamma (α + 1))) := by
          rw [integral_add (hrpow_int.const_mul _) (integrableOn_const measure_Ioo_lt_top.ne),
            integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal hx0.le, smul_eq_mul,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne',
            sub_zero, Real.Gamma_add_one hα.ne']
          dsimp only [c₂]
          field_simp [hα.ne', hG.ne']
  rw [dist_eq_norm, hsplit]
  linarith [norm_add_le (((x - t₀) ^ α / Real.Gamma (α + 1) - 1) • g x)
    (riemannLiouvilleIntegral α t₀ (fun s ↦ g s - g x) x)]

private lemma tendsto_riemannLiouvilleLpCLM_bcf {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (g : ℝ →ᵇ X) :
    Tendsto (fun α : ℝ ↦ riemannLiouvilleLpCLM X α p t₀ t₁
        (BoundedContinuousFunction.toLp p (volume.restrict (Ioo t₀ t₁)) ℝ g))
      (𝓝[>] 0) (𝓝 (BoundedContinuousFunction.toLp p (volume.restrict (Ioo t₀ t₁)) ℝ g)) := by
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  let μ := volume.restrict (Ioo t₀ t₁)
  let gLp := BoundedContinuousFunction.toLp p μ ℝ g
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let r := p.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hp0 hp
  have h_op : ∀ᶠ α in 𝓝[>] (0 : ℝ), (t₁ - t₀) ^ α / Real.Gamma (α + 1) < 2 := by
    have hc : Tendsto (fun α : ℝ ↦ (t₁ - t₀) ^ α / Real.Gamma (α + 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (continuousAt_rpow_div_gamma_add_one (sub_pos.mpr hlt)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact hc.eventually (gt_mem_nhds one_lt_two)
  have hint_lim : Tendsto
      (fun α : ℝ ↦ ∫ x, ‖riemannLiouvilleIntegral α t₀ (g : ℝ → X) x - g x‖ ^ r ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    suffices Tendsto
        (fun α : ℝ ↦ ∫ x, ‖riemannLiouvilleIntegral α t₀ (g : ℝ → X) x - g x‖ ^ r ∂μ)
        (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) by simpa using this
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (3 * ‖g‖) ^ r) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hm : AEStronglyMeasurable (riemannLiouvilleIntegral α t₀ (g : ℝ → X)) μ :=
        (memLp_riemannLiouvilleIntegral hα (Fact.out : 1 ≤ p)
          ((g.memLp_top (μ := μ)).mono_exponent (le_top : p ≤ ∞))).aestronglyMeasurable
      exact (Real.continuous_rpow_const hr_pos.le).comp_aestronglyMeasurable
        (hm.sub g.continuous.aestronglyMeasurable).norm
    · filter_upwards [self_mem_nhdsWithin, h_op] with α (hα : 0 < α) hα2
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr_pos.le
      have hpt : ‖riemannLiouvilleIntegral α t₀ (g : ℝ → X) x‖ ≤ 2 * ‖g‖ := by
        calc ‖riemannLiouvilleIntegral α t₀ (g : ℝ → X) x‖
            ≤ ‖g‖ * (x - t₀) ^ α / Real.Gamma (α + 1) :=
              norm_riemannLiouvilleIntegral_le hα hx.1.le fun s _ ↦ g.norm_coe_le_norm s
          _ ≤ ‖g‖ * ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (sub_nonneg.mpr hx.1.le) (by linarith [hx.2]) hα.le)
                (Real.Gamma_pos_of_pos (by linarith)).le) (norm_nonneg _)
          _ ≤ 2 * ‖g‖ := by nlinarith [norm_nonneg g]
      linarith [norm_sub_le (riemannLiouvilleIntegral α t₀ (g : ℝ → X) x) (g x),
        g.norm_coe_le_norm x]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_riemannLiouvilleIntegral_bcf_pt hx g)).rpow_const_nhds_zero hr_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (hint_lim.rpow_const_nhds_zero (one_div_pos.mpr hr_pos)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hg_coe : ⇑gLp =ᵐ[μ] (g : ℝ → X) := BoundedContinuousFunction.coeFn_toLp p μ ℝ g
  have hsub_ae : ⇑(riemannLiouvilleLpCLM X α p t₀ t₁ gLp - gLp) =ᵐ[μ]
      fun x ↦ riemannLiouvilleIntegral α t₀ (g : ℝ → X) x - g x :=
    (Lp.coeFn_sub _ _).trans (((coeFn_riemannLiouvilleLpCLM_of_pos hα gLp).trans
      (riemannLiouvilleIntegral_ae_eq_of_ae_eq hg_coe)).sub hg_coe)
  have hmem : MemLp (fun x ↦ riemannLiouvilleIntegral α t₀ (g : ℝ → X) x - g x) p μ :=
    (Lp.memLp (riemannLiouvilleLpCLM X α p t₀ t₁ gLp - gLp)).ae_eq hsub_ae
  rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae, hmem.eLpNorm_eq_integral_rpow_norm hp0 hp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _), one_div]

/-- Strong right-continuity at $0^+$ of the Riemann–Liouville fractional integral family on
$L^p(t_0, t_1; X)$ for $1 \le p < \infty$: $\lim_{\alpha \to 0^+} \|J_{t_0, t}^\alpha f - f\|_{L^p}
= 0$. -/
theorem tendsto_riemannLiouvilleLpCLM_nhdsWithin_zero_right {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {t₀ t₁ : ℝ} (f : Lp X p (volume.restrict (Ioo t₀ t₁))) :
    Tendsto (fun α : ℝ ↦ riemannLiouvilleLpCLM X α p t₀ t₁ f) (𝓝[>] 0) (𝓝 f) := by
  rcases le_or_gt t₁ t₀ with hle | hlt
  · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
    have heq : ∀ α : ℝ, riemannLiouvilleLpCLM X α p t₀ t₁ f = f := fun _ ↦
      Lp.ext (by simp [h0, EventuallyEq])
    simp_rw [heq]
    exact tendsto_const_nhds
  · have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
    let μ := volume.restrict (Ioo t₀ t₁)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdense : DenseRange (BoundedContinuousFunction.toLp p μ ℝ : (ℝ →ᵇ X) →L[ℝ] Lp X p μ) :=
      BoundedContinuousFunction.toLp_denseRange X μ ℝ hp
    obtain ⟨g, hg⟩ := Metric.mem_closure_range_iff.mp (hdense f) (ε / 6) (by positivity)
    let gLp := BoundedContinuousFunction.toLp p μ ℝ g
    have hfg : ‖f - gLp‖ < ε / 6 := dist_eq_norm f gLp ▸ hg
    have h_op : ∀ᶠ α in 𝓝[>] (0 : ℝ), ‖riemannLiouvilleLpCLM X α p t₀ t₁‖ ≤ 2 := by
      have hc : Tendsto (fun α : ℝ ↦ (t₁ - t₀) ^ α / Real.Gamma (α + 1)) (𝓝[>] 0) (𝓝 1) := by
        simpa using (continuousAt_rpow_div_gamma_add_one (sub_pos.mpr hlt)).tendsto.mono_left
          nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds one_lt_two)] with
        α (hα : 0 < α) h2
      exact (norm_riemannLiouvilleLpCLM_le hα hlt.le).trans h2.le
    have hg_lim := (Metric.tendsto_nhds.mp (tendsto_riemannLiouvilleLpCLM_bcf hp hlt g))
      (ε / 2) (by positivity)
    filter_upwards [h_op, hg_lim] with α hα_op hα_g
    rw [dist_eq_norm] at hα_g ⊢
    have hdecomp : riemannLiouvilleLpCLM X α p t₀ t₁ f - f =
        riemannLiouvilleLpCLM X α p t₀ t₁ (f - gLp) +
          (riemannLiouvilleLpCLM X α p t₀ t₁ gLp - gLp) + (gLp - f) := by
      rw [map_sub]; abel
    rw [hdecomp]
    have h1 : ‖riemannLiouvilleLpCLM X α p t₀ t₁ (f - gLp)‖ ≤ 2 * ‖f - gLp‖ :=
      ((riemannLiouvilleLpCLM X α p t₀ t₁).le_opNorm (f - gLp)).trans
        (mul_le_mul_of_nonneg_right hα_op (norm_nonneg _))
    linarith [norm_add_le (riemannLiouvilleLpCLM X α p t₀ t₁ (f - gLp) +
        (riemannLiouvilleLpCLM X α p t₀ t₁ gLp - gLp)) (gLp - f),
      norm_add_le (riemannLiouvilleLpCLM X α p t₀ t₁ (f - gLp))
        (riemannLiouvilleLpCLM X α p t₀ t₁ gLp - gLp),
      norm_sub_rev gLp f]

end RiemannLiouvilleSemigroup

/-- Bundled strongly continuous one-parameter semigroup ($C_0$-semigroup)
$\{J_{t_0, t}^\alpha : \alpha \ge 0\}$ on $L^p(t_0, t_1; X)$ for $1 \le p < \infty$. -/
noncomputable def riemannLiouvilleC0Semigroup
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (t₀ t₁ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (Lp X p (volume.restrict (Ioo t₀ t₁))) where
  toFun α := riemannLiouvilleLpCLM X (α : ℝ) p t₀ t₁
  map_zero' := by simp
  map_add' α β := by
    simpa only [NNReal.coe_add] using
      riemannLiouvilleLpCLM_add (X := X) (p := p) (t₀ := t₀) (t₁ := t₁) α.coe_nonneg β.coe_nonneg
  continuousAt_zero' f := by
    have hIci : Tendsto (fun α : ℝ ↦ riemannLiouvilleLpCLM X α p t₀ t₁ f) (𝓝[≥] 0) (𝓝 f) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_riemannLiouvilleLpCLM_nhdsWithin_zero_right hp f) ε hε
      refine ⟨δ, hδ_pos, fun α (hα : 0 ≤ α) hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simpa using hε
      · exact hδ hα_pos hdist
    have hcoe : Tendsto (fun α : ℝ≥0 ↦ (α : ℝ)) (𝓝 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (NNReal.continuous_coe.tendsto 0) (Eventually.of_forall fun α ↦ α.coe_nonneg)
    change Tendsto (fun α : ℝ≥0 ↦ riemannLiouvilleLpCLM X (α : ℝ) p t₀ t₁ f) (𝓝 0)
      (𝓝 (riemannLiouvilleLpCLM X ((0 : ℝ≥0) : ℝ) p t₀ t₁ f))
    simpa only [NNReal.coe_zero, riemannLiouvilleLpCLM_zero, ContinuousLinearMap.id_apply,
      Function.comp_def] using hIci.comp hcoe

@[simp, grind =]
theorem riemannLiouvilleC0Semigroup_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {t₀ t₁ : ℝ} (α : ℝ≥0) :
    riemannLiouvilleC0Semigroup X p hp t₀ t₁ α = riemannLiouvilleLpCLM X (α : ℝ) p t₀ t₁ := by
  rw [riemannLiouvilleC0Semigroup]; rfl

end Papers.arxiv_2408_10180
