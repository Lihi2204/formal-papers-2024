module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00014.PowerPrabhakarSeries
public import Papers.arxiv_2411_00014.VolterraUniqueness

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Calculus and Volterra Convolution Operators on `powCauchyPrabhakar`

Term-by-term Riemann–Liouville fractional integration, unified Riemann–Liouville and Caputo
fractional differentiation, and Volterra convolution with the incomplete Prabhakar kernel
`felKernel b c ρ x ζ t = t^{b - 1} E_{\rho, b}^{[c, x]}(i\zeta t^\rho)` on $(0, \infty)$ for
`powCauchyPrabhakar`, supporting Theorems 2.1 and 2.2 of Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`).

## Main declarations

- `Papers.«arxiv-2411.00014».riemannLiouvilleIntegral_powCauchyPrabhakar`: term-by-term
  Riemann–Liouville fractional integration on $(0, \infty)$.
- `Papers.«arxiv-2411.00014».rlDeriv_powCauchyPrabhakar`: term-by-term unified
  Riemann–Liouville fractional differentiation on $(0, \infty)$.
- `Papers.«arxiv-2411.00014».caputoDeriv_powCauchyPrabhakar`: term-by-term unified Caputo
  fractional differentiation on $(0, \infty)$.
- `Papers.«arxiv-2411.00014».felKernel_conv_powCauchyPrabhakar`: term-by-term Volterra
  convolution with `felKernel` on $(0, \infty)$.

## Source correspondence

- Equations `(2.1)`, `(2.4)`, `(2.6)`, `(2.15)`, `(2.18)`, and `(2.20)` in `Sintu_1980_=+.tex`:
  direct operator verification that the series representations of $y_r(\mu)$ and $\aleph(\mu)$
  satisfy the fractional Volterra integro-differential equations.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Term-by-Term Fractional Integration and Differentiation on $(0, \infty)$ -/

private lemma riemannLiouvilleIntegral_powCauchyPrabhakar_term {α : ℝ} (hα : 0 < α)
    {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (k s : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (fun t : ℝ ↦ «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x s
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) μ =
      «ω» ^ k * (μ : ℂ) ^ (γ + (α : ℂ) + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + (α : ℂ) + 1 + σ * (k : ℂ)) c x s
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 μ)
  let c_m : ℕ → ℂ := fun m ↦
    «ω» ^ k * Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) s m *
      ((ζ : ℂ) * Complex.I) ^ m
  let F_m : ℕ → ℝ → ℂ := fun m t ↦
    ((μ - t) ^ (α - 1) / Real.Gamma α) •
      ((c_m m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))) *
        (t : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hre_k : -1 < (γ + σ * (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ_int : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (α - 1) * t ^ (γ + σ * (k : ℂ)).re)
      (Ioo 0 μ) := by
    have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := μ) (α := (γ + σ * (k : ℂ)).re) (β := α - 1) hre_k (by linarith)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.le).mp (hb.congr fun t ht ↦ ?_)
    rw [uIoc_of_le hμ.le] at ht
    rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
  have hF_int : ∀ m : ℕ, Integrable (F_m m) ν := fun m ↦ by
    have hdom := hβ_int.const_mul
      ((‖c_m m‖ / ‖Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))‖ * μ ^ (ρ * (m : ℝ))) /
        Real.Gamma α)
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (F_m m) (Ioo 0 μ) := by
        refine (((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
          Or.inl (sub_pos.mpr ht.2).ne').div_const _).smul (continuousOn_const.mul
            ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
              fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [F_m]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
        hGα.le), norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      have hre_eq : (γ + σ * (k : ℂ) + (ρ : ℂ) * m).re =
          (γ + σ * (k : ℂ)).re + ρ * (m : ℝ) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      rw [hre_eq, Real.rpow_add ht.1]
      have hle_μ : t ^ (ρ * (m : ℝ)) ≤ μ ^ (ρ * (m : ℝ)) :=
        Real.rpow_le_rpow ht.1.le ht.2.le (by positivity)
      have hpos1 : 0 ≤ (μ - t) ^ (α - 1) / Real.Gamma α :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le
      have hpos2 : 0 ≤ t ^ (γ + σ * (k : ℂ)).re := Real.rpow_nonneg ht.1.le _
      calc ((μ - t) ^ (α - 1) / Real.Gamma α) *
              (‖c_m m‖ / ‖Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))‖ *
                (t ^ (γ + σ * (k : ℂ)).re * t ^ (ρ * (m : ℝ))))
          ≤ ((μ - t) ^ (α - 1) / Real.Gamma α) *
              (‖c_m m‖ / ‖Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))‖ *
                (t ^ (γ + σ * (k : ℂ)).re * μ ^ (ρ * (m : ℝ)))) := by gcongr
        _ = _ := by ring
  have hsum_norm : Summable fun m : ℕ ↦ ∫ t, ‖F_m m t‖ ∂ν := by
    let C_int : ℝ := ∫ t in Ioo 0 μ, ((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ (γ + σ * (k : ℂ)).re
    have hmaj : Summable fun m : ℕ ↦ (‖«ω» ^ k‖ * C_int) *
        ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) s m /
          Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))) *
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) ^ m‖ :=
      (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
        (by simp [hρ]) (γ + 1 + σ * (k : ℂ)) hc hx s
        (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hmaj
    have hcongr : ∫ t in Ioo 0 μ, ‖F_m m t‖ ≤
        (‖c_m m‖ / ‖Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))‖ *
          μ ^ (ρ * (m : ℝ))) * C_int := by
      dsimp only [F_m]
      rw [← integral_const_mul]
      have hβ_int' : IntegrableOn
          (fun t : ℝ ↦ ((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ (γ + σ * (k : ℂ)).re)
          (Ioo 0 μ) :=
        MeasureTheory.IntegrableOn.congr_fun (hβ_int.div_const (Real.Gamma α))
          (fun _ _ ↦ by ring) measurableSet_Ioo
      refine setIntegral_mono_on (hF_int m).norm (hβ_int'.const_mul _) measurableSet_Ioo
        fun t ht ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
        hGα.le), norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      have hre_eq : (γ + σ * (k : ℂ) + (ρ : ℂ) * m).re =
          (γ + σ * (k : ℂ)).re + ρ * (m : ℝ) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      rw [hre_eq, Real.rpow_add ht.1]
      have hle_μ : t ^ (ρ * (m : ℝ)) ≤ μ ^ (ρ * (m : ℝ)) :=
        Real.rpow_le_rpow ht.1.le ht.2.le (by positivity)
      have hpos1 : 0 ≤ (μ - t) ^ (α - 1) / Real.Gamma α :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le
      have hpos2 : 0 ≤ t ^ (γ + σ * (k : ℂ)).re := Real.rpow_nonneg ht.1.le _
      calc ((μ - t) ^ (α - 1) / Real.Gamma α) *
              (‖c_m m‖ / ‖Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))‖ *
                (t ^ (γ + σ * (k : ℂ)).re * t ^ (ρ * (m : ℝ))))
          ≤ ((μ - t) ^ (α - 1) / Real.Gamma α) *
              (‖c_m m‖ / ‖Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))‖ *
                (t ^ (γ + σ * (k : ℂ)).re * μ ^ (ρ * (m : ℝ)))) := by gcongr
        _ = _ := by ring
    dsimp only [ν]
    have hpow_μ : ‖(((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) ^ m‖ =
        ‖((ζ : ℂ) * Complex.I) ^ m‖ * μ ^ (ρ * (m : ℝ)) := by
      simp only [mul_pow, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hμ,
        Complex.ofReal_re, ← Real.rpow_natCast (μ ^ ρ) m, ← Real.rpow_mul hμ.le]
    refine hcongr.trans_eq ?_
    dsimp only [c_m]
    rw [norm_mul, norm_mul, norm_mul, norm_div, hpow_μ]
    ring
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hlhs : MeasureTheory.riemannLiouvilleIntegral α 0
      (fun t : ℝ ↦ «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x s
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) μ =
      ∫ t, (∑' m : ℕ, F_m m t) ∂ν := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hs := (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
      (by simp [hρ]) (γ + 1 + σ * (k : ℂ)) hc hx s
      (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))).of_norm
    rw [Complex.cauchyConvPrabhakar_def, ← hs.tsum_mul_left,
      ← (hs.mul_left _).tsum_const_smul]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F_m, c_m]
    have hpow1 : ((t : ℂ) ^ (ρ : ℂ)) ^ m = (t : ℂ) ^ ((ρ : ℂ) * m) := by
      rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero ht_ne]; congr 1; ring
    have hpow2 : (t : ℂ) ^ (γ + σ * (k : ℂ)) * (t : ℂ) ^ ((ρ : ℂ) * m) =
        (t : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m) := (Complex.cpow_add _ _ ht_ne).symm
    rw [mul_pow, hpow1, Complex.real_smul, Complex.real_smul]
    calc (((μ - t) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) *
            («ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
              (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) s m /
                Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))) *
                (((ζ : ℂ) * Complex.I) ^ m * (t : ℂ) ^ ((ρ : ℂ) * m))))
        = (((μ - t) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ) *
            ((«ω» ^ k * Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) s m *
              ((ζ : ℂ) * Complex.I) ^ m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))) *
              ((t : ℂ) ^ (γ + σ * (k : ℂ)) * (t : ℂ) ^ ((ρ : ℂ) * m))) := by ring
      _ = _ := by rw [hpow2]
  have hrhs : HasSum (fun m : ℕ ↦ ∫ t, F_m m t ∂ν)
      («ω» ^ k * (μ : ℂ) ^ (γ + (α : ℂ) + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + (α : ℂ) + 1 + σ * (k : ℂ)) c x s
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))) := by
    have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hs := ((Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
      (by simp [hρ]) (γ + (α : ℂ) + 1 + σ * (k : ℂ)) hc hx s
      (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))).of_norm.hasSum).mul_left
      («ω» ^ k * (μ : ℂ) ^ (γ + (α : ℂ) + σ * (k : ℂ)))
    rw [Complex.cauchyConvPrabhakar_def]
    refine hs.congr_fun fun m ↦ ?_
    have hre_m : -1 < (γ + σ * (k : ℂ) + (ρ : ℂ) * m).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hrl_m : ∫ t, F_m m t ∂ν =
        (c_m m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))) *
          MeasureTheory.riemannLiouvilleIntegral α 0
            (fun t : ℝ ↦ (t : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m)) μ := by
      dsimp only [F_m, ν]
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul]; ring
    rw [hrl_m, riemannLiouvilleIntegral_cpow hα hre_m hμ]
    have hG_ne : Complex.Gamma (γ + σ * (k : ℂ) + (ρ : ℂ) * m + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp at hre_m ⊢; linarith)
    have hG_eq : (ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)) =
        γ + σ * (k : ℂ) + (ρ : ℂ) * m + 1 := by ring
    have hG_eq2 : γ + σ * (k : ℂ) + (ρ : ℂ) * m + (α : ℂ) + 1 =
        (ρ : ℂ) * m + (γ + (α : ℂ) + 1 + σ * (k : ℂ)) := by ring
    have hpow1 : ((μ : ℂ) ^ (ρ : ℂ)) ^ m = (μ : ℂ) ^ ((ρ : ℂ) * m) := by
      rw [Complex.cpow_def_of_ne_zero hμ_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero hμ_ne]; congr 1; ring
    have hpow2' : (μ : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m + (α : ℂ)) =
        (μ : ℂ) ^ (γ + (α : ℂ) + σ * (k : ℂ)) * (μ : ℂ) ^ ((ρ : ℂ) * m) := by
      rw [← Complex.cpow_add _ _ hμ_ne]; congr 1; ring
    dsimp only [c_m]
    rw [hG_eq, hG_eq2, mul_pow ((ζ : ℂ) * Complex.I) ((μ : ℂ) ^ (ρ : ℂ)) m, hpow1, hpow2']
    field_simp [hG_ne]
  rw [hlhs, htsum.unique hrhs]

private lemma summable_scaled_floor_factorial {α : ℝ} {σ : ℂ} (hσ : 0 < σ.re)
    (C r : ℝ) (hr : 0 ≤ r) :
    Summable fun k : ℕ ↦ C * (r ^ k / ((Nat.floor (α + σ.re * (k : ℝ))).factorial : ℝ)) := by
  have hs := (summable_pow_div_floor_factorial (α := α) hσ r).mul_left C
  refine hs.congr fun k ↦ ?_
  rw [abs_of_nonneg hr]

private lemma summable_setIntegral_norm_Ioo {μ : ℝ} {F_k : ℕ → ℝ → ℂ} {g : ℝ → ℝ}
    {M_k : ℕ → ℝ} (hFk : ∀ k, Integrable (F_k k) (volume.restrict (Ioo 0 μ)))
    (hg : IntegrableOn g (Ioo 0 μ))
    (hle : ∀ k, ∀ t ∈ Ioo 0 μ, ‖F_k k t‖ ≤ M_k k * g t)
    (hmaj : Summable fun k ↦ M_k k * ∫ t in Ioo 0 μ, g t) :
    Summable fun k : ℕ ↦ ∫ t in Ioo 0 μ, ‖F_k k t‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hmaj
  calc ∫ t in Ioo 0 μ, ‖F_k k t‖
      ≤ ∫ t in Ioo 0 μ, M_k k * g t :=
        setIntegral_mono_on (hFk k).norm (hg.const_mul _) measurableSet_Ioo (hle k)
    _ = M_k k * ∫ t in Ioo 0 μ, g t := integral_const_mul _ _

/-- Term-by-term Riemann–Liouville fractional integration of `powCauchyPrabhakar` on
$(0, \infty)$: for $\alpha > 0$, $\mathrm{Re}(\gamma) > -1$, $\mathrm{Re}(\sigma) > 0$,
$\mathrm{Re}(c) > 0$, $\rho > 0$, $x \ge 0$, and $\mu > 0$,
$I_{0+}^\alpha(\mathrm{powCauchyPrabhakar}\;\gamma)(\mu) =
\mathrm{powCauchyPrabhakar}\;(\gamma + \alpha)(\mu)$. -/
theorem riemannLiouvilleIntegral_powCauchyPrabhakar {α : ℝ} (hα : 0 < α)
    {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (powCauchyPrabhakar γ σ c «ω» ρ x ζ) μ =
      powCauchyPrabhakar (γ + (α : ℂ)) σ c «ω» ρ x ζ μ := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 μ)
  let F_k : ℕ → ℝ → ℂ := fun k t ↦
    ((μ - t) ^ (α - 1) / Real.Gamma α) •
      («ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let R : ℝ := |ζ| * μ ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base_σ : ℝ := max 1 μ
  have hbase_σ : 1 ≤ base_σ := le_max_left _ _
  have hβ_int : IntegrableOn (fun t : ℝ ↦ ((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ γ.re)
      (Ioo 0 μ) := by
    have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := μ) (α := γ.re) (β := α - 1) hγ (by linarith)
    have hi : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (α - 1) * t ^ γ.re) (Ioo 0 μ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.le).mp (hb.congr fun t ht ↦ ?_)
    · exact MeasureTheory.IntegrableOn.congr_fun (hi.div_const (Real.Gamma α))
        (fun _ _ ↦ by ring) measurableSet_Ioo
    rw [uIoc_of_le hμ.le] at ht
    rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
  let M_k : ℕ → ℝ := fun k ↦ ‖«ω»‖ ^ k * (base_σ ^ σ.re) ^ k *
    (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)))
  have hFk_le : ∀ k : ℕ, ∀ t ∈ Ioo 0 μ,
      ‖F_k k t‖ ≤ M_k k * (((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ γ.re) := by
    intro k t ht
    dsimp only [F_k, M_k]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      hGα.le), norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hre_k : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero]
    have hpow_σ : t ^ (σ.re * (k : ℝ)) ≤ (base_σ ^ σ.re) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase_σ)]
      exact Real.rpow_le_rpow ht.1.le (ht.2.le.trans (le_max_right _ _)) (by positivity)
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le hρ.le) (abs_nonneg _)
    rw [hre_k, Real.rpow_add ht.1]
    have hpos1 : 0 ≤ (μ - t) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le
    calc ((μ - t) ^ (α - 1) / Real.Gamma α) *
            (‖«ω»‖ ^ k * (t ^ γ.re * t ^ (σ.re * (k : ℝ))) *
              ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
                (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖)
        ≤ ((μ - t) ^ (α - 1) / Real.Gamma α) *
            (‖«ω»‖ ^ k * (t ^ γ.re * (base_σ ^ σ.re) ^ k) *
              (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hbound k _ hz_norm) (norm_nonneg _)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg ht.1.le _)
                (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase_σ) _) _)))) hpos1
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_σ
            (Real.rpow_nonneg ht.1.le _)) (pow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  have hFk_int : ∀ k : ℕ, Integrable (F_k k) ν := fun k ↦ by
    refine (hβ_int.const_mul (M_k k)).mono' ?_ ?_
    · have hent : ContDiff ℝ (⊤ : ℕ∞)
          (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k) :=
        (contDiff_iff_contDiffAt.mpr fun z ↦
          (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx k z
            (mem_univ z)).contDiffAt).restrict_scalars ℝ
      have hcont : ContinuousOn (F_k k) (Ioo 0 μ) :=
        (((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
          Or.inl (sub_pos.mpr ht.2).ne').div_const _).smul
          ((continuousOn_const.mul ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
            fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1)).mul
            (hent.continuous.comp_continuousOn (continuousOn_const.mul
              ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
                fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1))))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hFk_le k t ht
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F_k k t‖ ∂ν := by
    let C_int : ℝ := ∫ t in Ioo 0 μ, ((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ γ.re
    have hC_int : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le)
        (Real.rpow_nonneg ht.1.le _)
    have hmaj : Summable fun k : ℕ ↦ M_k k * C_int := by
      refine (summable_scaled_floor_factorial (α := (γ + 1).re) hσ
        (C_int * C₀) (‖«ω»‖ * base_σ ^ σ.re * B) (by positivity)).congr fun k ↦ ?_
      dsimp only [M_k]; rw [mul_pow, mul_pow]; ring
    exact summable_setIntegral_norm_Ioo hFk_int hβ_int hFk_le hmaj
  have htsum := hasSum_integral_of_summable_integral_norm hFk_int hsum_norm
  have hlhs : MeasureTheory.riemannLiouvilleIntegral α 0 (powCauchyPrabhakar γ σ c «ω» ρ x ζ) μ =
      ∫ t, (∑' k : ℕ, F_k k t) ∂ν := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [powCauchyPrabhakar_def,
      ← (summable_powCauchyPrabhakar_term hσ hc «ω» hρ hx ζ ht.1).tsum_const_smul]
  rw [hlhs, powCauchyPrabhakar_def]
  have hsum_rhs := (summable_powCauchyPrabhakar_term hσ hc «ω» hρ hx ζ hμ (γ := γ + (α : ℂ))).hasSum
  refine htsum.unique (hsum_rhs.congr_fun fun k ↦ ?_)
  dsimp only [ν, F_k]
  rw [← MeasureTheory.riemannLiouvilleIntegral_def]
  exact riemannLiouvilleIntegral_powCauchyPrabhakar_term hα hγ hσ hc «ω» hρ hx ζ k k hμ

/-- Term-by-term unified Riemann–Liouville fractional derivative of `powCauchyPrabhakar` on
$(0, \infty)$: for $1 \le n$, $a \le n$, $\mathrm{Re}(\gamma) > -1$, $\mathrm{Re}(\sigma) > 0$,
$\mathrm{Re}(c) > 0$, $\rho > 0$, $x \ge 0$, and $\mu > 0$,
$\mathrm{rlDeriv}\;n\;a\;(\mathrm{powCauchyPrabhakar}\;\gamma)\;\mu =
\mathrm{powCauchyPrabhakar}\;(\gamma - a)\;\mu$. -/
theorem rlDeriv_powCauchyPrabhakar {n : ℕ} {a : ℝ} (hhi : a ≤ (n : ℝ))
    {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    rlDeriv n a (powCauchyPrabhakar γ σ c «ω» ρ x ζ) μ =
      powCauchyPrabhakar (γ - (a : ℂ)) σ c «ω» ρ x ζ μ := by
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [rlDeriv_of_eq, iteratedDeriv_powCauchyPrabhakar n γ hσ hc «ω» hρ hx ζ hμ,
      Complex.ofReal_natCast]
  · rw [rlDeriv_of_lt hlt, MeasureTheory.riemannLiouvilleDerivOrder_def]
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (powCauchyPrabhakar γ σ c «ω» ρ x ζ) =ᶠ[𝓝 μ]
        powCauchyPrabhakar (γ + (((n : ℝ) - a : ℝ) : ℂ)) σ c «ω» ρ x ζ := by
      filter_upwards [Ioi_mem_nhds hμ] with y hy
      exact riemannLiouvilleIntegral_powCauchyPrabhakar (sub_pos.mpr hlt) hγ hσ hc «ω» hρ hx ζ hy
    rw [hev.iteratedDeriv_eq n,
      iteratedDeriv_powCauchyPrabhakar n (γ + (((n : ℝ) - a : ℝ) : ℂ)) hσ hc «ω» hρ hx ζ hμ]
    congr 1
    push_cast
    ring

/-- Term-by-term unified Caputo fractional derivative of `powCauchyPrabhakar` on $(0, \infty)$:
for $1 \le n$, $a \le n$, $\mathrm{Re}(\gamma) > n - 1$, $\mathrm{Re}(\sigma) > 0$,
$\mathrm{Re}(c) > 0$, $\rho > 0$, $x \ge 0$, and $\mu > 0$,
$\mathrm{caputoDeriv}\;n\;a\;(\mathrm{powCauchyPrabhakar}\;\gamma)\;\mu =
\mathrm{powCauchyPrabhakar}\;(\gamma - a)\;\mu$. -/
theorem caputoDeriv_powCauchyPrabhakar {n : ℕ} {a : ℝ} (hhi : a ≤ (n : ℝ))
    {γ σ c : ℂ} (hγ : (n : ℝ) - 1 < γ.re) (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    caputoDeriv n a (powCauchyPrabhakar γ σ c «ω» ρ x ζ) μ =
      powCauchyPrabhakar (γ - (a : ℂ)) σ c «ω» ρ x ζ μ := by
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [caputoDeriv_of_eq, iteratedDeriv_powCauchyPrabhakar n γ hσ hc «ω» hρ hx ζ hμ,
      Complex.ofReal_natCast]
  · rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def]
    have heq : EqOn (iteratedDeriv n (powCauchyPrabhakar γ σ c «ω» ρ x ζ))
        (powCauchyPrabhakar (γ - (n : ℂ)) σ c «ω» ρ x ζ) (Ioo 0 μ) := fun t ht ↦
      iteratedDeriv_powCauchyPrabhakar n γ hσ hc «ω» hρ hx ζ ht.1
    have hγn : -1 < (γ - (n : ℂ)).re := by simp; linarith
    rw [MeasureTheory.riemannLiouvilleIntegral_congr heq,
      riemannLiouvilleIntegral_powCauchyPrabhakar (sub_pos.mpr hlt) hγn hσ hc «ω» hρ hx ζ hμ]
    congr 1
    push_cast
    ring

/-! ### Volterra Convolution with `felKernel` on $(0, \infty)$ -/

private lemma beta_integral_cpow_sub_one {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in (0 : ℝ)..μ, ((t : ℂ) ^ (α - 1) / Complex.Gamma α) *
        ((μ - t : ℝ) : ℂ) ^ (β - 1) / Complex.Gamma β =
      (μ : ℂ) ^ (α + β - 1) / Complex.Gamma (α + β) := by
  have hGα : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hGβ : Complex.Gamma β ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβ
  have hGαβ : Complex.Gamma (α + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpull : (∫ t in (0 : ℝ)..μ, ((t : ℂ) ^ (α - 1) / Complex.Gamma α) *
        ((μ - t : ℝ) : ℂ) ^ (β - 1) / Complex.Gamma β) =
      (Complex.Gamma α * Complex.Gamma β)⁻¹ *
        ∫ t in (0 : ℝ)..μ, (t : ℂ) ^ (α - 1) * ((μ : ℂ) - t) ^ (β - 1) := by
    rw [intervalIntegral.integral_of_le hμ.le, intervalIntegral.integral_of_le hμ.le,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [Complex.ofReal_sub]; ring
  rw [hpull, Complex.betaIntegral_scaled α β hμ]
  have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral hα hβ
  have hbeta : Complex.betaIntegral α β =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) := by
    rw [hrel, mul_div_cancel_left₀ _ hGαβ]
  rw [hbeta]
  field_simp [hGα, hGβ]

private lemma felKernel_conv_powCauchyPrabhakar_term {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    {γ σ : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (k : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
        («ω» ^ k * ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
            (((ζ : ℂ) * Complex.I) * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ))) =
      «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + b + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 μ)
  let a₁ : ℕ → ℂ := Complex.incompletePochhammerTerm c x
  let ak : ℕ → ℂ := Complex.cauchyConvPow a₁ k
  let iz : ℂ := (ζ : ℂ) * Complex.I
  let T_pair : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    «ω» ^ k * (a₁ p.1 * ak p.2 * iz ^ (p.1 + p.2)) *
      (((t : ℂ) ^ (b + (ρ : ℂ) * p.1 - 1) / Complex.Gamma (b + (ρ : ℂ) * p.1)) *
        ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * p.2) /
        Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2))
  have hre_k : -1 < (γ + σ * (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hbeta_base : IntegrableOn (fun t : ℝ ↦ t ^ (b.re - 1) * (μ - t) ^ (γ + σ * (k : ℂ)).re)
      (Ioo 0 μ) := by
    have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := μ) (α := b.re - 1) (β := (γ + σ * (k : ℂ)).re) (by linarith) hre_k
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.le).mp (hb0.congr fun t ht ↦ ?_)
    rw [uIoc_of_le hμ.le] at ht
    rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
  have hT_int : ∀ p : ℕ × ℕ, Integrable (T_pair p) ν := fun p ↦ by
    let M_p : ℝ := ‖«ω» ^ k * (a₁ p.1 * ak p.2 * iz ^ (p.1 + p.2))‖ /
      (‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
        ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖) *
      μ ^ (ρ * (p.1 : ℝ) + ρ * (p.2 : ℝ))
    refine (hbeta_base.const_mul M_p).mono' ?_ ?_
    · have hcont1 : ContinuousOn (fun t : ℝ ↦
          (t : ℂ) ^ (b + (ρ : ℂ) * p.1 - 1) / Complex.Gamma (b + (ρ : ℂ) * p.1)) (Ioo 0 μ) :=
        ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
          fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1).div_const _
      have hcont2 : ContinuousOn (fun t : ℝ ↦
          ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * p.2)) (Ioo 0 μ) :=
        (contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.comp
          (f := fun t : ℝ ↦ μ - t) (continuousOn_const.sub continuousOn_id)
          fun _ (ht : _ ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2
      have hcont : ContinuousOn (T_pair p) (Ioo 0 μ) :=
        ContinuousOn.mul continuousOn_const
          (ContinuousOn.div_const (ContinuousOn.mul hcont1 hcont2) _)
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [T_pair, M_p]
      simp only [norm_mul, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
      have hre1 : (b + (ρ : ℂ) * p.1 - 1).re = (b.re - 1) + ρ * (p.1 : ℝ) := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
          Complex.one_re]; ring
      have hre2 : (γ + σ * (k : ℂ) + (ρ : ℂ) * p.2).re =
          (γ + σ * (k : ℂ)).re + ρ * (p.2 : ℝ) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      rw [hre1, hre2, Real.rpow_add ht.1, Real.rpow_add (sub_pos.mpr ht.2),
        Real.rpow_add hμ]
      have ht1 : 0 ≤ t ^ (b.re - 1) := Real.rpow_nonneg ht.1.le _
      have ht2 : 0 ≤ (μ - t) ^ (γ + σ * (k : ℂ)).re :=
        Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      have hμ1 : 0 ≤ μ ^ (ρ * (p.1 : ℝ)) := Real.rpow_nonneg hμ.le _
      have ht2' : 0 ≤ (μ - t) ^ (ρ * (p.2 : ℝ)) :=
        Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      have h1 : t ^ (ρ * (p.1 : ℝ)) ≤ μ ^ (ρ * (p.1 : ℝ)) :=
        Real.rpow_le_rpow ht.1.le ht.2.le (by positivity)
      have h2 : (μ - t) ^ (ρ * (p.2 : ℝ)) ≤ μ ^ (ρ * (p.2 : ℝ)) :=
        Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) (by positivity)
      calc ‖«ω» ^ k‖ * (‖a₁ p.1‖ * ‖ak p.2‖ * ‖iz ^ (p.1 + p.2)‖) *
              (t ^ (b.re - 1) * t ^ (ρ * (p.1 : ℝ)) /
                ‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
                ((μ - t) ^ (γ + σ * (k : ℂ)).re * (μ - t) ^ (ρ * (p.2 : ℝ))) /
                ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖)
          ≤ ‖«ω» ^ k‖ * (‖a₁ p.1‖ * ‖ak p.2‖ * ‖iz ^ (p.1 + p.2)‖) *
              (t ^ (b.re - 1) * μ ^ (ρ * (p.1 : ℝ)) /
                ‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
                ((μ - t) ^ (γ + σ * (k : ℂ)).re * μ ^ (ρ * (p.2 : ℝ))) /
                ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖) := by gcongr
        _ = _ := by ring
  have hsum_norm : Summable fun p : ℕ × ℕ ↦ ∫ t, ‖T_pair p t‖ ∂ν := by
    let C_b : ℝ := ∫ t in Ioo 0 μ, t ^ (b.re - 1) * (μ - t) ^ (γ + σ * (k : ℂ)).re
    have hCb : 0 ≤ C_b := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    let s1 : ℕ → ℝ := fun j ↦
      ‖Complex.upperIncompletePochhammer c x j / ((j.factorial : ℂ) *
        Complex.Gamma ((ρ : ℂ) * j + b)) * (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ j‖
    let s2 : ℕ → ℝ := fun m ↦
      ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
        Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))) *
        (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ m‖
    have hs1 : Summable s1 :=
      Complex.summable_norm_upperIncompleteMittagLeffler_term (by simp [hρ]) b hc hx _
    have hs2 : Summable s2 :=
      Complex.summable_norm_cauchyConvPrabhakar_term (by simp [hρ]) (γ + 1 + σ * (k : ℂ)) hc hx k _
    have hprod : Summable fun p : ℕ × ℕ ↦ (‖«ω» ^ k‖ * C_b) * (s1 p.1 * s2 p.2) :=
      (hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) hprod
    have hpow_iz : ‖(iz * (μ : ℂ) ^ (ρ : ℂ)) ^ p.1‖ * ‖(iz * (μ : ℂ) ^ (ρ : ℂ)) ^ p.2‖ =
        ‖iz ^ (p.1 + p.2)‖ * μ ^ (ρ * (p.1 : ℝ) + ρ * (p.2 : ℝ)) := by
      simp only [mul_pow, norm_mul, norm_pow, pow_add,
        Complex.norm_cpow_eq_rpow_re_of_pos hμ, Complex.ofReal_re]
      rw [← Real.rpow_natCast (μ ^ ρ) p.1, ← Real.rpow_natCast (μ ^ ρ) p.2,
        ← Real.rpow_mul hμ.le, ← Real.rpow_mul hμ.le, Real.rpow_add hμ]
      ring
    dsimp only [ν]
    calc ∫ t in Ioo 0 μ, ‖T_pair p t‖
        ≤ ∫ t in Ioo 0 μ,
            (‖«ω» ^ k * (a₁ p.1 * ak p.2 * iz ^ (p.1 + p.2))‖ /
              (‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
                ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖) *
              μ ^ (ρ * (p.1 : ℝ) + ρ * (p.2 : ℝ))) *
              (t ^ (b.re - 1) * (μ - t) ^ (γ + σ * (k : ℂ)).re) := by
          refine setIntegral_mono_on (hT_int p).norm (hbeta_base.const_mul _) measurableSet_Ioo
            fun t ht ↦ ?_
          dsimp only [T_pair]
          simp only [norm_mul, norm_div,
            Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
            Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
          have hre1 : (b + (ρ : ℂ) * p.1 - 1).re = (b.re - 1) + ρ * (p.1 : ℝ) := by
            simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
              Complex.one_re]; ring
          have hre2 : (γ + σ * (k : ℂ) + (ρ : ℂ) * p.2).re =
              (γ + σ * (k : ℂ)).re + ρ * (p.2 : ℝ) := by
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
          rw [hre1, hre2, Real.rpow_add ht.1, Real.rpow_add (sub_pos.mpr ht.2),
            Real.rpow_add hμ]
          have ht1 : 0 ≤ t ^ (b.re - 1) := Real.rpow_nonneg ht.1.le _
          have ht2 : 0 ≤ (μ - t) ^ (γ + σ * (k : ℂ)).re :=
            Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
          have hμ1 : 0 ≤ μ ^ (ρ * (p.1 : ℝ)) := Real.rpow_nonneg hμ.le _
          have ht2' : 0 ≤ (μ - t) ^ (ρ * (p.2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
          have h1 : t ^ (ρ * (p.1 : ℝ)) ≤ μ ^ (ρ * (p.1 : ℝ)) :=
            Real.rpow_le_rpow ht.1.le ht.2.le (by positivity)
          have h2 : (μ - t) ^ (ρ * (p.2 : ℝ)) ≤ μ ^ (ρ * (p.2 : ℝ)) :=
            Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) (by positivity)
          calc ‖«ω» ^ k‖ * (‖a₁ p.1‖ * ‖ak p.2‖ * ‖iz ^ (p.1 + p.2)‖) *
                  (t ^ (b.re - 1) * t ^ (ρ * (p.1 : ℝ)) /
                    ‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
                    ((μ - t) ^ (γ + σ * (k : ℂ)).re * (μ - t) ^ (ρ * (p.2 : ℝ))) /
                    ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖)
              ≤ ‖«ω» ^ k‖ * (‖a₁ p.1‖ * ‖ak p.2‖ * ‖iz ^ (p.1 + p.2)‖) *
                  (t ^ (b.re - 1) * μ ^ (ρ * (p.1 : ℝ)) /
                    ‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
                    ((μ - t) ^ (γ + σ * (k : ℂ)).re * μ ^ (ρ * (p.2 : ℝ))) /
                    ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖) := by gcongr
            _ = _ := by ring
      _ = (‖«ω» ^ k * (a₁ p.1 * ak p.2 * iz ^ (p.1 + p.2))‖ /
            (‖Complex.Gamma (b + (ρ : ℂ) * p.1)‖ *
              ‖Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)‖) *
            μ ^ (ρ * (p.1 : ℝ) + ρ * (p.2 : ℝ))) * C_b := integral_const_mul _ _
      _ = (‖«ω» ^ k‖ * C_b) * (s1 p.1 * s2 p.2) := by
          have hs12 : s1 p.1 * s2 p.2 =
              (‖a₁ p.1‖ / ‖Complex.Gamma ((ρ : ℂ) * p.1 + b)‖) *
                (‖ak p.2‖ / ‖Complex.Gamma ((ρ : ℂ) * p.2 + (γ + 1 + σ * (k : ℂ)))‖) *
                (‖(iz * (μ : ℂ) ^ (ρ : ℂ)) ^ p.1‖ * ‖(iz * (μ : ℂ) ^ (ρ : ℂ)) ^ p.2‖) := by
            dsimp only [s1, s2, a₁, ak]
            rw [Complex.incompletePochhammerTerm_def]
            simp only [norm_mul, norm_div]
            ring
          rw [hs12, hpow_iz]
          simp only [norm_mul]
          rw [show (ρ : ℂ) * p.1 + b = b + (ρ : ℂ) * p.1 by ring,
            show (ρ : ℂ) * p.2 + (γ + 1 + σ * (k : ℂ)) =
              γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2 by ring]
          ring
  have htsum := hasSum_integral_of_summable_integral_norm hT_int hsum_norm
  have hlhs : ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
        («ω» ^ k * ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
            (((ζ : ℂ) * Complex.I) * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ))) =
      ∫ t, (∑' p : ℕ × ℕ, T_pair p t) ∂ν := by
    rw [intervalIntegral.integral_of_le hμ.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hmt_ne : ((μ - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
    have hρ_re : 0 < ((ρ : ℂ)).re := by simpa using hρ
    have hs1_t := Complex.summable_norm_upperIncompleteMittagLeffler_term hρ_re b hc hx
      (iz * (t : ℂ) ^ (ρ : ℂ))
    have hs2_t := Complex.summable_norm_cauchyConvPrabhakar_term hρ_re
      (γ + 1 + σ * (k : ℂ)) hc hx k (iz * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ))
    have hdouble := tsum_mul_tsum_of_summable_norm hs1_t hs2_t
    rw [felKernel_def, Complex.upperIncompleteMittagLeffler_def, Complex.cauchyConvPrabhakar_def,
      show (t : ℂ) ^ (b - 1) *
          (∑' m : ℕ, Complex.upperIncompletePochhammer c x m /
            ((m.factorial : ℂ) * Complex.Gamma ((ρ : ℂ) * m + b)) *
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) ^ m) *
          («ω» ^ k * ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) *
            ∑' m : ℕ, Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))) *
              (((ζ : ℂ) * Complex.I) * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m) =
        («ω» ^ k * (t : ℂ) ^ (b - 1) * ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ))) *
          ((∑' j : ℕ, Complex.upperIncompletePochhammer c x j /
            ((j.factorial : ℂ) * Complex.Gamma ((ρ : ℂ) * j + b)) *
            (iz * (t : ℂ) ^ (ρ : ℂ)) ^ j) *
            (∑' m : ℕ, Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))) *
              (iz * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m)) by dsimp only [iz]; ring,
      hdouble, ← ((hs1_t.mul_norm hs2_t).of_norm).tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [T_pair, a₁, ak, Complex.incompletePochhammerTerm_def]
    have hpow_t : ((t : ℂ) ^ (ρ : ℂ)) ^ p.1 = (t : ℂ) ^ ((ρ : ℂ) * p.1) := by
      rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero ht_ne]; congr 1; ring
    have hpow_mt : (((μ - t : ℝ) : ℂ) ^ (ρ : ℂ)) ^ p.2 =
        ((μ - t : ℝ) : ℂ) ^ ((ρ : ℂ) * p.2) := by
      rw [Complex.cpow_def_of_ne_zero hmt_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero hmt_ne]; congr 1; ring
    have hmul_t : (t : ℂ) ^ (b - 1) * (t : ℂ) ^ ((ρ : ℂ) * p.1) =
        (t : ℂ) ^ (b + (ρ : ℂ) * p.1 - 1) := by
      rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
    have hmul_mt : ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) * ((μ - t : ℝ) : ℂ) ^ ((ρ : ℂ) * p.2) =
        ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * p.2) :=
      (Complex.cpow_add _ _ hmt_ne).symm
    rw [mul_pow iz ((t : ℂ) ^ (ρ : ℂ)), mul_pow iz (((μ - t : ℝ) : ℂ) ^ (ρ : ℂ)),
      hpow_t, hpow_mt, pow_add,
      show (ρ : ℂ) * p.1 + b = b + (ρ : ℂ) * p.1 by ring,
      show (ρ : ℂ) * p.2 + (γ + 1 + σ * (k : ℂ)) =
        γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2 by ring,
      div_mul_eq_div_div]
    calc «ω» ^ k * (t : ℂ) ^ (b - 1) * ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) *
            (Complex.upperIncompletePochhammer c x p.1 / (p.1.factorial : ℂ) /
              Complex.Gamma (b + (ρ : ℂ) * p.1) * (iz ^ p.1 * (t : ℂ) ^ ((ρ : ℂ) * p.1)) *
              (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k p.2 /
                Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2) *
                (iz ^ p.2 * ((μ - t : ℝ) : ℂ) ^ ((ρ : ℂ) * p.2))))
        = «ω» ^ k * (Complex.upperIncompletePochhammer c x p.1 / (p.1.factorial : ℂ) *
            Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k p.2 *
            (iz ^ p.1 * iz ^ p.2)) *
            (((t : ℂ) ^ (b - 1) * (t : ℂ) ^ ((ρ : ℂ) * p.1)) /
              Complex.Gamma (b + (ρ : ℂ) * p.1) *
              (((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) * ((μ - t : ℝ) : ℂ) ^ ((ρ : ℂ) * p.2)) /
              Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2)) := by ring
      _ = _ := by
          simp only [Complex.incompletePochhammerTerm_def]
          rw [hmul_t, hmul_mt]
  have hterm_val : ∀ p : ℕ × ℕ, ∫ t, T_pair p t ∂ν =
      «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
        ((ak p.2 * a₁ p.1) / Complex.Gamma ((ρ : ℂ) * (p.1 + p.2 : ℕ) + (γ + b + 1 + σ * (k : ℂ))) *
          (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ (p.1 + p.2)) := fun p ↦ by
    have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have h1 : (0 : ℝ) < (b + (ρ : ℂ) * p.1).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]; positivity
    have h2 : (0 : ℝ) < (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) p.2]
    have hint_eq : ∫ t, T_pair p t ∂ν =
        «ω» ^ k * (a₁ p.1 * ak p.2 * iz ^ (p.1 + p.2)) *
          ∫ t in (0 : ℝ)..μ, ((t : ℂ) ^ (b + (ρ : ℂ) * p.1 - 1) /
            Complex.Gamma (b + (ρ : ℂ) * p.1)) *
            ((μ - t : ℝ) : ℂ) ^ ((γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2) - 1) /
            Complex.Gamma (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2) := by
      dsimp only [T_pair, ν]
      rw [intervalIntegral.integral_of_le hμ.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hexp : γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2 - 1 =
          γ + σ * (k : ℂ) + (ρ : ℂ) * p.2 := by ring
      rw [hexp]
    rw [hint_eq, beta_integral_cpow_sub_one h1 h2 hμ]
    have hG_eq : b + (ρ : ℂ) * p.1 + (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2) =
        (ρ : ℂ) * (p.1 + p.2 : ℕ) + (γ + b + 1 + σ * (k : ℂ)) := by push_cast; ring
    have hpow_eq : (μ : ℂ) ^ (b + (ρ : ℂ) * p.1 + (γ + 1 + σ * (k : ℂ) + (ρ : ℂ) * p.2) - 1) =
        (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) * ((μ : ℂ) ^ (ρ : ℂ)) ^ (p.1 + p.2) := by
      rw [Complex.cpow_def_of_ne_zero hμ_ne, Complex.cpow_def_of_ne_zero hμ_ne,
        Complex.cpow_def_of_ne_zero hμ_ne, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hpow_eq, hG_eq, mul_pow]
    ring
  have htsum' : HasSum
      (fun p : ℕ × ℕ ↦ «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
        ((ak p.2 * a₁ p.1) / Complex.Gamma ((ρ : ℂ) * (p.1 + p.2 : ℕ) + (γ + b + 1 + σ * (k : ℂ))) *
          (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ (p.1 + p.2)))
      (∫ t, ∑' p : ℕ × ℕ, T_pair p t ∂ν) := by
    convert htsum using 2
    exact (hterm_val _).symm
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun q ↦ (q.1 - q.2.1, q.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦
        Sigma.ext (Nat.sub_add_cancel (Nat.le_of_lt_succ hj))
          ((Fin.heq_ext_iff (Nat.succ_inj.mpr (Nat.sub_add_cancel (Nat.le_of_lt_succ hj)))).mpr rfl)
      right_inv := fun p ↦ by ext <;> simp }
  have hsig := (htsum'.summable.comp_injective e.injective).tsum_sigma'
    (fun _ ↦ Summable.of_finite)
  dsimp only [Function.comp_apply] at hsig
  rw [hlhs, ← htsum'.tsum_eq, ← e.tsum_eq _, hsig]
  rw [Complex.cauchyConvPrabhakar_def,
    ← ((Complex.summable_norm_cauchyConvPrabhakar_term (by simp [hρ])
      (γ + b + 1 + σ * (k : ℂ)) hc hx (k + 1) (iz * (μ : ℂ) ^ (ρ : ℂ))).of_norm).tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfin : ∑' j : Fin (n + 1),
      «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
        ((ak (e ⟨n, j⟩).2 * a₁ (e ⟨n, j⟩).1) /
          Complex.Gamma ((ρ : ℂ) * ((e ⟨n, j⟩).1 + (e ⟨n, j⟩).2 : ℕ) +
            (γ + b + 1 + σ * (k : ℂ))) *
          (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ ((e ⟨n, j⟩).1 + (e ⟨n, j⟩).2)) =
      ∑ j ∈ Finset.range (n + 1),
        «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
          ((ak j * a₁ (n - j)) /
            Complex.Gamma ((ρ : ℂ) * n + (γ + b + 1 + σ * (k : ℂ))) *
            (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ n) := by
    rw [tsum_fintype]
    have hcongr : ∑ j : Fin (n + 1),
          «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
            ((ak (e ⟨n, j⟩).2 * a₁ (e ⟨n, j⟩).1) /
              Complex.Gamma ((ρ : ℂ) * ((e ⟨n, j⟩).1 + (e ⟨n, j⟩).2 : ℕ) +
                (γ + b + 1 + σ * (k : ℂ))) *
              (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ ((e ⟨n, j⟩).1 + (e ⟨n, j⟩).2)) =
        ∑ j : Fin (n + 1),
          «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
            ((ak j.1 * a₁ (n - j.1)) /
              Complex.Gamma ((ρ : ℂ) * n + (γ + b + 1 + σ * (k : ℂ))) *
              (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ n) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_le : j.1 ≤ n := Nat.le_of_lt_succ j.2
      dsimp only [e, Equiv.coe_fn_mk]
      rw [Nat.sub_add_cancel hj_le]
    rw [hcongr]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      «ω» ^ k * (μ : ℂ) ^ (γ + b + σ * (k : ℂ)) *
        ((ak j * a₁ (n - j)) /
          Complex.Gamma ((ρ : ℂ) * n + (γ + b + 1 + σ * (k : ℂ))) *
          (iz * (μ : ℂ) ^ (ρ : ℂ)) ^ n)) (n + 1)
  rw [hfin, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, Complex.cauchyConvPow_succ]

/-- Shifted power-Prabhakar series with Cauchy convolution order $k + 1$, arising from
convolving `felKernel` with `powCauchyPrabhakar` or differentiating across the $k = 0$ pole:
$\sum_{k=0}^\infty \omega^k \mu^{\gamma + \sigma k}
E_{\rho,\, \gamma + 1 + \sigma k}^{[c; x]\star (k + 1)}(i\zeta \mu^\rho)$. -/
noncomputable def powCauchyPrabhakarSucc (γ σ c «ω» : ℂ) (ρ x ζ μ : ℝ) : ℂ :=
  ∑' k : ℕ, «ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
    Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
      (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))

/-- Definitional series expansion of `powCauchyPrabhakarSucc`. -/
lemma powCauchyPrabhakarSucc_def (γ σ c «ω» : ℂ) (ρ x ζ μ : ℝ) :
    powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ μ =
      ∑' k : ℕ, «ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := rfl

/-- Term-by-term summability of `powCauchyPrabhakarSucc` on $(0, \infty)$. -/
lemma summable_powCauchyPrabhakarSucc_term {γ σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Summable fun k : ℕ ↦
      «ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
  by_cases hω : «ω» = 0
  · subst hω
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp at hk
    simp [hk]
  · have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hs := (summable_powCauchyPrabhakar_term (γ := γ - σ) hσ hc «ω» hρ hx ζ hμ).comp_injective
      (add_left_injective 1)
    have hmul := hs.mul_left «ω»⁻¹
    refine hmul.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 : γ - σ + σ * ((k + 1 : ℕ) : ℂ) = γ + σ * (k : ℂ) := by push_cast; ring
    have h2 : γ - σ + 1 + σ * ((k + 1 : ℕ) : ℂ) = γ + 1 + σ * (k : ℂ) := by push_cast; ring
    rw [pow_succ', h1, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hω, one_mul]

/-- Value of `powCauchyPrabhakarSucc` at $\mu = 0$ when $\mathrm{Re}(\gamma) > 0$. -/
lemma powCauchyPrabhakarSucc_zero_of_re_pos {γ σ c : ℂ} (hγ : 0 < γ.re) (hσ : 0 < σ.re)
    («ω» : ℂ) (ρ x ζ : ℝ) :
    powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ 0 = 0 := by
  rw [powCauchyPrabhakarSucc_def]
  convert tsum_zero with k
  have hpos : 0 < (γ + σ * (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by simp [h] at hpos), mul_zero, zero_mul]

/-- Continuity of `powCauchyPrabhakarSucc` on $[0, T]$ when $\mathrm{Re}(\gamma) > 0$. -/
lemma continuousOn_powCauchyPrabhakarSucc_Icc {γ σ c : ℂ} (hγ : 0 < γ.re) (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ)
    {T : ℝ} (_hT : 0 ≤ T) :
    ContinuousOn (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ) (Icc 0 T) := by
  let R : ℝ := |ζ| * (max 1 T) ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1 - σ) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base : ℝ := max 1 T
  have hbase : 1 ≤ base := le_max_left _ _
  let M : ℕ → ℝ := fun k ↦
    (C₀ * B * base ^ γ.re) *
      ((‖«ω»‖ * base ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))
  refine continuousOn_tsum (u := M) (fun k ↦ ?_) ?_ (fun k μ hμ ↦ ?_)
  · have hent : ContDiff ℝ (⊤ : ℕ∞)
        (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx (k + 1) z
          (mem_univ z)).contDiffAt).restrict_scalars ℝ
    have hre_k : 0 < (γ + σ * (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
        sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact (continuousOn_const.mul
      (Complex.continuous_ofReal_cpow_const hre_k).continuousOn).mul
      (hent.continuous.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal_cpow_const (by simpa using hρ)).continuousOn))
  · have hs := (summable_pow_div_floor_factorial (α := (γ + 1).re) hσ
      (‖«ω»‖ * base ^ σ.re * B)).mul_left (C₀ * B * base ^ γ.re)
    refine hs.congr fun k ↦ ?_
    dsimp only [M]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (zero_le_one.trans hbase) _)) hB)]
  · have hcpow_norm : ‖(μ : ℂ) ^ (γ + σ * (k : ℂ))‖ ≤ base ^ γ.re * (base ^ σ.re) ^ k := by
      rcases hμ.1.eq_or_lt with rfl | hμ_pos
      · have hpos : 0 < (γ + σ * (k : ℂ)).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            mul_zero, sub_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by simp [h] at hpos), norm_zero]
        positivity
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hμ_pos]
        have hre : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
          simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            mul_zero, sub_zero]
        have hpow_σ : μ ^ (σ.re * (k : ℝ)) ≤ (base ^ σ.re) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase)]
          exact Real.rpow_le_rpow hμ_pos.le (hμ.2.trans (le_max_right _ _)) (by positivity)
        rw [hre, Real.rpow_add hμ_pos]
        exact mul_le_mul
          (Real.rpow_le_rpow hμ_pos.le (hμ.2.trans (le_max_right _ _)) hγ.le)
          hpow_σ (Real.rpow_nonneg hμ_pos.le _) (by positivity)
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rcases hμ.1.eq_or_lt with rfl | hμ_pos
      · rw [Complex.ofReal_zero, Complex.zero_cpow (by simpa using hρ.ne'), mul_zero, norm_zero]
        positivity
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          Complex.norm_cpow_eq_rpow_re_of_pos hμ_pos, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hμ_pos.le (hμ.2.trans (le_max_right _ _)) hρ.le) (abs_nonneg _)
    have hb_succ : ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖ ≤
        (C₀ * B) * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := by
      have h1 := hbound (k + 1) _ hz_norm
      have hc1 : γ + 1 - σ + σ * ((k + 1 : ℕ) : ℂ) = γ + 1 + σ * (k : ℂ) := by push_cast; ring
      have hr1 : (γ + 1 - σ).re + σ.re * ((k + 1 : ℕ) : ℝ) = (γ + 1).re + σ.re * (k : ℝ) := by
        simp only [Complex.sub_re]; push_cast; ring
      rw [hc1, hr1, pow_succ'] at h1
      calc ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖
          ≤ C₀ * (B * B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := h1
        _ = (C₀ * B) * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := by
            ring
    calc ‖«ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖
        = ‖«ω»‖ ^ k * ‖(μ : ℂ) ^ (γ + σ * (k : ℂ))‖ *
            ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖ := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖«ω»‖ ^ k * (base ^ γ.re * (base ^ σ.re) ^ k) *
            ((C₀ * B) * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcpow_norm (by positivity)) hb_succ
            (norm_nonneg _) (by positivity)
      _ = M k := by dsimp only [M]; rw [mul_pow, mul_pow]; ring

/-- Term-by-term Riemann–Liouville fractional integration of `powCauchyPrabhakarSucc` on
$(0, \infty)$. -/
lemma riemannLiouvilleIntegral_powCauchyPrabhakarSucc {α : ℝ} (hα : 0 < α)
    {γ σ c : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ) μ =
      powCauchyPrabhakarSucc (γ + (α : ℂ)) σ c «ω» ρ x ζ μ := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 μ)
  let F_k : ℕ → ℝ → ℂ := fun k t ↦
    ((μ - t) ^ (α - 1) / Real.Gamma α) •
      («ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let R : ℝ := |ζ| * μ ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1 - σ) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base_σ : ℝ := max 1 μ
  have hbase_σ : 1 ≤ base_σ := le_max_left _ _
  have hβ_int : IntegrableOn (fun t : ℝ ↦ ((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ γ.re)
      (Ioo 0 μ) := by
    have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := μ) (α := γ.re) (β := α - 1) hγ (by linarith)
    have hi : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (α - 1) * t ^ γ.re) (Ioo 0 μ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.le).mp (hb.congr fun t ht ↦ ?_)
    · exact MeasureTheory.IntegrableOn.congr_fun (hi.div_const (Real.Gamma α))
        (fun _ _ ↦ by ring) measurableSet_Ioo
    rw [uIoc_of_le hμ.le] at ht
    rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
  have hbound_succ : ∀ (k : ℕ) (z : ℂ), ‖z‖ ≤ R →
      ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1) z‖ ≤
        (C₀ * B) * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := by
    intro k z hz
    have h1 := hbound (k + 1) z hz
    have hc1 : γ + 1 - σ + σ * ((k + 1 : ℕ) : ℂ) = γ + 1 + σ * (k : ℂ) := by push_cast; ring
    have hr1 : (γ + 1 - σ).re + σ.re * ((k + 1 : ℕ) : ℝ) = (γ + 1).re + σ.re * (k : ℝ) := by
      simp only [Complex.sub_re]; push_cast; ring
    rw [hc1, hr1, pow_succ'] at h1
    calc ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1) z‖
        ≤ C₀ * (B * B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := h1
      _ = (C₀ * B) * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)) := by
          ring
  let M_k : ℕ → ℝ := fun k ↦ ‖«ω»‖ ^ k * (base_σ ^ σ.re) ^ k *
    ((C₀ * B) * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)))
  have hFk_le : ∀ k : ℕ, ∀ t ∈ Ioo 0 μ,
      ‖F_k k t‖ ≤ M_k k * (((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ γ.re) := by
    intro k t ht
    dsimp only [F_k, M_k]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      hGα.le), norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hre_k : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero]
    have hpow_σ : t ^ (σ.re * (k : ℝ)) ≤ (base_σ ^ σ.re) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase_σ)]
      exact Real.rpow_le_rpow ht.1.le (ht.2.le.trans (le_max_right _ _)) (by positivity)
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le hρ.le) (abs_nonneg _)
    rw [hre_k, Real.rpow_add ht.1]
    have hpos1 : 0 ≤ (μ - t) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le
    calc ((μ - t) ^ (α - 1) / Real.Gamma α) *
            (‖«ω»‖ ^ k * (t ^ γ.re * t ^ (σ.re * (k : ℝ))) *
              ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)
                (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖)
        ≤ ((μ - t) ^ (α - 1) / Real.Gamma α) *
            (‖«ω»‖ ^ k * (t ^ γ.re * (base_σ ^ σ.re) ^ k) *
              ((C₀ * B) * (B ^ k /
                ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hbound_succ k _ hz_norm)
            (norm_nonneg _)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg ht.1.le _)
                (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase_σ) _) _)))) hpos1
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_σ
            (Real.rpow_nonneg ht.1.le _)) (pow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  have hFk_int : ∀ k : ℕ, Integrable (F_k k) ν := fun k ↦ by
    refine (hβ_int.const_mul (M_k k)).mono' ?_ ?_
    · have hent : ContDiff ℝ (⊤ : ℕ∞)
          (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x (k + 1)) :=
        (contDiff_iff_contDiffAt.mpr fun z ↦
          (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx (k + 1) z
            (mem_univ z)).contDiffAt).restrict_scalars ℝ
      have hcont : ContinuousOn (F_k k) (Ioo 0 μ) :=
        (((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
          Or.inl (sub_pos.mpr ht.2).ne').div_const _).smul
          ((continuousOn_const.mul ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
            fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1)).mul
            (hent.continuous.comp_continuousOn (continuousOn_const.mul
              ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
                fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1))))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hFk_le k t ht
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F_k k t‖ ∂ν := by
    let C_int : ℝ := ∫ t in Ioo 0 μ, ((μ - t) ^ (α - 1) / Real.Gamma α) * t ^ γ.re
    have hC_int : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le)
        (Real.rpow_nonneg ht.1.le _)
    have hmaj : Summable fun k : ℕ ↦ M_k k * C_int := by
      refine (summable_scaled_floor_factorial (α := (γ + 1).re) hσ
        (C_int * (C₀ * B)) (‖«ω»‖ * base_σ ^ σ.re * B) (by positivity)).congr fun k ↦ ?_
      dsimp only [M_k]; rw [mul_pow, mul_pow]; ring
    exact summable_setIntegral_norm_Ioo hFk_int hβ_int hFk_le hmaj
  have htsum := hasSum_integral_of_summable_integral_norm hFk_int hsum_norm
  have hlhs : MeasureTheory.riemannLiouvilleIntegral α 0
      (powCauchyPrabhakarSucc γ σ c «ω» ρ x ζ) μ =
      ∫ t, (∑' k : ℕ, F_k k t) ∂ν := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [powCauchyPrabhakarSucc_def,
      ← (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ ht.1).tsum_const_smul]
  rw [hlhs, powCauchyPrabhakarSucc_def]
  have hsum_rhs :=
    (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ hμ (γ := γ + (α : ℂ))).hasSum
  refine htsum.unique (hsum_rhs.congr_fun fun k ↦ ?_)
  dsimp only [ν, F_k]
  rw [← MeasureTheory.riemannLiouvilleIntegral_def]
  exact riemannLiouvilleIntegral_powCauchyPrabhakar_term hα hγ hσ hc «ω» hρ hx ζ k (k + 1) hμ

/-- Term-by-term Volterra convolution of `felKernel` with `powCauchyPrabhakar` on $(0, \infty)$:
for $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) > 0$, $\mathrm{Re}(\gamma) > -1$,
$\mathrm{Re}(\sigma) > 0$, $\rho > 0$, $x \ge 0$, and $\mu > 0$,
$\int_0^\mu \mathrm{felKernel}(t)\,\mathrm{powCauchyPrabhakar}(\gamma)(\mu - t)\,dt =
\mathrm{powCauchyPrabhakarSucc}(\gamma + b)(\mu)$. -/
theorem felKernel_conv_powCauchyPrabhakar {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    {γ σ : ℂ} (hγ : -1 < γ.re) (hσ : 0 < σ.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
        powCauchyPrabhakar γ σ c «ω» ρ x ζ (μ - t) =
      powCauchyPrabhakarSucc (γ + b) σ c «ω» ρ x ζ μ := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 μ)
  let F_k : ℕ → ℝ → ℂ := fun k t ↦
    felKernel b c ρ x ζ t *
      («ω» ^ k * ((μ - t : ℝ) : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ)))
  let R : ℝ := |ζ| * μ ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base_σ : ℝ := max 1 μ
  have hbase_σ : 1 ≤ base_σ := le_max_left _ _
  have hker_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x
        (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) (Icc 0 μ) := by
    have hent : ContDiff ℝ (⊤ : ℕ∞)
        (Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        (Complex.analyticOnNhd_upperIncompleteMittagLeffler (by simp [hρ]) b hc hx z
          (mem_univ z)).contDiffAt).restrict_scalars ℝ
    exact hent.continuous.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal_cpow_const (by simpa using hρ)).continuousOn)
  obtain ⟨M_ker, hM_ker⟩ := isCompact_Icc.exists_bound_of_continuousOn hker_cont
  have hM_ker0 : 0 ≤ M_ker := (norm_nonneg _).trans (hM_ker 0 ⟨le_rfl, hμ.le⟩)
  have hbeta_int : IntegrableOn (fun t : ℝ ↦ (M_ker * t ^ (b.re - 1)) * (μ - t) ^ γ.re)
      (Ioo 0 μ) := by
    have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := μ) (α := b.re - 1) (β := γ.re) (by linarith) hγ
    have hi : IntegrableOn (fun t : ℝ ↦ t ^ (b.re - 1) * (μ - t) ^ γ.re) (Ioo 0 μ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.le).mp (hb0.congr fun t ht ↦ ?_)
    · exact MeasureTheory.IntegrableOn.congr_fun (hi.const_mul M_ker)
        (fun _ _ ↦ by ring) measurableSet_Ioo
    rw [uIoc_of_le hμ.le] at ht
    rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
  let C_k : ℕ → ℝ := fun k ↦ ‖«ω»‖ ^ k * (base_σ ^ σ.re) ^ k *
    (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)))
  have hFk_le : ∀ k : ℕ, ∀ t ∈ Ioo 0 μ,
      ‖F_k k t‖ ≤ C_k k * ((M_ker * t ^ (b.re - 1)) * (μ - t) ^ γ.re) := by
    intro k t ht
    dsimp only [F_k, C_k]
    rw [felKernel_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
    have hreb : (b - 1).re = b.re - 1 := by simp
    have hre_k : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero]
    have hpow_σ : (μ - t) ^ (σ.re * (k : ℝ)) ≤ (base_σ ^ σ.re) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase_σ)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le)
        ((sub_le_self μ ht.1.le).trans (le_max_right _ _)) (by positivity)
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2), Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (sub_le_self μ ht.1.le) hρ.le) (abs_nonneg _)
    rw [hreb, hre_k, Real.rpow_add (sub_pos.mpr ht.2)]
    calc t ^ (b.re - 1) *
            ‖Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x
              (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))‖ *
            (‖«ω»‖ ^ k * ((μ - t) ^ γ.re * (μ - t) ^ (σ.re * (k : ℝ))) *
              ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
                (((ζ : ℂ) * Complex.I) * ((μ - t : ℝ) : ℂ) ^ (ρ : ℂ))‖)
        ≤ (t ^ (b.re - 1) * M_ker) *
            (‖«ω»‖ ^ k * ((μ - t) ^ γ.re * (base_σ ^ σ.re) ^ k) *
              (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ)))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (hM_ker t ⟨ht.1.le, ht.2.le⟩) (Real.rpow_nonneg ht.1.le _))
            (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_σ
              (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
              (pow_nonneg (norm_nonneg _) _))
              (hbound k _ hz_norm) (norm_nonneg _)
              (mul_nonneg (pow_nonneg (norm_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
                  (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase_σ) _) _))))
            (mul_nonneg
              (mul_nonneg (pow_nonneg (norm_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
                  (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)))
              (norm_nonneg _))
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) hM_ker0)
      _ = _ := by ring
  have hFk_int : ∀ k : ℕ, Integrable (F_k k) ν := fun k ↦ by
    refine (hbeta_int.const_mul (C_k k)).mono' ?_ ?_
    · have hent : ContDiff ℝ (⊤ : ℕ∞)
          (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k) :=
        (contDiff_iff_contDiffAt.mpr fun z ↦
          (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx k z
            (mem_univ z)).contDiffAt).restrict_scalars ℝ
      have hker_ioo : ContinuousOn (felKernel b c ρ x ζ) (Ioo 0 μ) :=
        ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.mono
          fun _ (ht : _ ∈ Ioo 0 μ) ↦ ht.1).mul (hker_cont.mono Ioo_subset_Icc_self)
      have hcont : ContinuousOn (F_k k) (Ioo 0 μ) :=
        hker_ioo.mul ((continuousOn_const.mul
          ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.comp
            (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2)).mul
          (hent.continuous.comp_continuousOn (continuousOn_const.mul
            ((contDiffOn_ofReal_cpow_Ioi_local _).continuousOn.comp
              (continuousOn_const.sub continuousOn_id)
              fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2))))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hFk_le k t ht
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F_k k t‖ ∂ν := by
    let C_int : ℝ := ∫ t in Ioo 0 μ, (M_ker * t ^ (b.re - 1)) * (μ - t) ^ γ.re
    have hC_int : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (mul_nonneg hM_ker0 (Real.rpow_nonneg ht.1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    have hmaj : Summable fun k : ℕ ↦ C_k k * C_int := by
      refine (summable_scaled_floor_factorial (α := (γ + 1).re) hσ
        (C_int * C₀) (‖«ω»‖ * base_σ ^ σ.re * B) (by positivity)).congr fun k ↦ ?_
      dsimp only [C_k]; rw [mul_pow, mul_pow]; ring
    exact summable_setIntegral_norm_Ioo hFk_int hbeta_int hFk_le hmaj
  have htsum := hasSum_integral_of_summable_integral_norm hFk_int hsum_norm
  have hlhs : ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
        powCauchyPrabhakar γ σ c «ω» ρ x ζ (μ - t) =
      ∫ t, (∑' k : ℕ, F_k k t) ∂ν := by
    rw [intervalIntegral.integral_of_le hμ.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [powCauchyPrabhakar_def,
      ← (summable_powCauchyPrabhakar_term hσ hc «ω» hρ hx ζ (sub_pos.mpr ht.2)).tsum_mul_left]
  rw [hlhs, powCauchyPrabhakarSucc_def]
  have hsum_rhs :=
    (summable_powCauchyPrabhakarSucc_term hσ hc «ω» hρ hx ζ hμ (γ := γ + b)).hasSum
  refine htsum.unique (hsum_rhs.congr_fun fun k ↦ ?_)
  have hterm_k := felKernel_conv_powCauchyPrabhakar_term hb hc hγ hσ «ω» hρ hx ζ k hμ
  rw [intervalIntegral.integral_of_le hμ.le, integral_Ioc_eq_integral_Ioo] at hterm_k
  dsimp only [ν, F_k]
  exact hterm_k

end Papers.arxiv_2411_00014
