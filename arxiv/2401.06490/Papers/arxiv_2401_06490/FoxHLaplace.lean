module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2401_06490.FoxHTransforms

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fox $H$-Function Laplace & Inverse Laplace Transform Rules

Formalizes the Laplace transform and uniqueness-based inverse Laplace transform identities
(Eqs. (40)–(41) / `eq:LTH`, `eq:ILT`, `man-v0.tex:418-456`) for `foxHReal`, together with a
counterexample to the reversed-parameter typography printed in Eq. (41).

## Main declarations

- `Papers.arxiv_2401_06490.integrableOn_exp_neg_mul_rpow_mul_foxHReal`,
  `realLaplaceTransform_rpow_mul_foxHReal`,
  `realLaplaceTransform_rpow_mul_foxHReal_append`,
  `eqOn_of_realLaplaceTransform_foxHReal_append`, `eq41_reversed_counterexample`

## Source correspondence

- `man-v0.tex`: Section 3.3, Eq. (40) / `eq:LTH`
  (`man-v0.tex:418-436`) and Eq. (41) / `eq:ILT` (`man-v0.tex:438-456`).

## Formalization Notes

- In Eq. (41) (`eq:ILT`, `man-v0.tex:452`), the upper parameter list of $H^{m,n}_{p+1,q}$ is
  printed in reversed order $(a_p, A_p), \dots, (a_1, A_1), (\rho, \sigma)$. For $0 < n < p$
  this reverses the split between the first $n$ and remaining $p - n$ upper parameters
  (`eq41_reversed_counterexample`); the corrected forward order `aParams ++ [(ρ, σ)]` is proved in
  `realLaplaceTransform_rpow_mul_foxHReal_append` and
  `eqOn_of_realLaplaceTransform_foxHReal_append`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2401_06490

/-! ### 1. Exponential Integrability & Forward/Inverse Fox-$H$ Laplace Rules (Eqs. (40)–(41)) -/

private lemma integral_exp_neg_mul_cpow_sub_one {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-u * t) : ℂ) * (t : ℂ) ^ (z - 1)) =
      (u : ℂ) ^ (-z) * Complex.Gamma z := by
  have hG : Complex.Gamma z =
      ∫ v in Ioi (0 : ℝ), ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (z - 1) := by
    rw [Complex.Gamma_eq_integral hz]
    rfl
  have hscale := MeasureTheory.integral_Ioi_inv_smul_comp_mul_left hu
    (fun v : ℝ ↦ (v : ℂ) ^ z * ((Real.exp (-v) : ℝ) : ℂ))
  have h1 : (∫ t in Ioi (0 : ℝ), (Real.exp (-u * t) : ℂ) * (t : ℂ) ^ (z - 1)) =
      (u : ℂ) ^ (-z) *
        ∫ t in Ioi (0 : ℝ), t⁻¹ • (((u * t : ℝ) : ℂ) ^ z * ((Real.exp (-(u * t)) : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have ht0c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hpow : ((u * t : ℝ) : ℂ) ^ z = (u : ℂ) ^ z * (t : ℂ) ^ z := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu.le ht0.le]
    have huc : (u : ℂ) ^ (-z) * (u : ℂ) ^ z = 1 := by
      rw [← Complex.cpow_add _ _ hu0, neg_add_cancel, Complex.cpow_zero]
    have htc : (t⁻¹ : ℂ) * (t : ℂ) ^ z = (t : ℂ) ^ (z - 1) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht0c, add_comm, sub_eq_add_neg]
    rw [Complex.real_smul, Complex.ofReal_inv, hpow]
    calc ((Real.exp (-u * t) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)
        = (u : ℂ) ^ (-z) * (u : ℂ) ^ z * ((t⁻¹ : ℂ) * (t : ℂ) ^ z) *
            ((Real.exp (-(u * t)) : ℝ) : ℂ) := by
          rw [huc, one_mul, htc, mul_comm]; ring_nf
      _ = _ := by ring
  have h2 : (∫ v in Ioi (0 : ℝ), v⁻¹ • ((v : ℂ) ^ z * ((Real.exp (-v) : ℝ) : ℂ))) =
      Complex.Gamma z := by
    rw [hG]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    rw [Complex.real_smul, Complex.ofReal_inv, ← Complex.cpow_neg_one, ← mul_assoc]
    have hvp : (v : ℂ) ^ (-1 : ℂ) * (v : ℂ) ^ z = (v : ℂ) ^ (z - 1) := by
      rw [← Complex.cpow_add _ _ hv0, add_comm, sub_eq_add_neg]
    rw [hvp, mul_comm]
  rw [h1, hscale, h2]

private lemma integrableOn_rpow_mul_exp_neg_mul_foxH {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (p - 1)) (Ioi 0) := by
  have hGamma : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ (p - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hp
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (p - 1)) (Ioi 0) := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun v : ℝ ↦ Real.exp (-v) * v ^ (p - 1)) 0 ha).mpr
    rw [mul_zero] at h; exact h hGamma
  have hbase : IntegrableOn
      (fun t : ℝ ↦ a ^ (-(p - 1)) * (Real.exp (-(a * t)) * (a * t) ^ (p - 1))) (Ioi 0) :=
    hcomp.const_mul (a ^ (-(p - 1)))
  refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  dsimp only
  rw [Real.mul_rpow ha.le ht0.le]
  have ha_c : a ^ (-(p - 1)) * a ^ (p - 1) = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  calc a ^ (-(p - 1)) * (Real.exp (-(a * t)) * (a ^ (p - 1) * t ^ (p - 1)))
      = (a ^ (-(p - 1)) * a ^ (p - 1)) * (Real.exp (-a * t) * t ^ (p - 1)) := by ring_nf
    _ = Real.exp (-a * t) * t ^ (p - 1) := by rw [ha_c, one_mul]

/-- Exponential-weighted integrability on $(0, \infty)$ of
$t \mapsto t^{\rho - 1} H^{m,n}_{p,q}[a t^\sigma]$ whenever $\sigma c < \rho$ and
`foxHKernelGeneral` is vertically integrable at $c$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_foxHReal {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    {c ρ σ a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hρ : σ * c < ρ)
    (hvert : Complex.VerticalIntegrable (foxHKernelGeneral m n aParams bParams) c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) *
      (t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ))) (Ioi 0) := by
  let φ := foxHKernelGeneral m n aParams bParams
  let C : ℝ := (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖φ ((c : ℂ) + (y : ℂ) * I)‖
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-u * t) *
        (t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)))
      (volume.restrict (Ioi 0)) := by
    have hc := (continuousOn_foxHReal hvert).comp
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (ne_of_gt ht)))
      fun t ht ↦ mul_pos ha (Real.rpow_pos_of_pos (mem_Ioi.mp ht) σ)
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-u * t) *
        (t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ))) (Ioi 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul hc)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (C * a ^ (-c)) * (Real.exp (-u * t) * t ^ ((ρ - σ * c) - 1))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_foxH (sub_pos.mpr hρ) hu).const_mul (C * a ^ (-c))
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht0 : 0 < t := ht
  have harg : 0 < a * t ^ σ := mul_pos ha (Real.rpow_pos_of_pos ht0 σ)
  have hnorm_H : |foxHReal m n c aParams bParams (a * t ^ σ)| ≤ C * (a * t ^ σ) ^ (-c) := by
    rw [foxHReal_of_pos harg]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [C, mul_comm, mul_left_comm, mul_assoc] using
      MeasureTheory.norm_mellinInv_le c φ harg
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have hpow1 : (a * t ^ σ) ^ (-c) = a ^ (-c) * t ^ (-σ * c) := by
    rw [Real.mul_rpow ha.le (Real.rpow_pos_of_pos ht0 σ).le, ← Real.rpow_mul ht0.le, mul_neg,
      neg_mul]
  have hpow2 : t ^ (ρ - 1) * t ^ (-σ * c) = t ^ ((ρ - σ * c) - 1) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  calc Real.exp (-u * t) * (t ^ (ρ - 1) * |foxHReal m n c aParams bParams (a * t ^ σ)|)
      ≤ Real.exp (-u * t) * (t ^ (ρ - 1) * (C * (a * t ^ σ) ^ (-c))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm_H (Real.rpow_pos_of_pos ht0 _).le) (Real.exp_pos _).le
    _ = (C * a ^ (-c)) * (Real.exp (-u * t) * (t ^ (ρ - 1) * t ^ (-σ * c))) := by
        rw [hpow1]; ring
    _ = (C * a ^ (-c)) * (Real.exp (-u * t) * t ^ ((ρ - σ * c) - 1)) := by rw [hpow2]

/-- Laplace transform of a Fox $H$-function Eq. (40) (`eq:LTH`, `man-v0.tex:419`):
$$\mathcal{L}\bigl[t^{\rho - 1} H^{m,n}_{p,q}\bigl[a t^\sigma \big| \vec{a}; \vec{b}\bigr]\bigr](u)
= u^{-\rho} H^{m,n+1}_{p+1,q}\bigl[a u^{-\sigma} \big| (1-\rho, \sigma), \vec{a}; \vec{b}\bigr]$$
for $u > 0$, $a > 0$, $\sigma \in \mathbb{R}$, real parameters $a_j, b_j$, vertical integrability at
$c$, and $\sigma c < \rho$. -/
theorem realLaplaceTransform_rpow_mul_foxHReal {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    {c ρ σ a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hρ : σ * c < ρ)
    (ha_re : ∀ p ∈ aParams, p.1.im = 0) (hb_re : ∀ p ∈ bParams, p.1.im = 0)
    (hvert : Complex.VerticalIntegrable (foxHKernelGeneral m n aParams bParams) c) :
    LaplaceTransform.realLaplaceTransform
      (fun t : ℝ ↦ t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)) u =
      u ^ (-ρ) * foxHReal m (n + 1) c ((1 - (ρ : ℂ), σ) :: aParams) bParams (a * u ^ (-σ)) := by
  let φ := foxHKernelGeneral m n aParams bParams
  let μ₁ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ₂ : Measure ℝ := volume
  let F : ℝ × ℝ → ℂ := fun q ↦
    ((Real.exp (-u * q.1) * q.1 ^ (ρ - 1) : ℝ) : ℂ) *
      (((a * q.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (q.2 : ℂ) * I)) *
        φ ((c : ℂ) + (q.2 : ℂ) * I))
  let F₀ : ℝ × ℝ → ℂ := fun q ↦
    ((Real.exp (-u * q.1) * q.1 ^ (ρ - 1) : ℝ) : ℂ) *
      (Complex.exp (-((c : ℂ) + (q.2 : ℂ) * I) * ((Real.log (a * q.1 ^ σ) : ℝ) : ℂ)) *
        φ ((c : ℂ) + (q.2 : ℂ) * I))
  have hF₀_meas : AEStronglyMeasurable F₀ (μ₁.prod μ₂) := by
    have h1 : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ ((Real.exp (-u * q.1) * q.1 ^ (ρ - 1) : ℝ) : ℂ)) (μ₁.prod μ₂) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul measurable_fst).exp.mul
          (measurable_fst.pow_const _))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦
          Complex.exp (-((c : ℂ) + (q.2 : ℂ) * I) * ((Real.log (a * q.1 ^ σ) : ℝ) : ℂ)))
        (μ₁.prod μ₂) := by
      refine Measurable.aestronglyMeasurable ?_
      have hs : Measurable (fun q : ℝ × ℝ ↦ -((c : ℂ) + (q.2 : ℂ) * I)) :=
        (measurable_const.add
          ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const)).neg
      have hlog : Measurable (fun q : ℝ × ℝ ↦ ((Real.log (a * q.1 ^ σ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp (measurable_const.mul (measurable_fst.pow_const σ)))
      exact (hs.mul hlog).cexp
    have h3 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ φ ((c : ℂ) + (q.2 : ℂ) * I))
        (μ₁.prod μ₂) :=
      hvert.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact h1.mul (h2.mul h3)
  have hF_meas : AEStronglyMeasurable F (μ₁.prod μ₂) := by
    refine hF₀_meas.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with q hq1
    have harg : 0 < a * q.1 ^ σ := mul_pos ha (Real.rpow_pos_of_pos hq1 σ)
    dsimp only [F, F₀]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr harg.ne'),
      ← Complex.ofReal_log harg.le, mul_comm (Complex.ofReal (Real.log (a * q.1 ^ σ)))]
  have hF_norm : ∀ q : ℝ × ℝ, 0 < q.1 →
      ‖F q‖ = (a ^ (-c) * (Real.exp (-u * q.1) * q.1 ^ ((ρ - σ * c) - 1))) *
        ‖φ ((c : ℂ) + (q.2 : ℂ) * I)‖ := by
    intro q hq1
    have harg : 0 < a * q.1 ^ σ := mul_pos ha (Real.rpow_pos_of_pos hq1 σ)
    have hpow_n : ‖((a * q.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (q.2 : ℂ) * I))‖ =
        a ^ (-c) * q.1 ^ (-σ * c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos harg]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [Real.mul_rpow ha.le (Real.rpow_pos_of_pos hq1 σ).le, ← Real.rpow_mul hq1.le,
        mul_neg, neg_mul]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hq1.le _)), hpow_n]
    have hq_pow : q.1 ^ (ρ - 1) * q.1 ^ (-σ * c) = q.1 ^ ((ρ - σ * c) - 1) := by
      rw [← Real.rpow_add hq1]; congr 1; ring
    calc Real.exp (-u * q.1) * q.1 ^ (ρ - 1) * (a ^ (-c) * q.1 ^ (-σ * c) *
            ‖φ ((c : ℂ) + (q.2 : ℂ) * I)‖)
        = a ^ (-c) * (Real.exp (-u * q.1) * (q.1 ^ (ρ - 1) * q.1 ^ (-σ * c))) *
          ‖φ ((c : ℂ) + (q.2 : ℂ) * I)‖ := by ring
      _ = _ := by rw [hq_pow]
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have harg : 0 < a * t ^ σ := mul_pos ha (Real.rpow_pos_of_pos ht σ)
      have hbd : Integrable (fun y : ℝ ↦
          (a ^ (-c) * (Real.exp (-u * t) * t ^ ((ρ - σ * c) - 1))) *
            ‖φ ((c : ℂ) + (y : ℂ) * I)‖) μ₂ :=
        hvert.norm.const_mul _
      have hslice_m : AEStronglyMeasurable (fun y : ℝ ↦ F (t, y)) μ₂ := by
        have h1 : AEStronglyMeasurable (fun y : ℝ ↦
            Complex.exp (-((c : ℂ) + (y : ℂ) * I) * ((Real.log (a * t ^ σ) : ℝ) : ℂ))) μ₂ :=
          (Complex.continuous_exp.comp
            (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg).mul
              continuous_const)).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun y : ℝ ↦
            ((Real.exp (-u * t) * t ^ (ρ - 1) : ℝ) : ℂ) *
              (Complex.exp (-((c : ℂ) + (y : ℂ) * I) * ((Real.log (a * t ^ σ) : ℝ) : ℂ)) *
                φ ((c : ℂ) + (y : ℂ) * I))) μ₂ :=
          (h1.mul hvert.aestronglyMeasurable).const_mul _
        refine h2.congr (.of_forall fun y ↦ ?_)
        dsimp only [F]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr harg.ne'),
          ← Complex.ofReal_log harg.le, mul_comm (Complex.ofReal (Real.log (a * t ^ σ)))]
      exact hbd.mono' hslice_m (Eventually.of_forall fun y ↦ (hF_norm (t, y) ht).le)
    · have hbase : IntegrableOn (fun t : ℝ ↦
          (a ^ (-c) * ∫ y : ℝ, ‖φ ((c : ℂ) + (y : ℂ) * I)‖) *
            (Real.exp (-u * t) * t ^ ((ρ - σ * c) - 1))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_foxH (sub_pos.mpr hρ) hu).const_mul _
      refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht0 : 0 < t := ht
      have heq_y : (fun y : ℝ ↦ ‖F (t, y)‖) = fun y : ℝ ↦
          (a ^ (-c) * (Real.exp (-u * t) * t ^ ((ρ - σ * c) - 1))) *
            ‖φ ((c : ℂ) + (y : ℂ) * I)‖ := funext fun y ↦ hF_norm (t, y) ht0
      rw [heq_y, integral_const_mul]
      ring
  have hL_real : (LaplaceTransform.realLaplaceTransform
      (fun t : ℝ ↦ t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)) u : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ q in Ioi (0 : ℝ), ∫ y : ℝ, F (q, y) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ((Real.exp (-u * t) * (t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)) : ℝ) : ℂ) =
          ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ y : ℝ, F (t, y) := by
      intro t ht
      have harg : 0 < a * t ^ σ := mul_pos ha (Real.rpow_pos_of_pos ht σ)
      have hm := ofReal_foxHReal_eq_mellinInv (m := m) (n := n) (c := c) ha_re hb_re harg
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc, hm, mellinInv, one_div,
        Complex.real_smul, Complex.ofReal_inv,
        ← mul_assoc _ (((2 * Real.pi : ℝ) : ℂ)⁻¹),
        mul_comm ((Real.exp (-u * t) : ℂ) * ((t ^ (ρ - 1) : ℝ) : ℂ)) _,
        mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [F, φ]
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, mul_assoc]
    rw [LaplaceTransform.realLaplaceTransform_def]
    have hofReal :
        ((∫ t in Ioi (0 : ℝ), Real.exp (-u * t) *
          (t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)) : ℝ) : ℂ) =
          ∫ t in Ioi (0 : ℝ),
            ((Real.exp (-u * t) *
              (t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hofReal, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hinner
  have hFub : (∫ t in Ioi (0 : ℝ), ∫ y : ℝ, F (t, y)) = ∫ y : ℝ, ∫ t in Ioi (0 : ℝ), F (t, y) := by
    change (∫ t : ℝ, ∫ y : ℝ, F (t, y) ∂μ₂ ∂μ₁) = ∫ y : ℝ, ∫ t : ℝ, F (t, y) ∂μ₁ ∂μ₂
    rw [← MeasureTheory.integral_prod F hF_int, MeasureTheory.integral_prod_symm F hF_int]
  have hrhs_slice : ∀ y : ℝ, (∫ t in Ioi (0 : ℝ), F (t, y)) =
      ((u ^ (-ρ) : ℝ) : ℂ) * ((a * u ^ (-σ) : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) *
        foxHKernelGeneral m (n + 1) ((1 - (ρ : ℂ), σ) :: aParams) bParams
          ((c : ℂ) + (y : ℂ) * I) := by
    intro y
    let s : ℂ := (c : ℂ) + (y : ℂ) * I
    let z : ℂ := (ρ : ℂ) - (σ : ℂ) * s
    have hz : 0 < z.re := by
      dsimp [z, s]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hcongr : (∫ t in Ioi (0 : ℝ), F (t, y)) =
        (φ s * (a : ℂ) ^ (-s)) *
          ∫ t in Ioi (0 : ℝ), ((Real.exp (-u * t) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hpow1 : ((a * t ^ σ : ℝ) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (t : ℂ) ^ (-(σ : ℂ) * s) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le
          (Real.rpow_pos_of_pos ht0 σ).le, ← Complex.cpow_mul_ofReal_nonneg ht0.le]
        congr 2; ring
      have hpow2 : ((t ^ (ρ - 1) : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) * s) = (t : ℂ) ^ (z - 1) := by
        rw [Complex.ofReal_cpow ht0.le, ← Complex.cpow_add _ _ htc]
        congr 1; push_cast [z]; ring
      dsimp only [F]
      rw [Complex.ofReal_mul, hpow1]
      calc ((Real.exp (-u * t) : ℝ) : ℂ) * ((t ^ (ρ - 1) : ℝ) : ℂ) *
            ((a : ℂ) ^ (-s) * (t : ℂ) ^ (-(σ : ℂ) * s) * φ s)
          = φ s * (a : ℂ) ^ (-s) * (((Real.exp (-u * t) : ℝ) : ℂ) *
              (((t ^ (ρ - 1) : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) * s))) := by ring
        _ = _ := by rw [hpow2]
    rw [hcongr, integral_exp_neg_mul_cpow_sub_one hu hz]
    have hpow_u : ((u ^ (-ρ) : ℝ) : ℂ) * ((a * u ^ (-σ) : ℝ) : ℂ) ^ (-s) =
        (a : ℂ) ^ (-s) * (u : ℂ) ^ (-z) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (Real.rpow_pos_of_pos hu _).le,
        ← Complex.cpow_mul_ofReal_nonneg hu.le, Complex.ofReal_cpow hu.le,
        mul_left_comm ((u : ℂ) ^ _), ← Complex.cpow_add _ _ hu0]
      congr 1; push_cast [z]; ring
    have hker : foxHKernelGeneral m (n + 1) ((1 - (ρ : ℂ), σ) :: aParams) bParams s =
        Complex.Gamma z * φ s := by
      simp only [foxHKernelGeneral_apply, List.take_succ_cons, List.drop_succ_cons,
        List.map_cons, List.prod_cons, φ]
      have hgz : Complex.Gamma (1 - (1 - (ρ : ℂ)) - (σ : ℂ) * s) = Complex.Gamma z := by
        congr 1; dsimp [z]; ring
      rw [hgz]
      ring
    rw [hker]
    calc (φ s * (a : ℂ) ^ (-s)) * ((u : ℂ) ^ (-z) * Complex.Gamma z)
        = ((a : ℂ) ^ (-s) * (u : ℂ) ^ (-z)) * (Complex.Gamma z * φ s) := by ring
      _ = ((u ^ (-ρ) : ℝ) : ℂ) * ((a * u ^ (-σ) : ℝ) : ℂ) ^ (-s) *
            (Complex.Gamma z * φ s) := by rw [← hpow_u]
  have hre_main :
      (LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (ρ - 1) * foxHReal m n c aParams bParams (a * t ^ σ)) u : ℂ) =
        ((u ^ (-ρ) : ℝ) : ℂ) *
          mellinInv c (foxHKernelGeneral m (n + 1) ((1 - (ρ : ℂ), σ) :: aParams) bParams)
            (a * u ^ (-σ)) := by
    rw [hL_real, hFub]
    simp_rw [hrhs_slice, mul_assoc]
    rw [integral_const_mul, mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp_rw [smul_eq_mul]
    ring
  have heq_re := congrArg Complex.re hre_main
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at heq_re
  rw [heq_re, foxHReal_of_pos (mul_pos ha (Real.rpow_pos_of_pos hu _))]

private lemma verticalIntegrable_foxHKernelGeneral_inv_swap {m n : ℕ}
    {aParams bParams : List (ℂ × ℝ)} {c : ℝ}
    (hvert : Complex.VerticalIntegrable (foxHKernelGeneral m n aParams bParams) c) :
    Complex.VerticalIntegrable
      (foxHKernelGeneral n m (bParams.map fun p : ℂ × ℝ ↦ (1 - p.1, p.2))
        (aParams.map fun p : ℂ × ℝ ↦ (1 - p.1, p.2))) (-c) := by
  have hker_neg : ∀ y : ℝ,
      foxHKernelGeneral n m (bParams.map fun p : ℂ × ℝ ↦ (1 - p.1, p.2))
        (aParams.map fun p : ℂ × ℝ ↦ (1 - p.1, p.2)) (((-c : ℝ) : ℂ) + (y : ℂ) * I) =
      foxHKernelGeneral m n aParams bParams ((c : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    intro y
    have hs : (c : ℂ) + ((-y : ℝ) : ℂ) * I = -(((-c : ℝ) : ℂ) + (y : ℂ) * I) := by
      push_cast; ring
    rw [hs, foxHKernelGeneral_inv_swap]
  exact hvert.comp_neg.congr (.of_forall fun y ↦ (hker_neg y).symm)

/-- Inverse-argument forward Laplace identity corresponding to Eq. (41) (`eq:ILT`,
`man-v0.tex:438-456`) with corrected forward upper parameter order `aParams ++ [(ρ, σ)]`
for $n \le |aParams|$, $0 < \rho + \sigma c$, $a > 0$, $\sigma \in \mathbb{R}$, $u > 0$:
$$\mathcal{L}\bigl[t^{\rho - 1} H^{m,n}_{p+1,q}\bigl[a t^{-\sigma} \big|
\vec{a}, (\rho, \sigma); \vec{b}\bigr]\bigr](u) =
u^{-\rho} H^{m,n}_{p,q}\bigl[a u^\sigma \big| \vec{a}; \vec{b}\bigr].$$ -/
theorem realLaplaceTransform_rpow_mul_foxHReal_append {m n : ℕ}
    {aParams bParams : List (ℂ × ℝ)} {c ρ σ a u : ℝ} (hn : n ≤ aParams.length)
    (ha : 0 < a) (hu : 0 < u) (hρ : 0 < ρ + σ * c)
    (ha_re : ∀ p ∈ aParams, p.1.im = 0) (hb_re : ∀ p ∈ bParams, p.1.im = 0)
    (hvert : Complex.VerticalIntegrable
      (foxHKernelGeneral m n (aParams ++ [((ρ : ℂ), σ)]) bParams) c) :
    LaplaceTransform.realLaplaceTransform
      (fun t : ℝ ↦ t ^ (ρ - 1) *
        foxHReal m n c (aParams ++ [((ρ : ℂ), σ)]) bParams (a * t ^ (-σ))) u =
      u ^ (-ρ) * foxHReal m n c aParams bParams (a * u ^ σ) := by
  let aSw := bParams.map fun p : ℂ × ℝ ↦ (1 - p.1, p.2)
  let bSw := (aParams ++ [((ρ : ℂ), σ)]).map fun p : ℂ × ℝ ↦ (1 - p.1, p.2)
  have hcongr_in : LaplaceTransform.realLaplaceTransform
      (fun t : ℝ ↦ t ^ (ρ - 1) *
        foxHReal m n c (aParams ++ [((ρ : ℂ), σ)]) bParams (a * t ^ (-σ))) u =
      LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (ρ - 1) * foxHReal n m (-c) aSw bSw (a⁻¹ * t ^ σ)) u := by
    simp only [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have harg_pos : 0 < a⁻¹ * t ^ σ := mul_pos (inv_pos.mpr ha) (Real.rpow_pos_of_pos ht0 σ)
    have hinv_arg : a * t ^ (-σ) = (a⁻¹ * t ^ σ)⁻¹ := by
      rw [mul_inv, inv_inv, Real.rpow_neg ht0.le]
    rw [hinv_arg, foxHReal_inv m n c (aParams ++ [((ρ : ℂ), σ)]) bParams harg_pos]
  have haSw_re : ∀ p ∈ aSw, p.1.im = 0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    simp [hb_re q hq]
  have hbSw_re : ∀ p ∈ bSw, p.1.im = 0 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_append.mp hq with hq1 | hq2
    · simp [ha_re q hq1]
    · simp only [List.mem_singleton] at hq2
      subst hq2; simp
  have hvert_sw : Complex.VerticalIntegrable (foxHKernelGeneral n m aSw bSw) (-c) :=
    verticalIntegrable_foxHKernelGeneral_inv_swap hvert
  have hlt := realLaplaceTransform_rpow_mul_foxHReal (inv_pos.mpr ha) hu
    (by linarith : σ * (-c) < ρ) haSw_re hbSw_re hvert_sw
  rw [hcongr_in, hlt]
  congr 1
  have hker_cancel : ∀ y : ℝ,
      foxHKernelGeneral n (m + 1) ((1 - (ρ : ℂ), σ) :: aSw) bSw
        (((-c : ℝ) : ℂ) + (y : ℂ) * I) =
      foxHKernelGeneral n m aSw (aParams.map fun p ↦ (1 - p.1, p.2))
        (((-c : ℝ) : ℂ) + (y : ℂ) * I) := by
    intro y
    set s' : ℂ := ((-c : ℝ) : ℂ) + (y : ℂ) * I
    have hzre : 0 < ((ρ : ℂ) - (σ : ℂ) * s').re := by
      simp only [s', Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith
    have hGne : Complex.Gamma ((ρ : ℂ) - (σ : ℂ) * s') ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hzre
    have hdrop : bSw.drop n =
        (aParams.drop n).map (fun p ↦ (1 - p.1, p.2)) ++ [(1 - (ρ : ℂ), σ)] := by
      dsimp only [bSw]
      rw [← List.map_drop, List.drop_append_of_le_length hn, List.map_append]
      rfl
    have htake : bSw.take n = (aParams.take n).map (fun p ↦ (1 - p.1, p.2)) := by
      dsimp only [bSw]
      rw [← List.map_take, List.take_append_of_le_length hn]
    have htake_a : ((1 - (ρ : ℂ), σ) :: aSw).take (m + 1) =
        (1 - (ρ : ℂ), σ) :: aSw.take m := rfl
    have hdrop_a : ((1 - (ρ : ℂ), σ) :: aSw).drop (m + 1) = aSw.drop m := rfl
    have hlist_take : (aParams.map fun p ↦ (1 - p.1, p.2)).take n =
        (aParams.take n).map fun p ↦ (1 - p.1, p.2) := by rw [← List.map_take]
    have hlist_drop : (aParams.map fun p ↦ (1 - p.1, p.2)).drop n =
        (aParams.drop n).map fun p ↦ (1 - p.1, p.2) := by rw [← List.map_drop]
    rw [foxHKernelGeneral_apply, foxHKernelGeneral_apply, htake_a, hdrop_a, htake, hdrop,
      hlist_take, hlist_drop]
    simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil,
      List.prod_nil, mul_one]
    have hGeq : Complex.Gamma (1 - (1 - (ρ : ℂ)) - (σ : ℂ) * s') =
        Complex.Gamma (-(s' * (σ : ℂ)) + (ρ : ℂ)) := by congr 1; ring
    have hmc : ((aParams.take n).map fun p ↦ (1 - p.1, p.2)).map
        (fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s')) =
        ((aParams.take n).map fun p ↦ (1 - p.1, p.2)).map
        (fun p ↦ Complex.Gamma (s' * (p.2 : ℂ) + p.1)) :=
      List.map_congr_left fun p _ ↦ congrArg Complex.Gamma (by ring)
    have hGne2 : Complex.Gamma (-(s' * (σ : ℂ)) + (ρ : ℂ)) ≠ 0 := by
      simpa only [show -(s' * (σ : ℂ)) + (ρ : ℂ) = (ρ : ℂ) - (σ : ℂ) * s' by ring] using hGne
    rw [hGeq, hmc]
    field_simp [hGne2]
  rw [foxHReal_congr_kernel hker_cancel (a⁻¹ * u ^ (-σ))]
  have harg_inv : a⁻¹ * u ^ (-σ) = (a * u ^ σ)⁻¹ := by
    rw [Real.rpow_neg hu.le, mul_inv]
  rw [harg_inv, foxHReal_inv n m (-c) aSw (aParams.map fun p ↦ (1 - p.1, p.2))
    (mul_pos ha (Real.rpow_pos_of_pos hu σ))]
  have ha_id : (aParams.map fun p ↦ (1 - p.1, p.2)).map (fun p ↦ (1 - p.1, p.2)) = aParams := by
    rw [List.map_map]
    convert List.map_id aParams using 2 with p
    ext <;> simp
  have hb_id : aSw.map (fun p ↦ (1 - p.1, p.2)) = bParams := by
    dsimp [aSw]
    rw [List.map_map]
    convert List.map_id bParams using 2 with p
    ext <;> simp
  rw [neg_neg, ha_id, hb_id]

/-- Uniqueness-based inverse Laplace transform Eq. (41) (`eq:ILT`, `man-v0.tex:438-456`):
any continuous $f : \mathbb{R} \to \mathbb{R}$ on $(0, \infty)$ with exponential integrability at
abscissa $u_0 > 0$ whose Laplace transform matches $u^{-\rho} H^{m,n}_{p,q}[a u^\sigma]$ for
all $u \ge u_0$ coincides with
$t \mapsto t^{\rho - 1} H^{m,n}_{p+1,q}[a t^{-\sigma} \mid \vec{a}, (\rho, \sigma); \vec{b}]$
on $(0, \infty)$. -/
theorem eqOn_of_realLaplaceTransform_foxHReal_append {m n : ℕ}
    {aParams bParams : List (ℂ × ℝ)} {c ρ σ a u₀ : ℝ} {f : ℝ → ℝ}
    (hn : n ≤ aParams.length) (ha : 0 < a) (hu₀ : 0 < u₀)
    (hρ : 0 < ρ + σ * c) (ha_re : ∀ p ∈ aParams, p.1.im = 0)
    (hb_re : ∀ p ∈ bParams, p.1.im = 0)
    (hvert : Complex.VerticalIntegrable
      (foxHKernelGeneral m n (aParams ++ [((ρ : ℂ), σ)]) bParams) c)
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u₀ * t)) * f t) (Ioi 0))
    (hlap : ∀ u : ℝ, u₀ ≤ u →
      LaplaceTransform.realLaplaceTransform f u =
        u ^ (-ρ) * foxHReal m n c aParams bParams (a * u ^ σ)) :
    EqOn f (fun t : ℝ ↦ t ^ (ρ - 1) *
      foxHReal m n c (aParams ++ [((ρ : ℂ), σ)]) bParams (a * t ^ (-σ))) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦
    t ^ (ρ - 1) * foxHReal m n c (aParams ++ [((ρ : ℂ), σ)]) bParams (a * t ^ (-σ))
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have hfox : ContinuousOn (fun t : ℝ ↦
        foxHReal m n c (aParams ++ [((ρ : ℂ), σ)]) bParams (a * t ^ (-σ))) (Ioi 0) :=
      (continuousOn_foxHReal hvert).comp
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (ne_of_gt ht)))
        fun t ht ↦ mul_pos ha (Real.rpow_pos_of_pos ht (-σ))
    exact (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul hfox
  have hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u₀ * t)) * g t) (Ioi 0) := by
    have hvert_sw := verticalIntegrable_foxHKernelGeneral_inv_swap hvert
    have hint_sw := integrableOn_exp_neg_mul_rpow_mul_foxHReal (inv_pos.mpr ha) hu₀
      (by linarith : σ * (-c) < ρ) hvert_sw
    refine hint_sw.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have harg_pos : 0 < a⁻¹ * t ^ σ := mul_pos (inv_pos.mpr ha) (Real.rpow_pos_of_pos ht0 σ)
    have hinv_arg : a * t ^ (-σ) = (a⁻¹ * t ^ σ)⁻¹ := by
      rw [Real.rpow_neg ht0.le, mul_inv, inv_inv]
    dsimp only [g]
    rw [hinv_arg, foxHReal_inv m n c (aParams ++ [((ρ : ℂ), σ)]) bParams harg_pos, neg_mul]
  refine _root_.eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int
    fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le hu₀ hs
  have hL_f : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t) =
      LaplaceTransform.realLaplaceTransform f s := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  have hL_g : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) =
      LaplaceTransform.realLaplaceTransform g s := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  rw [hL_f, hL_g, hlap s hs,
    realLaplaceTransform_rpow_mul_foxHReal_append hn ha hs_pos hρ ha_re hb_re hvert]

/-- Counterexample showing the reversed-parameter typography of Eq. (41) (`eq:ILT`,
`man-v0.tex:452`) — printing `(a_p, A_p), ..., (a_1, A_1), (ρ, σ)` instead of
`(a_1, A_1), ..., (a_p, A_p), (ρ, σ)` — is false for `m = 1, n = 1, p = 2, q = 1`:
with `aParams = [(1/4, 1/2), (1/2, 1/2)]`, `bParams = [(0, 2)]`, `ρ = 1, σ = 1, a = 1, c = 1/2`,
the Mellin value at `s = 1/2` differs by `Γ(1/4) Γ(3/4) / Γ(1/2)^2 = √2 ≠ 1`. -/
theorem eq41_reversed_counterexample :
    let aParams : List (ℂ × ℝ) := [(((1 / 4 : ℝ) : ℂ), 1 / 2), (((1 / 2 : ℝ) : ℂ), 1 / 2)]
    let bParams : List (ℂ × ℝ) := [(0, 2)]
    let fRev : ℝ → ℝ :=
      fun t ↦ foxHReal 1 1 (1 / 2) (aParams.reverse ++ [(1, 1)]) bParams t⁻¹
    ¬ (∀ u : ℝ, 0 < u →
        LaplaceTransform.realLaplaceTransform fRev u =
          u⁻¹ * foxHReal 1 1 (1 / 2) aParams bParams u) := by
  intro aParams bParams fRev hEq
  have ha_re : ∀ p ∈ aParams, p.1.im = 0 := by
    intro p hp
    simp only [aParams, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  have harev_re : ∀ p ∈ aParams.reverse, p.1.im = 0 := fun p hp ↦
    ha_re p (List.mem_reverse.mp hp)
  have hb_re : ∀ p ∈ bParams, p.1.im = 0 := by
    intro p hp
    simp only [bParams, List.mem_singleton] at hp
    subst hp; simp
  have hv_fwd : FoxHStripValid 1 1 aParams bParams 0 1 := by
    rw [foxHStripValid_iff]
    refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [aParams, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num
    · intro p hp
      simp only [bParams, List.mem_singleton] at hp
      subst hp; norm_num
    · intro p hp σ hσ
      simp only [bParams, List.take_succ_cons, List.take_zero, List.mem_singleton] at hp
      subst hp; simpa using mul_pos two_pos hσ
    · intro p hp σ hσ
      simp only [aParams, List.take_succ_cons, List.take_zero, List.mem_singleton] at hp
      subst hp; norm_num; linarith
  have hv_rev : FoxHStripValid 1 1 aParams.reverse bParams 0 1 := by
    rw [foxHStripValid_iff]
    refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
    · intro p hp; exact (foxHStripValid_iff _ _ _ _ _ _ |>.mp hv_fwd).2.1 p (List.mem_reverse.mp hp)
    · exact (foxHStripValid_iff _ _ _ _ _ _ |>.mp hv_fwd).2.2.1
    · exact (foxHStripValid_iff _ _ _ _ _ _ |>.mp hv_fwd).2.2.2.1
    · intro p hp σ hσ
      simp only [aParams, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.take_succ_cons, List.take_zero, List.mem_singleton] at hp
      subst hp; norm_num; linarith
  have hv_rev_app : FoxHStripValid 1 1 (aParams.reverse ++ [(1, 1)]) bParams 0 1 := by
    rw [foxHStripValid_iff]
    have hvr := (foxHStripValid_iff _ _ _ _ _ _ |>.mp hv_rev)
    refine ⟨zero_lt_one, ?_, hvr.2.2.1, hvr.2.2.2.1, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hvr.2.1 p hp1
      · simp only [List.mem_singleton] at hp2; subst hp2; norm_num
    · intro p hp σ hσ
      rw [List.take_append_of_le_length (by simp [aParams])] at hp
      exact hvr.2.2.2.2 p hp σ hσ
  have hΔ_fwd : 0 < foxHDeltaStar 1 1 aParams bParams := by
    rw [foxHDeltaStar_def]; simp [aParams, bParams]
  have hΔ_rev : 0 < foxHDeltaStar 1 1 aParams.reverse bParams := by
    rw [foxHDeltaStar_def]; simp [aParams, bParams]
  have hΔ_rev_app : 0 < foxHDeltaStar 1 1 (aParams.reverse ++ [(1, 1)]) bParams := by
    rw [foxHDeltaStar_def]; simp [aParams, bParams]; norm_num
  have hc_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvert := verticalIntegrable_foxHKernelGeneral hv_rev_app hΔ_rev_app hc_mem
  have hlap_rev : ∀ u : ℝ, 0 < u →
      LaplaceTransform.realLaplaceTransform fRev u =
        u⁻¹ * foxHReal 1 1 (1 / 2) aParams.reverse bParams u := by
    intro u hu
    have h := realLaplaceTransform_rpow_mul_foxHReal_append (m := 1) (n := 1)
      (aParams := aParams.reverse) (bParams := bParams) (c := 1 / 2) (ρ := 1) (σ := 1)
      (a := 1) (u := u) (by simp [aParams]) one_pos hu (by norm_num) harev_re hb_re hvert
    simpa [fRev, Real.rpow_neg_one] using h
  have hpt : ∀ u : ℝ, 0 < u →
      foxHReal 1 1 (1 / 2) aParams.reverse bParams u =
        foxHReal 1 1 (1 / 2) aParams bParams u := by
    intro u hu
    have h1 := (hEq u hu).symm.trans (hlap_rev u hu)
    exact (mul_left_cancel₀ (inv_ne_zero hu.ne') h1).symm
  have hm_rev := hasMellin_foxHReal hv_rev hΔ_rev hc_mem harev_re hb_re
    (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hm_fwd := hasMellin_foxHReal hv_fwd hΔ_fwd hc_mem ha_re hb_re
    (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hm_eq : foxHKernelGeneral 1 1 aParams.reverse bParams (1 / 2 : ℂ) =
      foxHKernelGeneral 1 1 aParams bParams (1 / 2 : ℂ) := by
    rw [← hm_rev.2, ← hm_fwd.2, mellin, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hpt x hx]
  have hval_rev : foxHKernelGeneral 1 1 aParams.reverse bParams (1 / 2 : ℂ) =
      Complex.Gamma (1 / 4 : ℂ) / Complex.Gamma (1 / 2 : ℂ) := by
    simp only [foxHKernelGeneral_apply, aParams, bParams, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num [Complex.Gamma_one]
  have hval_fwd : foxHKernelGeneral 1 1 aParams bParams (1 / 2 : ℂ) =
      Complex.Gamma (1 / 2 : ℂ) / Complex.Gamma (3 / 4 : ℂ) := by
    simp only [foxHKernelGeneral_apply, aParams, bParams, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    norm_num [Complex.Gamma_one]
  rw [hval_rev, hval_fwd] at hm_eq
  have hre_eq : Real.Gamma (1 / 4) / Real.Gamma (1 / 2) =
      Real.Gamma (1 / 2) / Real.Gamma (3 / 4) := by
    have h := congrArg Complex.re hm_eq
    have hg14 : Complex.Gamma (1 / 4 : ℂ) = (Real.Gamma (1 / 4) : ℂ) := by
      simpa using Complex.Gamma_ofReal (1 / 4 : ℝ)
    have hg12 : Complex.Gamma (1 / 2 : ℂ) = (Real.Gamma (1 / 2) : ℂ) := by
      simpa using Complex.Gamma_ofReal (1 / 2 : ℝ)
    have hg34 : Complex.Gamma (3 / 4 : ℂ) = (Real.Gamma (3 / 4) : ℂ) := by
      simpa using Complex.Gamma_ofReal (3 / 4 : ℝ)
    rw [hg14, hg12, hg34, ← Complex.ofReal_div, ← Complex.ofReal_div] at h
    simpa only [Complex.ofReal_re] using h
  have hg12_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg34_ne : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod_eq :
      Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.Gamma (1 / 2) * Real.Gamma (1 / 2) :=
    (div_eq_div_iff hg12_ne hg34_ne).mp hre_eq
  have href14 : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    have hpi : Real.pi / (Real.sqrt 2 / 2) = Real.pi * Real.sqrt 2 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    linarith [h, hpi]
  have href12 : Real.Gamma (1 / 2) * Real.Gamma (1 / 2) = Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at h
    exact h
  rw [href14, href12] at hprod_eq
  have hsqrt : Real.sqrt 2 = 1 := by
    nlinarith [Real.pi_pos]
  have hsq : (Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [hsqrt]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_2401_06490

end
