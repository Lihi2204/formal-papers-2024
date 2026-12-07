module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2407_05212.SphericalModes

import PaperLib.Analysis.Sobolev.HalfLineRellich.LogHardy
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Second-Order Radial Integration by Parts and Laplacian Parseval Expansion

This module proves the single-mode weighted second-order radial integration-by-parts identity
and the full spherical-harmonic Parseval expansion `(2.9a)` for
$\int_{B_n(0; R)} |x|^\gamma |(-\Delta f)(x)|^2\,d^n x$.

## Main declarations

* `Papers.arxiv_2407_05212.integral_mode_second_order_eq`: single-mode weighted second-order
  radial
  integration-by-parts identity on $(0, R)$.
* `Papers.arxiv_2407_05212.hasSum_integral_ball_laplacian_sq`: spherical-harmonic Parseval
  expansion
  `(2.9a)` for $\int_{B_n(0; R)} |x|^\gamma |(-\Delta f)(x)|^2\,d^n x$.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v2`, Section 2):
  * `(2.9a)`: `Papers.arxiv_2407_05212.integral_mode_second_order_eq`,
    `Papers.arxiv_2407_05212.hasSum_integral_ball_laplacian_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff ComplexConjugate InnerProductSpace Laplacian Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_05212

open MeasureTheory PaperLib.MeasureTheory

private lemma continuousOn_rpow_Ioo_lap (γ : ℝ) {R : ℝ} :
    ContinuousOn (fun r : ℝ ↦ r ^ γ) (Ioo 0 R) :=
  ContinuousOn.rpow_const continuousOn_id fun _ hr ↦ Or.inl hr.1.ne'

private lemma integrableOn_Ioo_continuousOn_of_outside_Ioo_lap {ψ : ℝ → ℝ} {a b R : ℝ}
    (hcont : ContinuousOn ψ (Icc a b))
    (hψ0 : ∀ r ∈ Ioo (0 : ℝ) R, r ∉ Ioo a b → ψ r = 0) :
    IntegrableOn ψ (Ioo (0 : ℝ) R) volume :=
  ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r (hr : r ∈ Ioo 0 R \ Ioc a b) ↦
      hψ0 r hr.1 fun hmem ↦ hr.2 ⟨hmem.1, hmem.2.le⟩

/-- Single-mode weighted second-order integration-by-parts identity in `(2.9a)`:
for $F \in C_0^2((0, R); \mathbb{K})$, $\gamma, \lambda \in \mathbb{R}$, and $n \in \mathbb{N}$,
$\int_0^R r^{\gamma + n - 1} \bigl|- (F''(r) + \frac{n-1}{r} F'(r)) +
\frac{\lambda}{r^2} F(r)\bigr|^2\,dr =
\int_0^R r^{\gamma + n - 1} |F''(r)|^2\,dr +
[2\lambda + (n-1)(1-\gamma)] \int_0^R r^{\gamma + n - 3} |F'(r)|^2\,dr +
\lambda [\lambda + (\gamma + n - 4)(2 - \gamma)] \int_0^R r^{\gamma + n - 5} |F(r)|^2\,dr$. -/
theorem integral_mode_second_order_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : ℝ → 𝕜}
    {R : ℝ} (hR : 0 < R) (γ lam : ℝ) (hF : ContDiff ℝ 2 F) (hsupp : HasCompactSupport F)
    (ht : tsupport F ⊆ Ioo (0 : ℝ) R) :
    ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
        ‖-(iteratedDeriv 2 F r + (((n : ℝ) - 1) / r) • deriv F r) + (lam / r ^ 2) • F r‖ ^ 2 =
      (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 F r‖ ^ 2) +
        (2 * lam + ((n : ℝ) - 1) * (1 - γ)) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv F r‖ ^ 2) +
        lam * (lam + (γ + (n : ℝ) - 4) * (2 - γ)) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖F r‖ ^ 2) := by
  obtain ⟨a, b, ha, hab, hbR, hts⟩ := exists_pos_Ioo_subset_of_tsupport_subset_Ioo hR hsupp ht
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hF0 : ∀ r, r ∉ Ioo a b → F r = 0 ∧ deriv F r = 0 ∧ iteratedDeriv 2 F r = 0 := by
    intro r hr
    have hev : F =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hr (hts hm)
    have hdv : deriv F =ᶠ[𝓝 r] 0 := hev.deriv.trans (Filter.Eventually.of_forall fun _ ↦ by simp)
    refine ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using hdv.deriv_eq
  have hF1 := hF.of_le one_le_two
  have hc_F : Continuous F := hF.continuous
  have hc_dF : Continuous (deriv F) := hF.continuous_deriv one_le_two
  have hc_d2F : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
  let d : ℝ := (n : ℝ)
  let c1 : ℝ := 2 * lam + (d - 1) * (1 - γ)
  let c2 : ℝ := lam * (lam + (γ + d - 4) * (2 - γ))
  have hc_lhs : ContinuousOn (fun r : ℝ ↦ r ^ (γ + d - 1) *
      ‖-(iteratedDeriv 2 F r + ((d - 1) / r) • deriv F r) + (lam / r ^ 2) • F r‖ ^ 2)
      (Icc a b) := by
    have hpow : ContinuousOn (fun r : ℝ ↦ r ^ (γ + d - 1)) (Icc a b) :=
      (continuousOn_rpow_Ioo_lap (γ + d - 1)).mono hIcc
    have hdiv1 : ContinuousOn (fun r : ℝ ↦ (d - 1) / r) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun r hr ↦ (lt_of_lt_of_le ha hr.1).ne'
    have hdiv2 : ContinuousOn (fun r : ℝ ↦ lam / r ^ 2) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun r hr ↦
        pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne'
    exact hpow.mul (((hc_d2F.continuousOn.add (hdiv1.smul hc_dF.continuousOn)).neg.add
      (hdiv2.smul hc_F.continuousOn)).norm.pow 2)
  have hc_t2 : ContinuousOn (fun r : ℝ ↦ r ^ (γ + d - 1) * ‖iteratedDeriv 2 F r‖ ^ 2) (Icc a b) :=
    ((continuousOn_rpow_Ioo_lap (γ + d - 1)).mono hIcc).mul (hc_d2F.norm.pow 2).continuousOn
  have hc_t1 : ContinuousOn (fun r : ℝ ↦ r ^ (γ + d - 3) * ‖deriv F r‖ ^ 2) (Icc a b) :=
    ((continuousOn_rpow_Ioo_lap (γ + d - 3)).mono hIcc).mul (hc_dF.norm.pow 2).continuousOn
  have hc_t0 : ContinuousOn (fun r : ℝ ↦ r ^ (γ + d - 5) * ‖F r‖ ^ 2) (Icc a b) :=
    ((continuousOn_rpow_Ioo_lap (γ + d - 5)).mono hIcc).mul (hc_F.norm.pow 2).continuousOn
  have hi_lhs : IntegrableOn (fun r : ℝ ↦ r ^ (γ + d - 1) *
      ‖-(iteratedDeriv 2 F r + ((d - 1) / r) • deriv F r) + (lam / r ^ 2) • F r‖ ^ 2)
      (Ioo 0 R) volume :=
    integrableOn_Ioo_continuousOn_of_outside_Ioo_lap hc_lhs fun r _ hr ↦ by
      simp [(hF0 r hr).1, (hF0 r hr).2.1, (hF0 r hr).2.2]
  have hi_t2 : IntegrableOn (fun r : ℝ ↦ r ^ (γ + d - 1) * ‖iteratedDeriv 2 F r‖ ^ 2)
      (Ioo 0 R) volume :=
    integrableOn_Ioo_continuousOn_of_outside_Ioo_lap hc_t2 fun r _ hr ↦ by simp [(hF0 r hr).2.2]
  have hi_t1 : IntegrableOn (fun r : ℝ ↦ r ^ (γ + d - 3) * ‖deriv F r‖ ^ 2)
      (Ioo 0 R) volume :=
    integrableOn_Ioo_continuousOn_of_outside_Ioo_lap hc_t1 fun r _ hr ↦ by simp [(hF0 r hr).2.1]
  have hi_t0 : IntegrableOn (fun r : ℝ ↦ r ^ (γ + d - 5) * ‖F r‖ ^ 2)
      (Ioo 0 R) volume :=
    integrableOn_Ioo_continuousOn_of_outside_Ioo_lap hc_t0 fun r _ hr ↦ by simp [(hF0 r hr).1]
  let Φ : ℝ → ℝ := fun r ↦
    (d - 1) * ‖deriv F r‖ ^ 2 * r ^ (γ + d - 2) -
      2 * lam * RCLike.re (conj (F r) * deriv F r) * r ^ (γ + d - 3) +
      lam * (γ - 2) * ‖F r‖ ^ 2 * r ^ (γ + d - 4)
  let ψ : ℝ → ℝ := fun r ↦
    r ^ (γ + d - 1) *
        ‖-(iteratedDeriv 2 F r + ((d - 1) / r) • deriv F r) + (lam / r ^ 2) • F r‖ ^ 2 -
      (r ^ (γ + d - 1) * ‖iteratedDeriv 2 F r‖ ^ 2 + c1 * (r ^ (γ + d - 3) * ‖deriv F r‖ ^ 2) +
        c2 * (r ^ (γ + d - 5) * ‖F r‖ ^ 2))
  have hc_ψ : ContinuousOn ψ (Icc a b) :=
    hc_lhs.sub ((hc_t2.add (continuousOn_const.mul hc_t1)).add (continuousOn_const.mul hc_t0))
  have hderiv : ∀ r ∈ Icc a b, HasDerivAt Φ (ψ r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
    have hd_F : HasDerivAt F (deriv F r) r := (hF1.differentiable one_ne_zero r).hasDerivAt
    have hd_dF : HasDerivAt (deriv F) (iteratedDeriv 2 F r) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hdf1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv (n := 1)).mp hF |>.2.2
      exact (hdf1.differentiable one_ne_zero r).hasDerivAt
    have hd1 := ((hasDerivAt_norm_sq_rclike hd_dF).const_mul (d - 1)).mul
      (Real.hasDerivAt_rpow_const (x := r) (p := γ + d - 2) (Or.inl hr_pos.ne'))
    have hd2 := ((hasDerivAt_re_conj_mul hd_F hd_dF).const_mul (2 * lam)).mul
      (Real.hasDerivAt_rpow_const (x := r) (p := γ + d - 3) (Or.inl hr_pos.ne'))
    have hd3 := ((hasDerivAt_norm_sq_rclike hd_F).const_mul (lam * (γ - 2))).mul
      (Real.hasDerivAt_rpow_const (x := r) (p := γ + d - 4) (Or.inl hr_pos.ne'))
    convert (hd1.sub hd2).add hd3 using 1
    have hnorm_exp :
        ‖-(iteratedDeriv 2 F r + ((d - 1) / r) • deriv F r) + (lam / r ^ 2) • F r‖ ^ 2 =
        ‖iteratedDeriv 2 F r‖ ^ 2 + (d - 1) ^ 2 / r ^ 2 * ‖deriv F r‖ ^ 2 +
          lam ^ 2 / r ^ 4 * ‖F r‖ ^ 2 +
          2 * ((d - 1) / r) * RCLike.re (conj (deriv F r) * iteratedDeriv 2 F r) -
          2 * (lam / r ^ 2) * RCLike.re (conj (F r) * iteratedDeriv 2 F r) -
          2 * (lam / r ^ 2) * ((d - 1) / r) * RCLike.re (conj (F r) * deriv F r) := by
      rw [show -(iteratedDeriv 2 F r + ((d - 1) / r) • deriv F r) + (lam / r ^ 2) • F r =
        -(iteratedDeriv 2 F r + ((d - 1) / r) • deriv F r - (lam / r ^ 2) • F r) by abel,
        norm_neg]
      simp only [RCLike.norm_sq_eq_def, map_add, map_sub, RCLike.smul_re, RCLike.smul_im,
        RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
      ring
    have hnorm_dF : RCLike.re (conj (deriv F r) * deriv F r) = ‖deriv F r‖ ^ 2 := by
      simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
    have hpow2 : r ^ (γ + d - 2 - 1) = r ^ (γ + d - 3) := by congr 1; ring
    have hpow3 : r ^ (γ + d - 3 - 1) = r ^ (γ + d - 4) := by congr 1; ring
    have hpow4 : r ^ (γ + d - 4 - 1) = r ^ (γ + d - 5) := by congr 1; ring
    have hpow12 : r ^ (γ + d - 1) / r = r ^ (γ + d - 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; congr 1; ring
    have hpow13 : r ^ (γ + d - 1) / r ^ 2 = r ^ (γ + d - 3) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr_pos]; congr 1; ring
    have hpow14 : r ^ (γ + d - 1) / r ^ 3 = r ^ (γ + d - 4) := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_sub hr_pos]; congr 1; ring
    have hpow15 : r ^ (γ + d - 1) / r ^ 4 = r ^ (γ + d - 5) := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_sub hr_pos]; congr 1; ring
    dsimp only [ψ, c1, c2]
    rw [hnorm_exp, hnorm_dF, hpow2, hpow3, hpow4]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hmul_eq : r ^ (γ + d - 1) * (
          2 * ((d - 1) / r) * RCLike.re (conj (deriv F r) * iteratedDeriv 2 F r) -
          2 * (lam / r ^ 2) * RCLike.re (conj (F r) * iteratedDeriv 2 F r) -
          2 * (lam / r ^ 2) * ((d - 1) / r) * RCLike.re (conj (F r) * deriv F r) +
          ((d - 1) ^ 2 / r ^ 2 * ‖deriv F r‖ ^ 2 + lam ^ 2 / r ^ 4 * ‖F r‖ ^ 2)) =
        2 * (d - 1) * RCLike.re (conj (deriv F r) * iteratedDeriv 2 F r) * r ^ (γ + d - 2) -
        2 * lam * RCLike.re (conj (F r) * iteratedDeriv 2 F r) * r ^ (γ + d - 3) -
        2 * lam * (d - 1) * RCLike.re (conj (F r) * deriv F r) * r ^ (γ + d - 4) +
        (d - 1) ^ 2 * ‖deriv F r‖ ^ 2 * r ^ (γ + d - 3) +
        lam ^ 2 * ‖F r‖ ^ 2 * r ^ (γ + d - 5) := by
      rw [← hpow12, ← hpow13, ← hpow14, ← hpow15]
      field_simp [hr_ne]
      ring
    calc
      r ^ (γ + d - 1) * (‖iteratedDeriv 2 F r‖ ^ 2 + (d - 1) ^ 2 / r ^ 2 * ‖deriv F r‖ ^ 2 +
            lam ^ 2 / r ^ 4 * ‖F r‖ ^ 2 +
            2 * ((d - 1) / r) * RCLike.re (conj (deriv F r) * iteratedDeriv 2 F r) -
            2 * (lam / r ^ 2) * RCLike.re (conj (F r) * iteratedDeriv 2 F r) -
            2 * (lam / r ^ 2) * ((d - 1) / r) * RCLike.re (conj (F r) * deriv F r)) -
          (r ^ (γ + d - 1) * ‖iteratedDeriv 2 F r‖ ^ 2 +
            (2 * lam + (d - 1) * (1 - γ)) * (r ^ (γ + d - 3) * ‖deriv F r‖ ^ 2) +
            lam * (lam + (γ + d - 4) * (2 - γ)) * (r ^ (γ + d - 5) * ‖F r‖ ^ 2))
        = r ^ (γ + d - 1) * (
            2 * ((d - 1) / r) * RCLike.re (conj (deriv F r) * iteratedDeriv 2 F r) -
            2 * (lam / r ^ 2) * RCLike.re (conj (F r) * iteratedDeriv 2 F r) -
            2 * (lam / r ^ 2) * ((d - 1) / r) * RCLike.re (conj (F r) * deriv F r) +
            ((d - 1) ^ 2 / r ^ 2 * ‖deriv F r‖ ^ 2 + lam ^ 2 / r ^ 4 * ‖F r‖ ^ 2)) -
          (2 * lam + (d - 1) * (1 - γ)) * (r ^ (γ + d - 3) * ‖deriv F r‖ ^ 2) -
          lam * (lam + (γ + d - 4) * (2 - γ)) * (r ^ (γ + d - 5) * ‖F r‖ ^ 2) := by ring
      _ = _ := by rw [hmul_eq]; ring
  have hIoo_zero : ∫ r in Ioo (0 : ℝ) R, ψ r = 0 := by
    have hsub_eq : ∫ r in Ioo (0 : ℝ) R, ψ r = ∫ r in Ioc a b, ψ r := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (fun r hr ↦ ⟨lt_trans ha hr.1, lt_of_le_of_lt hr.2 hbR⟩)
        fun r hr ↦ ?_
      have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
      simp [ψ, (hF0 r hout).1, (hF0 r hout).2.1, (hF0 r hout).2.2]
    rw [hsub_eq, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ hderiv r ⟨hr.1.le, hr.2.le⟩) (hc_ψ.intervalIntegrable_of_Icc hab.le)]
    simp [Φ, (hF0 a (by simp)).1, (hF0 a (by simp)).2.1,
      (hF0 b (by simp)).1, (hF0 b (by simp)).2.1]
  have hs1 := integral_add hi_t2 (hi_t1.const_mul c1)
  have hs2 := integral_add (hi_t2.add (hi_t1.const_mul c1)) (hi_t0.const_mul c2)
  have hs3 := integral_sub hi_lhs ((hi_t2.add (hi_t1.const_mul c1)).add (hi_t0.const_mul c2))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
  rw [integral_const_mul] at hs1
  rw [hs1, integral_const_mul] at hs2
  rw [hs2] at hs3
  change ∫ r in Ioo 0 R, ψ r = _ at hs3
  rw [hIoo_zero] at hs3
  linarith

private lemma deriv_comp_smul_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : Differentiable ℝ u) (v : E) (t : ℝ) :
    deriv (fun s : ℝ ↦ u (s • v)) t = fderiv ℝ u (t • v) v := by
  have hs : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  exact (hu (t • v)).hasFDerivAt.comp_hasDerivAt t hs |>.deriv

private lemma deriv_deriv_comp_smul_eq_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) (v : E) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ u (s • v))) t = fderiv ℝ (fderiv ℝ u) (t • v) v v := by
  have hu1 : Differentiable ℝ u := (hu.of_le one_le_two).differentiable one_ne_zero
  have hu2 : Differentiable ℝ (fderiv ℝ u) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero
  have heq : deriv (fun s : ℝ ↦ u (s • v)) = fun s ↦ fderiv ℝ u (s • v) v :=
    funext (deriv_comp_smul_eq_fderiv hu1 v)
  rw [heq]
  have hs : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h1 := (hu2 (t • v)).hasFDerivAt.comp_hasDerivAt t hs
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h1).deriv

section PolarLaplacianParseval

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma sphereFourierCoeff_neg_laplacian_eq {m : ℕ} (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r)
    (idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity (m + 1) j)) :
    TauCeti.Mostow.sphereFourierCoeff m
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          -(Δ u (r • (θ : EuclideanSpace ℝ (Fin (m + 1))))))
        (sphereIdxEquiv m idx) =
      -(iteratedDeriv 2 (sphericalFourierMode (m + 1) u idx.1 idx.2) r +
          (((m + 1 : ℕ) - 1 : ℝ) / r) •
            deriv (sphericalFourierMode (m + 1) u idx.1 idx.2) r) +
        (sphericalHarmonicEigenvalue (m + 1) idx.1 / r ^ 2) •
          sphericalFourierMode (m + 1) u idx.1 idx.2 r := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  have hu1 : Differentiable ℝ u := (hu.of_le one_le_two).differentiable one_ne_zero
  have hu2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.continuous_fderiv one_ne_zero
  let g₁ : S → ℝ := fun θ ↦ deriv (deriv (fun t : ℝ ↦ u (t • (θ : E)))) r
  let g₂ : S → ℝ := fun θ ↦ ((m : ℝ) / r) * deriv (fun t : ℝ ↦ u (t • (θ : E))) r
  let g₃ : S → ℝ := fun θ ↦ (1 / r ^ 2) *
    TauCeti.Manifold.laplaceBeltrami (𝓡 m) (fun q : S ↦ u (r • (q : E))) θ
  have hg₁_c : Continuous g₁ := by
    have heq : g₁ = fun θ : S ↦ fderiv ℝ (fderiv ℝ u) (r • (θ : E)) (θ : E) (θ : E) :=
      funext fun θ ↦ deriv_deriv_comp_smul_eq_fderiv2 hu (θ : E) r
    rw [heq]
    exact ((hu2.comp ((continuous_const : Continuous (fun _ : S ↦ r)).smul
      continuous_subtype_val)).clm_apply continuous_subtype_val).clm_apply continuous_subtype_val
  have hg₂_c : Continuous g₂ := by
    have heq : g₂ = fun θ : S ↦ ((m : ℝ) / r) * fderiv ℝ u (r • (θ : E)) (θ : E) :=
      funext fun θ ↦ by simp only [g₂, deriv_comp_smul_eq_fderiv hu1 (θ : E) r]
    rw [heq]
    exact continuous_const.mul
      (((hu.of_le one_le_two).continuous_fderiv one_ne_zero |>.comp
        ((continuous_const : Continuous (fun _ : S ↦ r)).smul
          continuous_subtype_val)).clm_apply continuous_subtype_val)
  have hscale : ContDiff ℝ 2 (fun x : E ↦ r • x) := contDiff_id.const_smul r
  have hcoe : ContMDiff (𝓡 m) 𝓘(ℝ, E) 2 ((↑) : S → E) := contMDiff_coe_sphere
  have hcd2 : ContMDiff (𝓡 m) 𝓘(ℝ) 2 (fun q : S ↦ u (r • (q : E))) :=
    hu.contMDiff.comp (hscale.contMDiff.comp hcoe)
  have hg₃_c : Continuous g₃ :=
    continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami hcd2)
  have hneg_pt : (fun θ : S ↦ -(Δ u (r • (θ : E)))) =
      fun θ : S ↦ -(g₁ θ + g₂ θ) - g₃ θ := by
    ext θ
    have hpd := TauCeti.laplacian_polar_decomp (n := m) (F := u) (p := θ) hr hu.contDiffAt
    dsimp only [g₁, g₂, g₃]
    linarith
  have hi₁ : Integrable (fun θ : S ↦ g₁ θ *
      TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) μ :=
    (hg₁_c.mul (TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun θ : S ↦ g₂ θ *
      TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) μ :=
    (hg₂_c.mul (TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₃ : Integrable (fun θ : S ↦ g₃ θ *
      TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) μ :=
    (hg₃_c.mul (TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [TauCeti.Mostow.sphereFourierCoeff_def]
  simp_rw [congrFun hneg_pt, sub_mul, neg_mul, add_mul]
  have heq_sub :
      ∫ θ : S,
        (-(g₁ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ +
            g₂ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) -
          g₃ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) ∂μ =
        -(∫ θ : S, g₁ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ +
          ∫ θ : S, g₂ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ) -
          ∫ θ : S, g₃ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ := by
    have h12 := integral_add hi₁ hi₂
    have h12n := integral_neg (μ := μ) (fun θ : S ↦
      g₁ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ +
      g₂ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ)
    have hsub := integral_sub (hi₁.add hi₂).neg hi₃
    dsimp only [Pi.neg_apply, Pi.add_apply] at h12 h12n hsub
    linarith
  rw [heq_sub]
  have hc₁ : ∫ θ : S, g₁ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ =
      iteratedDeriv 2 (sphericalFourierMode (m + 1) u idx.1 idx.2) r := by
    rw [iteratedDeriv_two_sphericalFourierMode hu idx.1 idx.2 r]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [g₁]
    rw [iteratedDeriv_succ, iteratedDeriv_one, RCLike.ofReal_real_eq_id, id_eq,
      sphericalHarmonicModeBasis_eq_sphereHarmonicBasis, mul_comm]
  have hc₂ : ∫ θ : S, g₂ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ =
      ((((m + 1 : ℕ) : ℝ) - 1) / r) • deriv (sphericalFourierMode (m + 1) u idx.1 idx.2) r := by
    rw [deriv_sphericalFourierMode_eq_sphereFourierCoeff (hu.of_le one_le_two) idx.1 idx.2 r,
      TauCeti.Mostow.sphereFourierCoeff_def]
    have heq₂ : (fun θ : S ↦ g₂ θ *
        TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) =
        fun θ : S ↦ ((m : ℝ) / r) *
          (deriv (fun t : ℝ ↦ u (t • (θ : E))) r *
            TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) := by
      ext θ; dsimp only [g₂]; ring
    rw [heq₂, integral_const_mul, smul_eq_mul]
    push_cast; ring
  have hc₃ : ∫ θ : S, g₃ θ * TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ =
      -(sphericalHarmonicEigenvalue (m + 1) idx.1 / r ^ 2) *
        sphericalFourierMode (m + 1) u idx.1 idx.2 r := by
    have heq₃ : (fun θ : S ↦ g₃ θ *
        TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) =
        fun θ : S ↦ (1 / r ^ 2) *
          (TauCeti.Manifold.laplaceBeltrami (𝓡 m) (fun q : S ↦ u (r • (q : E))) θ *
            TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ) := by
      ext θ; dsimp only [g₃]; ring
    rw [heq₃, integral_const_mul]
    have hcoe_fc : ∫ θ : S,
        TauCeti.Manifold.laplaceBeltrami (𝓡 m) (fun q : S ↦ u (r • (q : E))) θ *
          TauCeti.Mostow.sphereHarmonicBasis m (sphereIdxEquiv m idx) θ ∂μ =
        TauCeti.Mostow.sphereFourierCoeff m
          (TauCeti.Manifold.laplaceBeltrami (𝓡 m) (fun q : S ↦ u (r • (q : E))))
          (sphereIdxEquiv m idx) :=
      (TauCeti.Mostow.sphereFourierCoeff_def m _ (sphereIdxEquiv m idx)).symm
    have h1 : (sphereIdxEquiv m idx).1 = idx.1 := rfl
    have heig := sphericalHarmonicEigenvalue_eq_sphereEigenvalue (by omega : 2 ≤ m + 1) idx.1
    rw [Nat.add_sub_cancel] at heig
    rw [hcoe_fc, TauCeti.Mostow.sphereFourierCoeff_laplaceBeltrami hcd2 (sphereIdxEquiv m idx),
      h1, ← sphericalFourierMode_eq_sphereFourierCoeff u idx.1 idx.2 r, ← heig]
    ring
  rw [hc₁, hc₂, hc₃, smul_eq_mul]
  ring

private lemma hasSum_laplacian_sq_at_r_real {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        ‖-(iteratedDeriv 2 (sphericalFourierMode n u idx.1 idx.2) r +
            (((n : ℝ) - 1) / r) • deriv (sphericalFourierMode n u idx.1 idx.2) r) +
          (sphericalHarmonicEigenvalue n idx.1 / r ^ 2) •
            sphericalFourierMode n u idx.1 idx.2 r‖ ^ 2)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖-(Δ u (r • (θ : EuclideanSpace ℝ (Fin n))))‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  have hΔ_cont : Continuous (fun θ : S ↦ -(Δ u (r • (θ : E)))) :=
    (((hu.continuous_laplacian).comp
      ((continuous_const : Continuous (fun _ : S ↦ r)).smul continuous_subtype_val)).neg)
  have hs := (Equiv.hasSum_iff (sphereIdxEquiv m)).mpr
    (TauCeti.Mostow.hasSum_sphereFourierCoeff_sq hΔ_cont)
  simp_rw [Real.norm_eq_abs, sq_abs]
  refine hs.congr_fun fun idx ↦ ?_
  dsimp only [Function.comp_def]
  rw [sphereFourierCoeff_neg_laplacian_eq (by omega : 1 ≤ m) hu hr idx]

end PolarLaplacianParseval

private lemma re_iteratedDeriv_two_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    RCLike.re (iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r) =
      iteratedDeriv 2 (sphericalFourierMode n (fun x ↦ RCLike.re (f x)) j ℓ) r := by
  have hF_cd : ContDiff ℝ 2 (sphericalFourierMode n f j ℓ) :=
    contDiff_sphericalFourierMode hf j ℓ
  have hre_fn : (fun t ↦ RCLike.re (sphericalFourierMode n f j ℓ t)) =
      sphericalFourierMode n (fun x ↦ RCLike.re (f x)) j ℓ := funext fun t ↦ by
    have hc : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (t • (θ : EuclideanSpace ℝ (Fin n)))) :=
      hf.continuous.comp ((continuous_const :
        Continuous (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ t)).smul
        continuous_subtype_val)
    have hint : Integrable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (t • (θ : _)))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact re_sphericalFourierMode n j ℓ hint
  rw [← hre_fn, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : Differentiable ℝ (deriv (sphericalFourierMode n f j ℓ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF_cd |>.2.2).differentiable one_ne_zero
  have heq_d : deriv (fun t ↦ RCLike.re (sphericalFourierMode n f j ℓ t)) =
      fun t ↦ RCLike.re (deriv (sphericalFourierMode n f j ℓ) t) := funext fun t ↦
    ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t
      ((hF_cd.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt).deriv
  rw [heq_d]
  exact ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r (hd1 r).hasDerivAt).deriv.symm

private lemma im_iteratedDeriv_two_sphericalFourierMode {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    RCLike.im (iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r) =
      iteratedDeriv 2 (sphericalFourierMode n (fun x ↦ RCLike.im (f x)) j ℓ) r := by
  have hF_cd : ContDiff ℝ 2 (sphericalFourierMode n f j ℓ) :=
    contDiff_sphericalFourierMode hf j ℓ
  have him_fn : (fun t ↦ RCLike.im (sphericalFourierMode n f j ℓ t)) =
      sphericalFourierMode n (fun x ↦ RCLike.im (f x)) j ℓ := funext fun t ↦ by
    have hc : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (t • (θ : EuclideanSpace ℝ (Fin n)))) :=
      hf.continuous.comp ((continuous_const :
        Continuous (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ t)).smul
        continuous_subtype_val)
    have hint : Integrable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (t • (θ : _)))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact im_sphericalFourierMode n j ℓ hint
  rw [← him_fn, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : Differentiable ℝ (deriv (sphericalFourierMode n f j ℓ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hF_cd |>.2.2).differentiable one_ne_zero
  have heq_d : deriv (fun t ↦ RCLike.im (sphericalFourierMode n f j ℓ t)) =
      fun t ↦ RCLike.im (deriv (sphericalFourierMode n f j ℓ) t) := funext fun t ↦
    ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t
      ((hF_cd.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt).deriv
  rw [heq_d]
  exact ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt r (hd1 r).hasDerivAt).deriv.symm

private lemma hasSum_laplacian_sq_at_r {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    HasSum (fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦
        ‖-(iteratedDeriv 2 (sphericalFourierMode n f idx.1 idx.2) r +
            (((n : ℝ) - 1) / r) • deriv (sphericalFourierMode n f idx.1 idx.2) r) +
          (sphericalHarmonicEigenvalue n idx.1 / r ^ 2) •
            sphericalFourierMode n f idx.1 idx.2 r‖ ^ 2)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖-(Δ f (r • (θ : EuclideanSpace ℝ (Fin n))))‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  let u : E → ℝ := fun x ↦ RCLike.re (f x)
  let v : E → ℝ := fun x ↦ RCLike.im (f x)
  have hu : ContDiff ℝ 2 u := (RCLike.reCLM (K := 𝕜)).contDiff.comp hf
  have hv : ContDiff ℝ 2 v := (RCLike.imCLM (K := 𝕜)).contDiff.comp hf
  have hcu : Continuous (fun θ : S ↦ ‖-(Δ u (r • (θ : E)))‖ ^ 2) :=
    ((hu.continuous_laplacian.comp
      ((continuous_const : Continuous (fun _ : S ↦ r)).smul continuous_subtype_val)).neg.norm.pow
      2)
  have hcv : Continuous (fun θ : S ↦ ‖-(Δ v (r • (θ : E)))‖ ^ 2) :=
    ((hv.continuous_laplacian.comp
      ((continuous_const : Continuous (fun _ : S ↦ r)).smul continuous_subtype_val)).neg.norm.pow
      2)
  have hi_u : Integrable (fun θ : S ↦ ‖-(Δ u (r • (θ : E)))‖ ^ 2) μ :=
    hcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_v : Integrable (fun θ : S ↦ ‖-(Δ v (r • (θ : E)))‖ ^ 2) μ :=
    hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum := (hasSum_laplacian_sq_at_r_real hn hu hr).add (hasSum_laplacian_sq_at_r_real hn hv hr)
  rw [← integral_add hi_u hi_v] at hsum
  have hre_Δ (x : E) : RCLike.re (Δ f x) = Δ u x := by
    have := (hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := RCLike.reCLM (K := 𝕜))
    simpa [u, Function.comp_def] using this.symm
  have him_Δ (x : E) : RCLike.im (Δ f x) = Δ v x := by
    have := (hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := RCLike.imCLM (K := 𝕜))
    simpa [v, Function.comp_def] using this.symm
  have hpt : ∀ θ : S,
      ‖-(Δ u (r • (θ : E)))‖ ^ 2 + ‖-(Δ v (r • (θ : E)))‖ ^ 2 =
        ‖-(Δ f (r • (θ : E)))‖ ^ 2 := fun θ ↦ by
    simp only [norm_neg, Real.norm_eq_abs, sq_abs, ← hre_Δ, ← him_Δ, RCLike.norm_sq_eq_def]
    ring
  simp_rw [hpt] at hsum
  refine hsum.congr_fun fun idx ↦ ?_
  have hc_slice : Continuous (fun θ : S ↦ f (r • (θ : E))) :=
    hf.continuous.comp ((continuous_const : Continuous (fun _ : S ↦ r)).smul
      continuous_subtype_val)
  have hint_slice : Integrable (fun θ : S ↦ f (r • (θ : E))) μ :=
    hc_slice.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf1 := hf.of_le one_le_two
  have hre0 := re_sphericalFourierMode n idx.1 idx.2 hint_slice
  have him0 := im_sphericalFourierMode n idx.1 idx.2 hint_slice
  have hre1 := re_deriv_sphericalFourierMode hf1 idx.1 idx.2 r
  have him1 := im_deriv_sphericalFourierMode hf1 idx.1 idx.2 r
  have hre2 := re_iteratedDeriv_two_sphericalFourierMode hf idx.1 idx.2 r
  have him2 := im_iteratedDeriv_two_sphericalFourierMode hf idx.1 idx.2 r
  rw [RCLike.norm_sq_eq_def]
  simp only [map_add, map_neg, RCLike.smul_re, RCLike.smul_im, hre0, him0, hre1, him1, hre2, him2,
    Real.norm_eq_abs, sq_abs, smul_eq_mul]
  ring

/-- Spherical-harmonic Parseval expansion `(2.9a)` for the weighted $L^2$-norm of $-\Delta f$:
for $n \ge 2$, $R > 0$, $\gamma \in \mathbb{R}$, and $f \in C_0^2(B_n(0;R) \setminus \{0\})$,
$\int_{B_n(0;R)} |x|^\gamma |(-\Delta f)(x)|^2\,d^n x =
\sum_{j=0}^\infty \sum_{\ell=1}^{m(\lambda_j)} \bigl(\int_0^R r^{\gamma + n - 1}
|F''_{f,j,\ell}(r)|^2\,dr + [2\lambda_j + (n - 1)(1 - \gamma)] \int_0^R r^{\gamma + n - 3}
|F'_{f,j,\ell}(r)|^2\,dr + \lambda_j [\lambda_j + (\gamma + n - 4)(2 - \gamma)]
\int_0^R r^{\gamma + n - 5} |F_{f,j,\ell}(r)|^2\,dr\bigr)$. -/
theorem hasSum_integral_ball_laplacian_sq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R : ℝ} (hR : 0 < R) (γ : ℝ) {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ)) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        ((∫ r in Ioo (0 : ℝ) R,
            r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r‖ ^ 2) +
          (2 * sphericalHarmonicEigenvalue n j + ((n : ℝ) - 1) * (1 - γ)) *
            (∫ r in Ioo (0 : ℝ) R,
              r ^ (γ + (n : ℝ) - 3) * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2) +
          sphericalHarmonicEigenvalue n j *
            (sphericalHarmonicEigenvalue n j + (γ + (n : ℝ) - 4) * (2 - γ)) *
            (∫ r in Ioo (0 : ℝ) R,
              r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2)))
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ f x)‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial E := inferInstance
  have hΔ_cont : Continuous (fun x : E ↦ ‖-(Δ f x)‖ ^ 2) :=
    (hf.continuous_laplacian.neg.norm.pow 2)
  have hΔ_supp : HasCompactSupport (fun x : E ↦ ‖-(Δ f x)‖ ^ 2) := by
    simpa only [Function.comp_def] using
      hsupp.laplacian.comp_left (g := fun z : 𝕜 ↦ ‖-z‖ ^ 2) (by simp)
  have hΔ_ts : tsupport (fun x : E ↦ ‖-(Δ f x)‖ ^ 2) ⊆ Metric.ball (0 : E) R ∩ ({0}ᶜ) := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport (Δ f))).trans
      ((TauCeti.tsupport_laplacian_subset f).trans ht)
    by_contra hnot
    have hpt : Δ f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    simp [hpt]
  have hi_ball : IntegrableOn (fun x : E ↦ ‖x‖ ^ γ * ‖-(Δ f x)‖ ^ 2) (Metric.ball 0 R) volume :=
    integrableOn_ball_weight_mul_of_tsupport hR (continuousOn_rpow_Ioo_lap γ)
      hΔ_cont hΔ_supp hΔ_ts
  have hpol : ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ γ * ‖-(Δ f x)‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
        ∫ θ : S, ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hi_ball]
    simp only [E, finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    rw [smul_eq_mul]
    have hpull : ∫ θ : S, ‖r • (θ : E)‖ ^ γ * ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ =
        r ^ γ * ∫ θ : S, ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      have hnorm : ‖r • (θ : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
      rw [hnorm]
    have hpow : r ^ (n - 1) * r ^ γ = r ^ (γ + (n : ℝ) - 1) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]
      congr 1; ring
    rw [hpull, ← mul_assoc, hpow]
  obtain ⟨a, b, ha, _, hbR, _, hnot⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hc_sph : Continuous (fun r : ℝ ↦ ∫ θ : S, ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ) :=
    continuous_sphereIntegral_param
      ((hΔ_cont.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).congr
        fun _ ↦ rfl)
  have hi_target : IntegrableOn (fun r : ℝ ↦ r ^ (γ + (n : ℝ) - 1) *
      ∫ θ : S, ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ) (Ioo 0 R) volume :=
    integrableOn_Ioo_continuousOn_of_outside_Ioo_lap
      (((continuousOn_rpow_Ioo_lap (γ + (n : ℝ) - 1)).mono hIcc).mul hc_sph.continuousOn)
      fun r hr0 hr ↦ by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
        have hor : |r| ≤ a ∨ b ≤ |r| := by
          rw [abs_of_pos hr0.1]
          exact hr.elim Or.inl Or.inr
        have hpt : ∀ θ : S, -(Δ f (r • (θ : E))) = 0 := fun θ ↦ by
          have h0 : Δ f (r • (θ : E)) = 0 :=
            image_eq_zero_of_notMem_tsupport
              fun hm ↦ hnot r hor θ (TauCeti.tsupport_laplacian_subset f hm)
          simp [h0]
        have hint0 : (∫ θ : S, ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ) = 0 := by
          rw [show (fun θ : S ↦ ‖-(Δ f (r • (θ : E)))‖ ^ 2) = fun _ ↦ (0 : ℝ) from
            funext fun θ ↦ by simp [hpt θ], integral_const, smul_zero]
        rw [hint0, mul_zero]
  have hmode_meas (idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j)) :
      AEStronglyMeasurable (fun r : ℝ ↦ r ^ (γ + (n : ℝ) - 1) *
        ‖-(iteratedDeriv 2 (sphericalFourierMode n f idx.1 idx.2) r +
            (((n : ℝ) - 1) / r) • deriv (sphericalFourierMode n f idx.1 idx.2) r) +
          (sphericalHarmonicEigenvalue n idx.1 / r ^ 2) •
            sphericalFourierMode n f idx.1 idx.2 r‖ ^ 2)
        ((volume : Measure ℝ).restrict (Ioo 0 R)) := by
    have hF_cd := contDiff_sphericalFourierMode hf idx.1 idx.2
    refine (((continuousOn_rpow_Ioo_lap (γ + (n : ℝ) - 1)).mul ?_).aestronglyMeasurable
      measurableSet_Ioo)
    have hcF := hF_cd.continuous.continuousOn (s := Ioo 0 R)
    have hcdF := (hF_cd.continuous_deriv one_le_two).continuousOn (s := Ioo 0 R)
    have hcd2F := (hF_cd.continuous_iteratedDeriv 2 le_rfl).continuousOn (s := Ioo 0 R)
    have hdiv1 : ContinuousOn (fun r : ℝ ↦ ((n : ℝ) - 1) / r) (Ioo 0 R) :=
      continuousOn_const.div continuousOn_id fun r hr ↦ hr.1.ne'
    have hdiv2 : ContinuousOn (fun r : ℝ ↦ sphericalHarmonicEigenvalue n idx.1 / r ^ 2) (Ioo 0 R) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun r hr ↦ pow_ne_zero 2 hr.1.ne'
    exact ((hcd2F.add (hdiv1.smul hcdF)).neg.add (hdiv2.smul hcF)).norm.pow 2
  have hton := hasSum_integral_Ioo_of_nonneg (R := R)
    (f := fun idx : Σ j : ℕ, Fin (sphericalHarmonicMultiplicity n j) ↦ fun r : ℝ ↦
      r ^ (γ + (n : ℝ) - 1) *
        ‖-(iteratedDeriv 2 (sphericalFourierMode n f idx.1 idx.2) r +
            (((n : ℝ) - 1) / r) • deriv (sphericalFourierMode n f idx.1 idx.2) r) +
          (sphericalHarmonicEigenvalue n idx.1 / r ^ 2) •
            sphericalFourierMode n f idx.1 idx.2 r‖ ^ 2)
    (g := fun r : ℝ ↦ r ^ (γ + (n : ℝ) - 1) * ∫ θ : S, ‖-(Δ f (r • (θ : E)))‖ ^ 2 ∂μ)
    hmode_meas
    (fun _ r hr ↦ mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _))
    (fun r hr ↦ (hasSum_laplacian_sq_at_r hn hf hr.1).mul_left (r ^ (γ + (n : ℝ) - 1)))
    hi_target
  rw [← hpol] at hton
  refine (hton.sigma fun j ↦ hasSum_fintype _).congr_fun fun j ↦ ?_
  dsimp only
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let Fcut := posModeCutoff (sphericalFourierMode n f j ℓ)
  have hcut_cd : ContDiff ℝ 2 Fcut :=
    contDiff_posModeCutoff_sphericalFourierMode hR hf hsupp ht j ℓ
  obtain ⟨hcut_supp, hcut_ts⟩ :=
    hasCompactSupport_and_tsupport_posModeCutoff_sphericalFourierMode hR hsupp ht j ℓ
  have hibp := integral_mode_second_order_eq (n := n) hR γ (sphericalHarmonicEigenvalue n j)
    hcut_cd hcut_supp hcut_ts
  have heq_lhs : ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
      ‖-(iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r +
          (((n : ℝ) - 1) / r) • deriv (sphericalFourierMode n f j ℓ) r) +
        (sphericalHarmonicEigenvalue n j / r ^ 2) •
          sphericalFourierMode n f j ℓ r‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
      ‖-(iteratedDeriv 2 Fcut r + (((n : ℝ) - 1) / r) • deriv Fcut r) +
        (sphericalHarmonicEigenvalue n j / r ^ 2) • Fcut r‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [Fcut]
    rw [posModeCutoff_of_pos _ hr.1, deriv_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1,
      iteratedDeriv_two_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1]
  have heq_t2 : ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 Fcut r‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [iteratedDeriv_two_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1]
  have heq_t1 : ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv Fcut r‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (γ + (n : ℝ) - 3) * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [deriv_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1]
  have heq_t0 : ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖Fcut r‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [Fcut]
    rw [posModeCutoff_of_pos _ hr.1]
  rw [heq_lhs, hibp, heq_t2, heq_t1, heq_t0]

end Papers.arxiv_2407_05212
