module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11371.AlemanPerssonResolvent
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Pedersen's Resolvent Formula for the Classical Cesàro Operator

This module specializes the Aleman–Persson resolvent to the classical Cesàro operator
$\mathsf{C}$ (equation (2.7) in Persson / Section 2 of `arXiv:2409.11371`) and extends the
slit-disc formula to a global radial integral representation on $\mathbb{D}$ when
$\mathrm{Re}(1/\lambda) < 1$ as well as a real-interval integral formula on $(0, 1)$, under
standard Lean axioms.

## Main declarations

* `cesaroResolventFormula`, `cesaroResolventFormula_eq`:
  the holomorphic solution $R(\lambda, \mathsf{C}) h \in H(\mathbb{D})$ satisfying
  $(\lambda I - \mathsf{C})(R(\lambda, \mathsf{C}) h) = h$ for $\lambda \neq 0$ and
  $m_0(h) > \mathrm{Re}(1/\lambda) - 1$.
* `toFunC_cesaroResolventFormula_slit`, `toFunC_cesaroResolventFormula_radial`,
  `toFunC_cesaroResolventFormula_ofReal`: slit-disc, global disc radial, and real-interval forms
  of Pedersen's resolvent formula.

## Source correspondence

* `main.tex`, Section 2 (lines 302–306, 351–362):
  formula `(2.7)` of Persson (`cesaroResolventFormula`, `toFunC_cesaroResolventFormula_slit`,
  `toFunC_cesaroResolventFormula_radial`, `toFunC_cesaroResolventFormula_ofReal`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Pedersen's resolvent formula for $\mathsf{C}$ -/

section CesaroResolventFormula

/-- Specialization of the Aleman–Persson resolvent `cesaroSymbolResolvent` to the classical
Cesàro operator $\mathsf{C}$ when $\lambda \neq 0$ and
$m_0(h) > \mathrm{Re}\bigl(\frac{1}{\lambda}\bigr) - 1$. -/
noncomputable def cesaroResolventFormula (h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1) : HolomorphicOnDisc :=
  cesaroSymbolResolvent logOneSubHolomorphic h lam hlam (by
    simpa [deriv_toFunC_logOneSubHolomorphic (by simp : ‖(0 : ℂ)‖ < 1)] using hm)

/-- Resolvent identity $(\lambda I - \mathsf{C})(R(\lambda, \mathsf{C}) h) = h$ in
$H(\mathbb{D})$. -/
theorem cesaroResolventFormula_eq (h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1) :
    lam • cesaroResolventFormula h lam hlam hm -
        cesaroHolomorphicCLM (cesaroResolventFormula h lam hlam hm) = h := by
  simpa [cesaroResolventFormula, cesaroHolomorphicCLM_eq_cesaroSymbolOp] using
    cesaroSymbolResolvent_eq logOneSubHolomorphic h lam hlam (by
      simpa [deriv_toFunC_logOneSubHolomorphic (by simp : ‖(0 : ℂ)‖ < 1)] using hm)

/-- Pedersen's resolvent formula on the slit disc $\mathbb{D} \setminus (-1, 0]$:
$(R(\lambda, \mathsf{C}) h)(z) = \frac{h(z)}{\lambda} +
\frac{z^{1/\lambda} (1 - z)^{-1/\lambda}}{\lambda^2}
\int_0^1 (tz)^{-1/\lambda} (1 - tz)^{1/\lambda - 1} h(tz)\,dt$. -/
theorem toFunC_cesaroResolventFormula_slit (h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 ∩ Complex.slitPlane) :
    toFunC (cesaroResolventFormula h lam hlam hm) z =
      toFunC h z / lam +
        (z ^ (1 / lam) * (1 - z) ^ (-(1 / lam)) / lam ^ 2) *
          ∫ t in (0 : ℝ)..1,
            ((t : ℂ) * z) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
              toFunC h ((t : ℂ) * z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hres := toFunC_cesaroSymbolResolvent_slit logOneSubHolomorphic h lam hlam (by
    simpa [deriv_toFunC_logOneSubHolomorphic (by simp : ‖(0 : ℂ)‖ < 1)] using hm) hz
  change toFunC (cesaroResolventFormula h lam hlam hm) z = _ at hres
  rw [hres, alemanPerssonUPow_logOneSubHolomorphic (1 / lam) hz1]
  congr 2
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [uIoc_of_le zero_le_one] at ht
  have htz1 : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
  have h1tz0 : 1 - (t : ℂ) * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one htz1
  rw [alemanPerssonUPow_logOneSubHolomorphic (1 / lam) htz1,
    deriv_toFunC_logOneSubHolomorphic htz1, mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg,
    neg_neg, ← Complex.cpow_neg_one]
  have hcomb : (1 - (t : ℂ) * z) ^ (1 / lam) * (1 - (t : ℂ) * z) ^ (-1 : ℂ) =
      (1 - (t : ℂ) * z) ^ (1 / lam - 1) := by
    rw [← Complex.cpow_add _ _ h1tz0]
    simp only [sub_eq_add_neg]
  calc ((t : ℂ) * z) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam) *
        (1 - (t : ℂ) * z) ^ (-1 : ℂ) * toFunC h ((t : ℂ) * z)
      = ((t : ℂ) * z) ^ (-(1 / lam)) *
          ((1 - (t : ℂ) * z) ^ (1 / lam) * (1 - (t : ℂ) * z) ^ (-1 : ℂ)) *
          toFunC h ((t : ℂ) * z) := by ring
    _ = ((t : ℂ) * z) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
          toFunC h ((t : ℂ) * z) := by rw [hcomb]

/-- Radial integral formula for $R(\lambda, \mathsf{C}) h$ on the entire disc $\mathbb{D}$
whenever $\mathrm{Re}(1 / \lambda) < 1$ (for instance on $\{\mathrm{Re}\,\lambda \le 0\} \setminus
\{0\}$):
$(R(\lambda, \mathsf{C}) h)(z) = \frac{h(z)}{\lambda} + \frac{(1 - z)^{-1/\lambda}}{\lambda^2}
\int_0^1 t^{-1/\lambda} (1 - tz)^{1/\lambda - 1} h(tz)\,dt$. -/
theorem toFunC_cesaroResolventFormula_radial (h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1) (hre : (1 / lam).re < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (cesaroResolventFormula h lam hlam hm) z =
      toFunC h z / lam +
        ((1 - z) ^ (-(1 / lam)) / lam ^ 2) *
          ∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * z) ^ (1 / lam - 1) *
              toFunC h ((t : ℂ) * z) := by
  let L : ℂ → ℂ := fun w ↦ toFunC (cesaroResolventFormula h lam hlam hm) w
  let R : ℂ → ℂ := fun w ↦ toFunC h w / lam +
    ((1 - w) ^ (-(1 / lam)) / lam ^ 2) *
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) * toFunC h ((t : ℂ) * w)
  have hLR_slit : ∀ w ∈ ball (0 : ℂ) 1 ∩ Complex.slitPlane, L w = R w := fun w hw ↦ by
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw.2
    rw [show L w = toFunC (cesaroResolventFormula h lam hlam hm) w from rfl,
      toFunC_cesaroResolventFormula_slit h lam hlam hm hw]
    dsimp [R]
    congr 1
    have hcon : ∫ t in (0 : ℝ)..1,
        ((t : ℂ) * w) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) * toFunC h ((t : ℂ) * w) =
        w ^ (-(1 / lam)) * ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) *
            toFunC h ((t : ℂ) * w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have ht0 : 0 < t := ht.1
      have htz0 : (t : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hw0
      have hpow : ((t : ℂ) * w) ^ (-(1 / lam)) = (t : ℂ) ^ (-(1 / lam)) * w ^ (-(1 / lam)) := by
        rw [Complex.cpow_def_of_ne_zero htz0, Complex.log_ofReal_mul ht0 hw0, add_mul,
          Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
          Complex.cpow_def_of_ne_zero hw0, Complex.ofReal_log ht0.le]
      rw [hpow]; ring
    rw [hcon]
    calc (w ^ (1 / lam) * (1 - w) ^ (-(1 / lam)) / lam ^ 2) *
          (w ^ (-(1 / lam)) * ∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) *
              toFunC h ((t : ℂ) * w))
        = (w ^ (1 / lam) * w ^ (-(1 / lam))) * ((1 - w) ^ (-(1 / lam)) / lam ^ 2) *
            ∫ t in (0 : ℝ)..1,
              (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) *
                toFunC h ((t : ℂ) * w) := by ring
      _ = ((1 - w) ^ (-(1 / lam)) / lam ^ 2) *
            ∫ t in (0 : ℝ)..1,
              (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) *
                toFunC h ((t : ℂ) * w) := by
          rw [← Complex.cpow_add _ _ hw0, add_neg_cancel, Complex.cpow_zero, one_mul]
  have hΨ : DifferentiableOn ℂ
      (fun u : ℂ ↦ Complex.exp ((1 / lam - 1) * Complex.log (1 - u)) * toFunC h u)
      (ball (0 : ℂ) 1) := by
    refine DifferentiableOn.mul ?_ (differentiableOn_toFunC h)
    intro u hu
    have hlog : DifferentiableAt ℂ (fun v : ℂ ↦ Complex.log (1 - v)) u :=
      ((differentiableAt_const 1).sub differentiableAt_id).clog
        (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hu))
    exact (hlog.const_mul _).cexp.differentiableWithinAt
  have hs : -1 < (-(1 / lam)).re := by rw [Complex.neg_re]; linarith
  have hI : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * w) ^ (1 / lam - 1) * toFunC h ((t : ℂ) * w))
      (ball (0 : ℂ) 1) := by
    refine (differentiableOn_cpow_radialIntegral hs hΨ).congr fun w hw ↦ ?_
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htw1 : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
    rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one htw1), mul_comm (1 / lam - 1)]
    ring
  have hR_diff : DifferentiableOn ℂ R (ball (0 : ℂ) 1) := by
    refine ((differentiableOn_toFunC h).div_const lam).add
      ((DifferentiableOn.div_const ?_ _).mul hI)
    intro w hw
    have hlog : DifferentiableAt ℂ (fun v : ℂ ↦ Complex.log (1 - v)) w :=
      ((differentiableAt_const 1).sub differentiableAt_id).clog
        (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hw))
    have hpow : DifferentiableAt ℂ (fun v : ℂ ↦ (1 - v) ^ (-(1 / lam))) w := by
      refine ((hlog.mul_const (-(1 / lam))).cexp).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hv)) _
    exact hpow.differentiableWithinAt
  have hfreq := frequently_real_Ioo_nhdsNE (P := fun w ↦ L w = R w) (fun x hx ↦ hLR_slit (x : ℂ)
    ⟨mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2),
      Complex.mem_slitPlane_iff.mpr (Or.inl hx.1)⟩)
  exact (analyticOnNhd_toFunC _).eqOn_of_preconnected_of_frequently_eq
    (hR_diff.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_zero_iff.mpr (by norm_num)) hfreq (mem_ball_zero_iff.mpr hz)

/-- Real-interval form of Pedersen's resolvent formula for $x \in (0, 1)$:
$(R(\lambda, \mathsf{C}) h)(x) = \frac{h(x)}{\lambda} +
\frac{x^{1/\lambda - 1} (1 - x)^{-1/\lambda}}{\lambda^2}
\int_0^x s^{-1/\lambda} (1 - s)^{1/\lambda - 1} h(s)\,ds$. -/
theorem toFunC_cesaroResolventFormula_ofReal (h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (1 / lam).re - 1) (hre : (1 / lam).re < 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    toFunC (cesaroResolventFormula h lam hlam hm) (x : ℂ) =
      toFunC h (x : ℂ) / lam +
        ((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam)) / lam ^ 2) *
          ∫ s in (0 : ℝ)..x,
            (s : ℂ) ^ (-(1 / lam)) * (1 - (s : ℂ)) ^ (1 / lam - 1) * toFunC h (s : ℂ) := by
  have hx0 : 0 < x := hx.1
  have hxnorm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx.2
  have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  rw [toFunC_cesaroResolventFormula_radial h lam hlam hm hre hxnorm]
  congr 1
  have hcongr : ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) *
        toFunC h ((t : ℂ) * (x : ℂ)) =
      (x : ℂ) ^ (1 / lam) *
        ∫ t in (0 : ℝ)..1,
          ((t : ℂ) * (x : ℂ)) ^ (-(1 / lam)) * (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) *
            toFunC h ((t : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    rw [← Complex.ofReal_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.1.le hx0.le]
    have hxpow : (x : ℂ) ^ (1 / lam) * (x : ℂ) ^ (-(1 / lam)) = 1 := by
      rw [← Complex.cpow_add _ _ hxc0, add_neg_cancel, Complex.cpow_zero]
    calc (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) *
          toFunC h ((t : ℂ) * (x : ℂ))
        = ((x : ℂ) ^ (1 / lam) * (x : ℂ) ^ (-(1 / lam))) * (t : ℂ) ^ (-(1 / lam)) *
            (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) * toFunC h ((t : ℂ) * (x : ℂ)) := by
          rw [hxpow, one_mul]
      _ = (x : ℂ) ^ (1 / lam) *
            ((t : ℂ) ^ (-(1 / lam)) * (x : ℂ) ^ (-(1 / lam)) *
              (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) * toFunC h ((t : ℂ) * (x : ℂ))) := by ring
  have hsub := mul_radialIntegral_ofReal
    (fun s : ℂ ↦ s ^ (-(1 / lam)) * (1 - s) ^ (1 / lam - 1) * toFunC h s) x
  have hpow_sub : (x : ℂ) ^ (1 / lam - 1) * (x : ℂ) = (x : ℂ) ^ (1 / lam) := by
    calc (x : ℂ) ^ (1 / lam - 1) * (x : ℂ) = (x : ℂ) ^ (1 / lam - 1) * (x : ℂ) ^ (1 : ℂ) := by
          rw [Complex.cpow_one]
      _ = (x : ℂ) ^ ((1 / lam - 1) + 1) := (Complex.cpow_add _ _ hxc0).symm
      _ = (x : ℂ) ^ (1 / lam) := by ring_nf
  calc ((1 - (x : ℂ)) ^ (-(1 / lam)) / lam ^ 2) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (-(1 / lam)) * (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) *
          toFunC h ((t : ℂ) * (x : ℂ))
      = ((1 - (x : ℂ)) ^ (-(1 / lam)) / lam ^ 2) *
          (((x : ℂ) ^ (1 / lam - 1) * (x : ℂ)) *
            ∫ t in (0 : ℝ)..1,
              ((t : ℂ) * (x : ℂ)) ^ (-(1 / lam)) * (1 - (t : ℂ) * (x : ℂ)) ^ (1 / lam - 1) *
                toFunC h ((t : ℂ) * (x : ℂ))) := by rw [hcongr, hpow_sub]
    _ = ((x : ℂ) ^ (1 / lam - 1) * (1 - (x : ℂ)) ^ (-(1 / lam)) / lam ^ 2) *
          ∫ s in (0 : ℝ)..x,
            (s : ℂ) ^ (-(1 / lam)) * (1 - (s : ℂ)) ^ (1 / lam - 1) * toFunC h (s : ℂ) := by
        rw [mul_assoc ((x : ℂ) ^ (1 / lam - 1)), hsub]; ring

end CesaroResolventFormula

end Papers.arxiv_2409_11371
