module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2402_01101.Euclidean3Model
public import Papers.arxiv_2402_01101.LpHardy
public import Papers.arxiv_2402_01101.HardyPoincare

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Formalization Notes Counterexamples (`arXiv:2402.01101v1`, Errata 1 & 2)

Provides formal, compiling Lean 4 disproofs on Euclidean $3$-space $E_3 = \mathbb{R}^3$ equipped
with its standard flat Riemannian metric (`TauCeti.riemannianVolume 𝓘(ℝ, E3) E3`), punctured domain
$\Omega = \{x \in E_3 \mid 0 < \|x\|\}$, and smooth compactly supported test functions
$\phi \in C^\infty_c(\Omega)$ for Errata 1 and 2 of `arXiv:2402.01101v1` (see
`Erratum3Counterexample` for Erratum 3):

1. **Erratum 1 (`thm2(ii)`)**: stated for $0 \leq q \leq p$, which fails
   for $0 < q < 1$ (counterexample at $p = 2, q = 1/2, C = 2, \lambda = \mu = 0, u = 0,
   \rho = \|\cdot\|$).
2. **Erratum 2 (`thm9`, `\label{01Sec2thm9-1}` & `\label{01Sec2thm9-2}`)**: both cases print
   $V^{\tau+(1-2p)(\mu-\lambda)}$ on the left-hand side and $V^{\tau+\mu-\lambda}$ on the
   right-hand side instead of $V^{\tau+\lambda-\mu}$ on both sides (counterexamples at
   $\lambda = 0, \mu = 1, C = 2, p = 2, u \equiv c, \rho(x) = e^{-c}\|x\|$ with $\alpha = -4$ and
   $\alpha = 0$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

local instance instIsContMDiffRiemannianBundleE3Errata :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

local instance instIsContinuousRiemannianBundleE3Errata :
    IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E3)) (n := ω)

section Erratum1

private noncomputable def g1 (δ r : ℝ) : ℝ :=
  Real.smoothTransition ((r - δ) / δ) * Real.smoothTransition ((1 - r) / δ) * (1 - r) ^ 2

private noncomputable def phi1 (δ : ℝ) (x : E3) : ℝ :=
  g1 δ ‖x‖

private lemma contDiff_g1 {δ : ℝ} : ContDiff ℝ ∞ (g1 δ) :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const δ))).mul ((contDiff_const.sub contDiff_id).pow 2)

private lemma g1_nonneg (δ r : ℝ) : 0 ≤ g1 δ r :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (sq_nonneg _)

private lemma g1_le_sq (δ r : ℝ) : g1 δ r ≤ (1 - r) ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _)
    ((mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _))

private lemma g1_eq_zero_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ) : g1 δ r = 0 := by
  simp [g1, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hδ.le)]

private lemma g1_eq_zero_of_one_le {δ r : ℝ} (hδ : 0 < δ) (hr : 1 ≤ r) : g1 δ r = 0 := by
  simp [g1, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hδ.le)]

private lemma g1_eq_sq_of_mem {δ r : ℝ} (hδ : 0 < δ) (h1 : 2 * δ ≤ r) (h2 : r ≤ 1 - δ) :
    g1 δ r = (1 - r) ^ 2 := by
  have ha : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
  have hb : 1 ≤ (1 - r) / δ := (one_le_div hδ).mpr (by linarith)
  simp [g1, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb]

private lemma phi1_props {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (phi1 δ) ∧
      HasCompactSupport (phi1 δ) ∧
      tsupport (phi1 δ) ⊆ {x : E3 | 0 < ‖x‖} := by
  have hcd : ContDiff ℝ ∞ (phi1 δ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ] with y hy
      exact g1_eq_zero_of_le hδ (mem_ball_zero_iff.mp hy).le
    · exact contDiff_g1.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hsub : tsupport (phi1 δ) ⊆ {x : E3 | δ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    by_contra hnot
    rw [Set.mem_ofPred_eq, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hx (g1_eq_zero_of_le hδ h1.le)
    · exact hx (g1_eq_zero_of_one_le hδ h2.le)
  refine ⟨contMDiff_iff_contDiff.mpr hcd,
    (isCompact_closedBall (0 : E3) 1).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2),
    hsub.trans fun _ hx ↦ hδ.trans_le hx.1⟩

private lemma norm_gradient_phi1_sq {δ : ℝ} (hδ : 0 < δ) (x : E3) :
    ‖gradient (phi1 δ) x‖ ^ 2 = (deriv (g1 δ) ‖x‖) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hφ0 : phi1 δ =ᶠ[𝓝 (0 : E3)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ] with y hy
      exact g1_eq_zero_of_le hδ (mem_ball_zero_iff.mp hy).le
    have hg0 : g1 δ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hδ] with r hr
      exact g1_eq_zero_of_le hδ hr.le
    rw [gradient, hφ0.fderiv_eq]
    simp [hg0.deriv_eq]
  · have hg : HasDerivAt (g1 δ) (deriv (g1 δ) ‖x‖) ‖x‖ :=
      (contDiff_g1.differentiable (by simp) _).hasDerivAt
    have hgrad : gradient (phi1 δ) x = (deriv (g1 δ) ‖x‖ / ‖x‖) • x :=
      gradient_radial_e3 hx hg
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.mpr hx),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx), sq_abs]

private lemma integral_rpow_three_halves_mul_one_sub_pow_four :
    ∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (1 - r) ^ 4 = 256 / 15015 := by
  have hf : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t _ ↦ by
    simpa [pow_one] using hasDerivAt_pow 2 t
  have hg : Continuous (fun r : ℝ ↦ r ^ (3 / 2 : ℝ) * (1 - r) ^ 4) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
      ((continuous_const.sub continuous_id).pow 4)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1) hf
    (continuous_const.mul continuous_id).continuousOn hg
  norm_num only [zero_pow, one_pow] at hsub
  rw [← hsub]
  let P (t : ℝ) : ℝ := 2 * t ^ 4 - 8 * t ^ 6 + 12 * t ^ 8 - 8 * t ^ 10 + 2 * t ^ 12
  let Q (t : ℝ) : ℝ := 2 / 5 * t ^ 5 - 8 / 7 * t ^ 7 + 4 / 3 * t ^ 9 -
    8 / 11 * t ^ 11 + 2 / 13 * t ^ 13
  have hcongr : ∫ t in (0 : ℝ)..1, ((fun r ↦ r ^ (3 / 2 : ℝ) * (1 - r) ^ 4) ∘
      fun s : ℝ ↦ s ^ 2) t * (2 * t) = ∫ t in (0 : ℝ)..1, P t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hpow : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1,
        show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [Function.comp_apply, P]; rw [hpow]; ring
  have hd (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt Q (P t) t := by
    have h1 := ((((((hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ)).sub
      ((hasDerivAt_pow 7 t).const_mul (8 / 7 : ℝ))).add
      ((hasDerivAt_pow 9 t).const_mul (4 / 3 : ℝ))).sub
      ((hasDerivAt_pow 11 t).const_mul (8 / 11 : ℝ))).add
      ((hasDerivAt_pow 13 t).const_mul (2 / 13 : ℝ)))
    convert h1 using 1; dsimp [P]; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp [Q]; norm_num

private lemma integral_sq_mul_one_sub_pow_four :
    ∫ r in (0 : ℝ)..1, r ^ 2 * (1 - r) ^ 4 = 1 / 105 := by
  let Q (r : ℝ) : ℝ := r ^ 3 / 3 - r ^ 4 + 6 / 5 * r ^ 5 - 2 / 3 * r ^ 6 + r ^ 7 / 7
  have hd (r : ℝ) (_ : r ∈ uIcc (0 : ℝ) 1) : HasDerivAt Q (r ^ 2 * (1 - r) ^ 4) r := by
    have h1 := ((((((hasDerivAt_pow 3 r).div_const (3 : ℝ)).sub (hasDerivAt_pow 4 r)).add
      ((hasDerivAt_pow 5 r).const_mul (6 / 5 : ℝ))).sub
      ((hasDerivAt_pow 6 r).const_mul (2 / 3 : ℝ))).add
      ((hasDerivAt_pow 7 r).div_const (7 : ℝ)))
    convert h1 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_pow 2).mul ((continuous_const.sub continuous_id).pow 4)).intervalIntegrable 0 1)]
  dsimp [Q]; norm_num

private lemma integral_sq_mul_two_one_sub_sq :
    ∫ r in (0 : ℝ)..1, r ^ 2 * (2 * (1 - r)) ^ 2 = 2 / 15 := by
  let Q (r : ℝ) : ℝ := 4 / 3 * r ^ 3 - 2 * r ^ 4 + 4 / 5 * r ^ 5
  have hd (r : ℝ) (_ : r ∈ uIcc (0 : ℝ) 1) : HasDerivAt Q (r ^ 2 * (2 * (1 - r)) ^ 2) r := by
    have h1 := ((((hasDerivAt_pow 3 r).const_mul (4 / 3 : ℝ)).sub
      ((hasDerivAt_pow 4 r).const_mul (2 : ℝ))).add
      ((hasDerivAt_pow 5 r).const_mul (4 / 5 : ℝ)))
    convert h1 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_pow 2).mul ((continuous_const.mul
      (continuous_const.sub continuous_id)).pow 2)).intervalIntegrable 0 1)]
  dsimp [Q]; norm_num

private lemma abs_integral_diff_le_of_eqOn (f h : ℝ → ℝ) {δ B : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hf : ContinuousOn f (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (heq : ∀ r ∈ Ioo (2 * δ) (1 - δ), f r = h r)
    (hbd1 : ∀ r ∈ Ioc 0 (2 * δ), |f r - h r| ≤ B)
    (hbd2 : ∀ r ∈ Ioc (1 - δ) 1, |f r - h r| ≤ B) :
    |(∫ r in (0 : ℝ)..1, f r) - ∫ r in (0 : ℝ)..1, h r| ≤ 3 * B * δ := by
  have h2δ : 0 ≤ 2 * δ := by linarith
  have hmid : 2 * δ ≤ 1 - δ := by linarith
  have h1δ : 1 - δ ≤ 1 := by linarith
  have hsubI : IntervalIntegrable (fun r ↦ f r - h r) volume 0 1 :=
    (hf.sub hh).intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun r ↦ f r - h r) volume 0 (2 * δ) :=
    hsubI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith))
  have hi2 : IntervalIntegrable (fun r ↦ f r - h r) volume (2 * δ) (1 - δ) :=
    hsubI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith))
  have hi3 : IntervalIntegrable (fun r ↦ f r - h r) volume (1 - δ) 1 :=
    hsubI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith))
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one)
      (hh.intervalIntegrable_of_Icc zero_le_one),
    ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hzero : ∫ r in (2 * δ)..(1 - δ), (f r - h r) = 0 := by
    rw [intervalIntegral.integral_of_le hmid,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ sub_eq_zero.mpr (heq r hr)
  rw [hzero, add_zero]
  have hb1 : ‖∫ r in (0 : ℝ)..(2 * δ), (f r - h r)‖ ≤ B * |2 * δ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
      Real.norm_eq_abs _ ▸ hbd1 r (uIoc_of_le h2δ ▸ hr)
  have hb3 : ‖∫ r in (1 - δ)..1, (f r - h r)‖ ≤ B * |1 - (1 - δ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
      Real.norm_eq_abs _ ▸ hbd2 r (uIoc_of_le h1δ ▸ hr)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2δ] at hb1
  rw [Real.norm_eq_abs, show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_nonneg hδ0.le] at hb3
  calc |(∫ r in (0 : ℝ)..(2 * δ), (f r - h r)) + ∫ r in (1 - δ)..1, (f r - h r)|
      ≤ |∫ r in (0 : ℝ)..(2 * δ), (f r - h r)| + |∫ r in (1 - δ)..1, (f r - h r)| :=
        abs_add_le _ _
    _ ≤ B * (2 * δ) + B * δ := add_le_add hb1 hb3
    _ = 3 * B * δ := by ring

private lemma deriv_g1_eq_left {δ r : ℝ} (hδ : 0 < δ) (hr : r < 1 - δ) :
    deriv (g1 δ) r =
      δ⁻¹ * deriv Real.smoothTransition ((r - δ) / δ) * (1 - r) ^ 2 +
        Real.smoothTransition ((r - δ) / δ) * (-2 * (1 - r)) := by
  have hev : g1 δ =ᶠ[𝓝 r] fun s ↦ Real.smoothTransition ((s - δ) / δ) * (1 - s) ^ 2 := by
    filter_upwards [Iio_mem_nhds hr] with s hs
    rw [mem_Iio] at hs
    have hge1 : 1 ≤ (1 - s) / δ := (one_le_div hδ).mpr (by linarith)
    simp [g1, Real.smoothTransition.one_of_one_le hge1]
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition ((s - δ) / δ))
      (deriv Real.smoothTransition ((r - δ) / δ) * δ⁻¹) r :=
    (by simpa using ((hasDerivAt_id r).sub_const δ).div_const δ :
      HasDerivAt (fun s : ℝ ↦ (s - δ) / δ) δ⁻¹ r).smoothTransition
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - r)) r := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    convert hsub.pow 2 using 1; ring
  rw [hev.deriv_eq, (hd1.fun_mul hd2).deriv]; ring

private lemma deriv_g1_eq_right {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ < r) :
    deriv (g1 δ) r =
      -δ⁻¹ * deriv Real.smoothTransition ((1 - r) / δ) * (1 - r) ^ 2 +
        Real.smoothTransition ((1 - r) / δ) * (-2 * (1 - r)) := by
  have hev : g1 δ =ᶠ[𝓝 r] fun s ↦ Real.smoothTransition ((1 - s) / δ) * (1 - s) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [mem_Ioi] at hs
    have hge1 : 1 ≤ (s - δ) / δ := (one_le_div hδ).mpr (by linarith)
    simp [g1, Real.smoothTransition.one_of_one_le hge1]
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition ((1 - s) / δ))
      (deriv Real.smoothTransition ((1 - r) / δ) * (-δ⁻¹)) r :=
    (by simpa [neg_div] using
      ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)).div_const δ :
      HasDerivAt (fun s : ℝ ↦ (1 - s) / δ) (-δ⁻¹) r).smoothTransition
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - r)) r := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    convert hsub.pow 2 using 1; ring
  rw [hev.deriv_eq, (hd1.fun_mul hd2).deriv]; ring

private lemma deriv_g1_eq_mid {δ r : ℝ} (hδ : 0 < δ) (h1 : 2 * δ < r) (h2 : r < 1 - δ) :
    deriv (g1 δ) r = -2 * (1 - r) := by
  rw [deriv_g1_eq_right hδ h1,
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith)),
    Real.smoothTransition.deriv_of_one_lt ((one_lt_div hδ).mpr (by linarith))]
  ring

private lemma erratum1_integrals_1d (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 4) :
    let μ := TauCeti.riemannianVolume 𝓘(ℝ, E3) E3
    ∫ x : E3, |phi1 δ x| ^ (2 : ℝ) / ‖x‖ ^ (1 / 2 : ℝ) ∂μ =
        e3VolConst * ∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2 ∧
      ∫ x : E3, |phi1 δ x| ^ (2 : ℝ) ∂μ =
        e3VolConst * ∫ r in (0 : ℝ)..1, r ^ 2 * (g1 δ r) ^ 2 ∧
      ∫ x : E3, ‖affineGrad 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi1 δ) x‖ ^ (2 : ℝ) ∂μ =
        e3VolConst * ∫ r in (0 : ℝ)..1, r ^ 2 * (deriv (g1 δ) r) ^ 2 := by
  rw [riemannianVolume_e3_eq_volume]
  have h1 : (fun x : E3 ↦ |phi1 δ x| ^ (2 : ℝ) / ‖x‖ ^ (1 / 2 : ℝ)) =
      fun x : E3 ↦ (g1 δ ‖x‖) ^ 2 * ‖x‖ ^ (-1 / 2 : ℝ) := by
    funext x; simp only [phi1, Real.rpow_two, sq_abs]
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg x), show -(1 / 2 : ℝ) = -1 / 2 by ring]
  have h2 : (fun x : E3 ↦ |phi1 δ x| ^ (2 : ℝ)) = fun x : E3 ↦ (g1 δ ‖x‖) ^ 2 := by
    funext x; simp [phi1, sq_abs]
  have h3 : (fun x : E3 ↦ ‖affineGrad 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi1 δ) x‖ ^ (2 : ℝ)) =
      fun x : E3 ↦ (deriv (g1 δ) ‖x‖) ^ 2 := by
    funext x
    rw [affineGrad_zero_params, TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl,
      Real.rpow_two, norm_gradient_phi1_sq hδ x]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, integral_radial_e3 (g := fun r ↦ (g1 δ r) ^ 2 * r ^ (-1 / 2 : ℝ)) zero_le_one
      fun r hr ↦ by rw [g1_eq_zero_of_one_le hδ hr, zero_pow two_ne_zero, zero_mul]]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hr
    calc r ^ 2 * ((g1 δ r) ^ 2 * r ^ (-1 / 2 : ℝ))
        = (r ^ (2 : ℝ) * r ^ (-1 / 2 : ℝ)) * (g1 δ r) ^ 2 := by
            rw [Real.rpow_two]; ring
      _ = r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2 := by
            rw [← Real.rpow_add hr.1]; congr 2; norm_num
  · rw [h2, integral_radial_e3 (g := fun r ↦ (g1 δ r) ^ 2) zero_le_one
      fun r hr ↦ by rw [g1_eq_zero_of_one_le hδ hr, zero_pow two_ne_zero]]
  · rw [h3, integral_radial_e3 (g := fun r ↦ (deriv (g1 δ) r) ^ 2) zero_le_one fun r hr ↦ ?_]
    rcases eq_or_lt_of_le (hr : 1 ≤ r) with rfl | hlt
    · rw [deriv_g1_eq_right hδ (by linarith)]; simp
    · have hev : g1 δ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hlt] with s hs; exact g1_eq_zero_of_one_le hδ hs.le
      simp [hev.deriv_eq]

private lemma erratum1_exists_delta :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 4),
      ((4 / 5 : ℝ) ^ 2 *
        (∫ r in (0 : ℝ)..1, r ^ 2 * (deriv (g1 δ) r) ^ 2) *
        (∫ r in (0 : ℝ)..1, r ^ 2 * (g1 δ r) ^ 2) ^ 3) <
      (∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2) ^ 4 := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let B : ℝ := (2 * M + 2) ^ 2 + 4
  let f12 (δ : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2
  let f0 (δ : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, r ^ 2 * (g1 δ r) ^ 2
  let fg (δ : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, r ^ 2 * (deriv (g1 δ) r) ^ 2
  have hg4 (δ r : ℝ) : (g1 δ r) ^ 2 ≤ (1 - r) ^ 4 := by
    simpa [show ((1 - r) ^ 2) ^ 2 = (1 - r) ^ 4 by ring] using
      pow_le_pow_left₀ (g1_nonneg δ r) (g1_le_sq δ r) 2
  have hb12 : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), |f12 δ - 256 / 15015| ≤ 3 * 1 * δ := by
    intro δ ⟨hδ0, hδ1⟩
    dsimp only [f12]; rw [← integral_rpow_three_halves_mul_one_sub_pow_four]
    refine abs_integral_diff_le_of_eqOn (fun r ↦ r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2)
      (fun r ↦ r ^ (3 / 2 : ℝ) * (1 - r) ^ 4) hδ0 hδ1 ?_ ?_
      (fun r hr ↦ by rw [g1_eq_sq_of_mem hδ0 hr.1.le hr.2.le]; ring)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · exact ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
        (contDiff_g1.continuous.pow 2)).continuousOn
    · exact ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).mul
        ((continuous_const.sub continuous_id).pow 4)).continuousOn
    all_goals
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hr1 : r ≤ 1 := hr.2.trans (by linarith)
      have hrpn : 0 ≤ r ^ (3 / 2 : ℝ) := Real.rpow_nonneg hr0 _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hg4 δ r) hrpn))]
      exact (sub_le_self _ (mul_nonneg hrpn (sq_nonneg _))).trans
        (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hr1) 4)
          (Real.rpow_le_one hr0 hr1 (by norm_num)) |>.trans
          (pow_le_one₀ (sub_nonneg.mpr hr1) (by linarith)))
  have hb0 : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), |f0 δ - 1 / 105| ≤ 3 * 1 * δ := by
    intro δ ⟨hδ0, hδ1⟩
    dsimp only [f0]; rw [← integral_sq_mul_one_sub_pow_four]
    refine abs_integral_diff_le_of_eqOn (fun r ↦ r ^ 2 * (g1 δ r) ^ 2)
      (fun r ↦ r ^ 2 * (1 - r) ^ 4) hδ0 hδ1 ?_ ?_
      (fun r hr ↦ by rw [g1_eq_sq_of_mem hδ0 hr.1.le hr.2.le]; ring)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · exact ((continuous_pow 2).mul (contDiff_g1.continuous.pow 2)).continuousOn
    · exact ((continuous_pow 2).mul ((continuous_const.sub continuous_id).pow 4)).continuousOn
    all_goals
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hr1 : r ≤ 1 := hr.2.trans (by linarith)
      rw [abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hg4 δ r) (sq_nonneg _)))]
      exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        ((mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hr1) 4)
          (pow_le_one₀ hr0 hr1)).trans (pow_le_one₀ (sub_nonneg.mpr hr1) (by linarith)))
  have hbg : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), |fg δ - 2 / 15| ≤ 3 * B * δ := by
    intro δ ⟨hδ0, hδ1⟩
    dsimp only [fg]; rw [← integral_sq_mul_two_one_sub_sq]
    refine abs_integral_diff_le_of_eqOn (fun r ↦ r ^ 2 * (deriv (g1 δ) r) ^ 2)
      (fun r ↦ r ^ 2 * (2 * (1 - r)) ^ 2) hδ0 hδ1 ?_ ?_
      (fun r hr ↦ by rw [deriv_g1_eq_mid hδ0 hr.1 hr.2]; ring) ?_ ?_
    · exact ((continuous_pow 2).mul ((contDiff_g1.continuous_deriv (by simp)).pow 2)).continuousOn
    · exact ((continuous_pow 2).mul
        ((continuous_const.mul (continuous_const.sub continuous_id)).pow 2)).continuousOn
    · intro r ⟨hr0, hr2δ⟩
      have hr1 : r ≤ 1 := hr2δ.trans (by linarith)
      have hsq4 : r ^ 2 * (2 * (1 - r)) ^ 2 ≤ 4 := by
        have h1r : (1 - r) ^ 2 ≤ 1 := by nlinarith
        nlinarith [pow_le_one₀ (n := 2) hr0.le hr1]
      have hst := Real.norm_eq_abs (deriv Real.smoothTransition ((r - δ) / δ)) ▸ hM ((r - δ) / δ)
      have hnormd : |r * deriv (g1 δ) r| ≤ 2 * M + 2 := by
        rw [deriv_g1_eq_left hδ0 (by linarith), abs_mul, abs_of_pos hr0]
        have h1 : |δ⁻¹ * deriv Real.smoothTransition ((r - δ) / δ) * (1 - r) ^ 2| ≤ δ⁻¹ * M := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ0), abs_of_nonneg (sq_nonneg (1 - r))]
          calc δ⁻¹ * |deriv Real.smoothTransition ((r - δ) / δ)| * (1 - r) ^ 2
              ≤ δ⁻¹ * M * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_left hst (inv_pos.mpr hδ0).le)
                (by nlinarith) (sq_nonneg _) (by positivity)
            _ = δ⁻¹ * M := mul_one _
        have h2 : |Real.smoothTransition ((r - δ) / δ) * (-2 * (1 - r))| ≤ 2 := by
          calc |Real.smoothTransition ((r - δ) / δ) * (-2 * (1 - r))|
              = Real.smoothTransition ((r - δ) / δ) * (2 * (1 - r)) := by
                rw [abs_mul, abs_mul, abs_neg, abs_two,
                  abs_of_nonneg (Real.smoothTransition.nonneg _),
                  abs_of_nonneg (show 0 ≤ 1 - r by linarith)]
            _ ≤ 1 * 2 := mul_le_mul (Real.smoothTransition.le_one _)
                (by linarith) (by linarith) zero_le_one
            _ = 2 := one_mul 2
        have hsum : |δ⁻¹ * deriv Real.smoothTransition ((r - δ) / δ) * (1 - r) ^ 2 +
            Real.smoothTransition ((r - δ) / δ) * (-2 * (1 - r))| ≤ δ⁻¹ * M + 2 :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
        calc r * |δ⁻¹ * deriv Real.smoothTransition ((r - δ) / δ) * (1 - r) ^ 2 +
              Real.smoothTransition ((r - δ) / δ) * (-2 * (1 - r))|
            ≤ r * (δ⁻¹ * M + 2) := mul_le_mul_of_nonneg_left hsum hr0.le
          _ ≤ (2 * δ) * (δ⁻¹ * M + 2) := mul_le_mul_of_nonneg_right hr2δ (by positivity)
          _ = 2 * M + 4 * δ := by field_simp [hδ0.ne']; ring
          _ ≤ 2 * M + 2 := by linarith
      have hterm1 : r ^ 2 * (deriv (g1 δ) r) ^ 2 ≤ (2 * M + 2) ^ 2 := by
        calc r ^ 2 * (deriv (g1 δ) r) ^ 2 = |r * deriv (g1 δ) r| ^ 2 := by rw [sq_abs]; ring
          _ ≤ (2 * M + 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnormd 2
      rw [abs_sub_le_iff]
      have hnn1 : 0 ≤ r ^ 2 * (deriv (g1 δ) r) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hnn2 : 0 ≤ r ^ 2 * (2 * (1 - r)) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      constructor <;> dsimp only [B] <;> linarith
    · intro r ⟨hr1δ, hr1⟩
      have hr0 : 0 ≤ r := by linarith
      have hsq4 : r ^ 2 * (2 * (1 - r)) ^ 2 ≤ 4 := by
        have h1r : (1 - r) ^ 2 ≤ 1 := by nlinarith
        nlinarith [pow_le_one₀ (n := 2) hr0 hr1]
      have hst := Real.norm_eq_abs (deriv Real.smoothTransition ((1 - r) / δ)) ▸ hM ((1 - r) / δ)
      have hnormd : |deriv (g1 δ) r| ≤ 2 * M + 2 := by
        rw [deriv_g1_eq_right hδ0 (by linarith)]
        have h1 : |-δ⁻¹ * deriv Real.smoothTransition ((1 - r) / δ) * (1 - r) ^ 2| ≤ M := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ0),
            abs_of_nonneg (sq_nonneg (1 - r))]
          calc δ⁻¹ * |deriv Real.smoothTransition ((1 - r) / δ)| * (1 - r) ^ 2
              ≤ δ⁻¹ * M * δ ^ 2 := mul_le_mul
                (mul_le_mul_of_nonneg_left hst (inv_pos.mpr hδ0).le)
                (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (by positivity)
            _ = M * δ := by field_simp [hδ0.ne']
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith) hM0
            _ = M := mul_one M
        have h2 : |Real.smoothTransition ((1 - r) / δ) * (-2 * (1 - r))| ≤ 2 := by
          calc |Real.smoothTransition ((1 - r) / δ) * (-2 * (1 - r))|
              = Real.smoothTransition ((1 - r) / δ) * (2 * (1 - r)) := by
                rw [abs_mul, abs_mul, abs_neg, abs_two,
                  abs_of_nonneg (Real.smoothTransition.nonneg _),
                  abs_of_nonneg (show 0 ≤ 1 - r by linarith)]
            _ ≤ 1 * 2 := mul_le_mul (Real.smoothTransition.le_one _)
                (by linarith) (by linarith) zero_le_one
            _ = 2 := one_mul 2
        exact (abs_add_le _ _).trans (by linarith [add_le_add h1 h2])
      have hterm1 : r ^ 2 * (deriv (g1 δ) r) ^ 2 ≤ (2 * M + 2) ^ 2 := by
        calc r ^ 2 * (deriv (g1 δ) r) ^ 2
            ≤ 1 * |deriv (g1 δ) r| ^ 2 := by
              rw [sq_abs]; exact mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) (sq_nonneg _)
          _ ≤ 1 * (2 * M + 2) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) hnormd 2) zero_le_one
          _ = (2 * M + 2) ^ 2 := one_mul _
      rw [abs_sub_le_iff]
      have hnn1 : 0 ≤ r ^ 2 * (deriv (g1 δ) r) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hnn2 : 0 ≤ r ^ 2 * (2 * (1 - r)) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      constructor <;> dsimp only [B] <;> linarith
  have htend (F : ℝ → ℝ) (L C : ℝ) (hb : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), |F δ - L| ≤ C * δ) :
      Tendsto F (𝓝[>] 0) (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmul : Tendsto (fun x : ℝ ↦ C * x) (𝓝[>] 0) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hmul
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with δ h1 h2
    exact Real.norm_eq_abs _ ▸ hb δ ⟨h1, h2⟩
  have ht_diff := ((htend f12 (256 / 15015) 3 (by simpa using hb12)).pow 4).sub
    (((tendsto_const_nhds (x := (4 / 5 : ℝ) ^ 2)).mul (htend fg (2 / 15) (3 * B) hbg)).mul
      ((htend f0 (1 / 105) 3 (by simpa using hb0)).pow 3))
  have hstrict : (0 : ℝ) < (256 / 15015 : ℝ) ^ 4 - (4 / 5 : ℝ) ^ 2 * (2 / 15) * (1 / 105) ^ 3 := by
    norm_num
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1 / 4) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with δ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hpos, hmem⟩ := ((ht_diff.eventually (lt_mem_nhds hstrict)).and hIoo).exists
  exact ⟨δ, hmem, sub_pos.mp hpos⟩

/-- **Erratum 1 counterexample (`thm2(ii)`, `main.tex:481, 492-499`)**:
for `lam = 0`, `mu = 0`, `u = 0`, `ρ = ‖·‖`, `C = 2`, `p = 2`, `q = 1/2` on `E3 = ℝ³` with
`Ω = {x : E3 | 0 < ‖x‖}`, all standing and local hypotheses of `thm2(ii)` hold (`1 < p`,
`0 ≤ q ≤ p`, `0 < C`, `0 < C + 1 - q`, `|∇^D ρ| = 1`, `Δ^D ρ ≥ (C/ρ) V^{λ-μ}`), yet there
exists a smooth compactly supported test function `φ ∈ C^∞_c(Ω)` for which the inequality fails
strictly. -/
theorem thm2_ge_counterexample_on_euclidean3 :
    let I := 𝓘(ℝ, E3)
    let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
    let u : E3 → ℝ := fun _ ↦ 0
    let ρ : E3 → ℝ := fun x ↦ ‖x‖
    let lam : ℝ := 0
    let mu : ℝ := 0
    let p : ℝ := 2
    let q : ℝ := 1 / 2
    let C : ℝ := 2
    (1 < p ∧ 0 ≤ q ∧ q ≤ p ∧ 0 < C ∧ 0 < C + 1 - q) ∧
      ContMDiff I 𝓘(ℝ) ∞ u ∧ ContMDiffOn I 𝓘(ℝ) ∞ ρ Ω ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      (∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1) ∧
      IsWeakAffineLaplacianGe I lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω ∧
      ∃ φ : E3 → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
        (p / (C + 1 - q)) ^ q *
            (∫ x, ‖affineGrad I lam mu u φ x‖ ^ p *
              Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
              ∂TauCeti.riemannianVolume I E3) ^ (q / p) *
            (∫ x, |φ x| ^ p * Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
              ∂TauCeti.riemannianVolume I E3) ^ ((p - q) / p) <
          ∫ x, |φ x| ^ p / ρ x ^ q *
            Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
            ∂TauCeti.riemannianVolume I E3 := by
  intro I Ω u ρ lam mu p q C
  obtain ⟨hu, hρ, hρnn, hρpos, hgrad1, _, _, hΔ⟩ := rho_scale_witness 0 0 0
  have hρ_eq : (fun x : E3 ↦ Real.exp ((0 - 0) * 0) * ‖x‖) = ρ := by ext x; simp [ρ]
  rw [hρ_eq] at hρ hρnn hρpos hgrad1 hΔ
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hu, hρ, hρnn, hρpos, hgrad1, hΔ, ?_⟩
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hstrict1d⟩ := erratum1_exists_delta
  obtain ⟨hφ, hφc, hφsupp⟩ := phi1_props hδ0
  refine ⟨phi1 δ, hφ, hφc, hφsupp, ?_⟩
  obtain ⟨hI12, hI0, hG⟩ := erratum1_integrals_1d δ hδ0 hδ1
  have hI12_nn : 0 ≤ ∫ x, |phi1 δ x| ^ p / ρ x ^ q *
      Real.exp ((affineTau E3 lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I E3 :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.exp_pos _).le
  have hG_nn : 0 ≤ ∫ x, ‖affineGrad I lam mu u (phi1 δ) x‖ ^ p *
      Real.exp ((affineTau E3 lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I E3 :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.exp_pos _).le
  have hI0_nn : 0 ≤ ∫ x, |phi1 δ x| ^ p *
      Real.exp ((affineTau E3 lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I E3 :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.exp_pos _).le
  by_contra hle
  rw [not_lt] at hle
  have hpow4 := pow_le_pow_left₀ hI12_nn hle 4
  have hcq : ((p / (C + 1 - q)) ^ q) ^ 4 = (4 / 5 : ℝ) ^ 2 := by
    rw [show p / (C + 1 - q) = 4 / 5 by norm_num [p, C, q],
      ← Real.rpow_natCast ((4 / 5 : ℝ) ^ q) 4, ← Real.rpow_mul (by norm_num)]
    norm_num [q]
  have hgp : ((∫ x, ‖affineGrad I lam mu u (phi1 δ) x‖ ^ p *
        Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I E3) ^ (q / p)) ^ 4 =
      ∫ x, ‖affineGrad I lam mu u (phi1 δ) x‖ ^ p *
        Real.exp ((affineTau E3 lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I E3 := by
    rw [← Real.rpow_natCast (_ ^ (q / p)) 4, ← Real.rpow_mul hG_nn]
    norm_num [q, p]
  have hi0p : ((∫ x, |phi1 δ x| ^ p * Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I E3) ^ ((p - q) / p)) ^ 4 =
      (∫ x, |phi1 δ x| ^ p * Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I E3) ^ 3 := by
    rw [← Real.rpow_natCast (_ ^ ((p - q) / p)) 4, ← Real.rpow_mul hI0_nn]
    norm_num [q, p]
  rw [mul_pow, mul_pow, hcq, hgp, hi0p] at hpow4
  simp only [u, mul_zero, Real.exp_zero, mul_one, ρ, p, q, lam, mu] at hpow4
  rw [hI12, hG, hI0] at hpow4
  have hc4 : (0 : ℝ) < e3VolConst ^ 4 := pow_pos e3VolConst_pos 4
  have hscaled : (e3VolConst ^ 4) * ((∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2) ^ 4) ≤
      (e3VolConst ^ 4) * ((4 / 5 : ℝ) ^ 2 * (∫ r in (0 : ℝ)..1, r ^ 2 * (deriv (g1 δ) r) ^ 2) *
        (∫ r in (0 : ℝ)..1, r ^ 2 * (g1 δ r) ^ 2) ^ 3) := by
    calc (e3VolConst ^ 4) * ((∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2) ^ 4)
        = (e3VolConst * ∫ r in (0 : ℝ)..1, r ^ (3 / 2 : ℝ) * (g1 δ r) ^ 2) ^ 4 := by ring
      _ ≤ (4 / 5 : ℝ) ^ 2 * (e3VolConst * ∫ r in (0 : ℝ)..1, r ^ 2 * (deriv (g1 δ) r) ^ 2) *
            (e3VolConst * ∫ r in (0 : ℝ)..1, r ^ 2 * (g1 δ r) ^ 2) ^ 3 := hpow4
      _ = _ := by ring
  linarith [mul_lt_mul_of_pos_left hstrict1d hc4]

/-- The unrestricted `0 ≤ q ≤ p` statement of `thm2(ii)` is false. -/
theorem thm2_ge_unrestricted_q_false :
    ¬ (∀ (lam mu p q C : ℝ) {Ω : Set E3}, IsOpen Ω →
      ∀ {u ρ φ : E3 → ℝ}, 1 < p → 0 ≤ q → q ≤ p → 0 < C → 0 < C + 1 - q →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ ρ Ω →
      (∀ x, 0 ≤ ρ x) → (∀ x ∈ Ω, 0 < ρ x) →
      (∀ x ∈ Ω, ‖affineGrad 𝓘(ℝ, E3) lam mu u ρ x‖ = 1) →
      IsWeakAffineLaplacianGe 𝓘(ℝ, E3) lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, |φ x| ^ p / ρ x ^ q *
          Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 ≤
        (p / (C + 1 - q)) ^ q *
          (∫ x, ‖affineGrad 𝓘(ℝ, E3) lam mu u φ x‖ ^ p *
            Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3) ^ (q / p) *
          (∫ x, |φ x| ^ p * Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3) ^ ((p - q) / p)) := by
  intro hall
  obtain ⟨⟨hp, hq0, hqp, hC, hK⟩, hu, hρ, hρnn, hρpos, hgrad1, hΔ, φ, hφ, hφc, hφsupp, hlt⟩ :=
    thm2_ge_counterexample_on_euclidean3
  exact (not_le_of_gt hlt)
    (hall 0 0 2 (1 / 2) 2 isOpen_omega3 (φ := φ) hp hq0 hqp hC hK hu hρ hρnn hρpos hgrad1 hΔ
      hφ hφc hφsupp)

end Erratum1

section Erratum2

private lemma thm9_printed_counterexample_aux (α K : ℝ) (hK : 0 < K) :
    ∃ (c : ℝ) (φ : E3 → ℝ),
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun _ : E3 ↦ c) ∧
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ Real.exp (-c) * ‖x‖) {x : E3 | 0 < ‖x‖} ∧
        (∀ x : E3, 0 ≤ Real.exp (-c) * ‖x‖) ∧
        (∀ x ∈ ({x : E3 | 0 < ‖x‖} : Set E3), 0 < Real.exp (-c) * ‖x‖) ∧
        (∀ x ∈ ({x : E3 | 0 < ‖x‖} : Set E3),
          ‖affineGrad 𝓘(ℝ, E3) 0 1 (fun _ : E3 ↦ c) (fun y : E3 ↦ Real.exp (-c) * ‖y‖) x‖ = 1) ∧
        IsWeakAffineLaplacianLe 𝓘(ℝ, E3) 0 1 (fun _ : E3 ↦ c) (fun x : E3 ↦ Real.exp (-c) * ‖x‖)
          (fun x ↦ (2 : ℝ) / (Real.exp (-c) * ‖x‖) * Real.exp ((0 - 1) * c))
          {x : E3 | 0 < ‖x‖} ∧
        IsWeakAffineLaplacianGe 𝓘(ℝ, E3) 0 1 (fun _ : E3 ↦ c) (fun x : E3 ↦ Real.exp (-c) * ‖x‖)
          (fun x ↦ (2 : ℝ) / (Real.exp (-c) * ‖x‖) * Real.exp ((0 - 1) * c))
          {x : E3 | 0 < ‖x‖} ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ {x : E3 | 0 < ‖x‖} ∧
        ∫ x, (Real.exp (-c) * ‖x‖) ^ (α + 2) *
            |inner ℝ
              (affineGrad 𝓘(ℝ, E3) 0 1 (fun _ : E3 ↦ c) (fun y : E3 ↦ Real.exp (-c) * ‖y‖) x)
              (affineGrad 𝓘(ℝ, E3) 0 1 (fun _ : E3 ↦ c) φ x)| ^ (2 : ℝ) *
            Real.exp ((affineTau E3 0 1 + (1 - 2 * 2) * (1 - 0)) * c)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 <
          K * ∫ x, (Real.exp (-c) * ‖x‖) ^ α * |φ x| ^ (2 : ℝ) *
            Real.exp ((affineTau E3 0 1 + 1 - 0) * c) ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 := by
  let I := 𝓘(ℝ, E3)
  let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
  let x0 : E3 := EuclideanSpace.single (0 : Fin 3) (2 : ℝ)
  let b : ContDiffBump x0 := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : E3 → ℝ := b
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_iff_contDiff.mpr b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport
  have hx0_norm : ‖x0‖ = 2 := by simp [x0]
  have hφsupp : tsupport φ ⊆ Ω := by
    intro x hx
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
    have hx' : ‖x - x0‖ ≤ 1 / 2 := hx
    change 0 < ‖x‖
    have htri : ‖x0‖ - ‖x‖ ≤ ‖x0 - x‖ := norm_sub_norm_le x0 x
    rw [norm_sub_rev] at htri
    linarith
  let A : ℝ := ∫ x : E3, ‖x‖ ^ (α + 2) *
    |inner ℝ (gradient (fun y : E3 ↦ ‖y‖) x) (gradient φ x)| ^ 2 ∂volume
  let B : ℝ := ∫ x : E3, ‖x‖ ^ α * |φ x| ^ 2 ∂volume
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (sq_nonneg _)
  have hB_cont : Continuous (fun x : E3 ↦ ‖x‖ ^ α * |φ x| ^ 2) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ tsupport φ
    · have hx0 : ‖x‖ ≠ 0 := (hφsupp hx).ne'
      exact ((continuous_norm.continuousAt.rpow_const (Or.inl hx0)).mul
        (b.continuous.continuousAt.abs.pow 2))
    · refine (continuousAt_const : ContinuousAt (fun _ : E3 ↦ (0 : ℝ)) x).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp [φ, image_eq_zero_of_notMem_tsupport hy]
  have hB_cs : HasCompactSupport (fun x : E3 ↦ ‖x‖ ^ α * |φ x| ^ 2) :=
    (HasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ 2) hφc (by simp)).mul_left
  have hB_pos : 0 < B := by
    refine integral_pos_of_continuous_nonneg hB_cont hB_cs
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) ⟨x0, ?_⟩
    have hx1 : φ x0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    rw [hx1, hx0_norm]
    positivity
  let c : ℝ := max 0 (Real.log ((A + 1) / (K * B)) / 4)
  let u : E3 → ℝ := fun _ ↦ c
  let ρ : E3 → ℝ := fun x ↦ Real.exp (-c) * ‖x‖
  refine ⟨c, φ, ?_⟩
  obtain ⟨hu, hρ, hρnn, hρpos, hgrad1, _, hΔle, hΔge⟩ := rho_scale_witness 0 1 c
  have hρ_eq : (fun x : E3 ↦ Real.exp ((0 - 1) * c) * ‖x‖) = ρ := by
    ext x; simp [ρ]
  rw [hρ_eq] at hρ hρnn hρpos hgrad1 hΔle hΔge
  refine ⟨hu, hρ, hρnn, hρpos, hgrad1, hΔle, hΔge, hφ, hφc, hφsupp, ?_⟩
  have htau : affineTau E3 0 1 = 1 := by simp [affineTau_def]
  have hlhs_eq : ∫ x, ρ x ^ (α + 2) *
      |inner ℝ (affineGrad I 0 1 u ρ x) (affineGrad I 0 1 u φ x)| ^ (2 : ℝ) *
      Real.exp ((affineTau E3 0 1 + (1 - 2 * 2) * (1 - 0)) * u x)
      ∂TauCeti.riemannianVolume I E3 = Real.exp (-(α + 2) * c) * A := by
    rw [riemannianVolume_e3_eq_volume, ← integral_const_mul]
    congr 1; ext x
    by_cases hx : x ∈ Ω
    · have hxp : 0 < ‖x‖ := hx
      have hinn : inner ℝ (affineGrad I 0 1 u ρ x) (affineGrad I 0 1 u φ x) =
          Real.exp c * inner ℝ (gradient (fun y : E3 ↦ ‖y‖) x) (gradient φ x) := by
        rw [inner_affineGrad, inner_mgradient_e3,
          show ρ = Real.exp (-c) • fun y : E3 ↦ ‖y‖ from rfl,
          TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, real_inner_smul_left]
        dsimp [u]
        rw [← mul_assoc, ← Real.exp_add]
        congr 1; ring_nf
      rw [hinn, abs_mul, abs_of_pos (Real.exp_pos c),
        Real.rpow_two, mul_pow, Real.mul_rpow (Real.exp_pos _).le hxp.le,
        ← Real.exp_mul, ← Real.exp_nat_mul]
      dsimp [u]; rw [htau]
      calc (Real.exp (-c * (α + 2)) * ‖x‖ ^ (α + 2)) *
            (Real.exp (2 * c) * |inner ℝ (gradient (fun y ↦ ‖y‖) x) (gradient φ x)| ^ 2) *
            Real.exp ((1 + (1 - 2 * 2) * (1 - 0)) * c)
          = (Real.exp (-c * (α + 2)) * (Real.exp (2 * c) * Real.exp (-2 * c))) *
              (‖x‖ ^ (α + 2) * |inner ℝ (gradient (fun y ↦ ‖y‖) x) (gradient φ x)| ^ 2) := by
              ring_nf
        _ = Real.exp (-(α + 2) * c) *
              (‖x‖ ^ (α + 2) * |inner ℝ (gradient (fun y ↦ ‖y‖) x) (gradient φ x)| ^ 2) := by
              rw [← Real.exp_add, show 2 * c + -2 * c = 0 by ring, Real.exp_zero, mul_one]; ring_nf
    · have hmg : affineGrad I 0 1 u φ x = 0 :=
        affineGrad_eq_zero_of_notMem_tsupport 0 1 u fun h ↦ hx (hφsupp h)
      have hg0 : gradient φ x = 0 := by
        rw [← TauCeti.Manifold.mgradient_eq_gradient_of_eq (F := E3) rfl]
        exact mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [hmg, hg0]
  have hrhs_eq : ∫ x, ρ x ^ α * |φ x| ^ (2 : ℝ) *
      Real.exp ((affineTau E3 0 1 + 1 - 0) * u x) ∂TauCeti.riemannianVolume I E3 =
      Real.exp ((2 - α) * c) * B := by
    rw [riemannianVolume_e3_eq_volume, ← integral_const_mul]
    congr 1; ext x
    by_cases hx : x ∈ Ω
    · have hxp : 0 < ‖x‖ := hx
      rw [Real.rpow_two, Real.mul_rpow (Real.exp_pos _).le hxp.le, ← Real.exp_mul]
      dsimp [u]; rw [htau]
      have hexp : Real.exp (-c * α) * Real.exp ((1 + 1 - 0) * c) = Real.exp ((2 - α) * c) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (-c * α) * ‖x‖ ^ α) * |φ x| ^ 2 * Real.exp ((1 + 1 - 0) * c)
          = (Real.exp (-c * α) * Real.exp ((1 + 1 - 0) * c)) * (‖x‖ ^ α * |φ x| ^ 2) := by ring
        _ = Real.exp ((2 - α) * c) * (‖x‖ ^ α * |φ x| ^ 2) := by rw [hexp]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [hφ0]
  rw [hlhs_eq, hrhs_eq]
  have hc4 : Real.log ((A + 1) / (K * B)) ≤ 4 * c := by
    have h := le_max_right (0 : ℝ) (Real.log ((A + 1) / (K * B)) / 4)
    change Real.log ((A + 1) / (K * B)) / 4 ≤ c at h
    linarith
  have hexp4 : (A + 1) / (K * B) ≤ Real.exp (4 * c) := by
    calc (A + 1) / (K * B) = Real.exp (Real.log ((A + 1) / (K * B))) :=
          (Real.exp_log (div_pos (by linarith) (mul_pos hK hB_pos))).symm
      _ ≤ Real.exp (4 * c) := Real.exp_le_exp.mpr hc4
  have hAB : A < Real.exp (4 * c) * (K * B) := by
    have := (div_le_iff₀ (mul_pos hK hB_pos)).mp hexp4
    linarith
  have hmul := mul_lt_mul_of_pos_left hAB (Real.exp_pos (-(α + 2) * c))
  have hexp_rhs : Real.exp (-(α + 2) * c) * (Real.exp (4 * c) * (K * B)) =
      K * (Real.exp ((2 - α) * c) * B) := by
    have h1 : Real.exp (-(α + 2) * c) * Real.exp (4 * c) = Real.exp ((2 - α) * c) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(α + 2) * c) * (Real.exp (4 * c) * (K * B))
        = (Real.exp (-(α + 2) * c) * Real.exp (4 * c)) * (K * B) := by ring
      _ = Real.exp ((2 - α) * c) * (K * B) := by rw [h1]
      _ = K * (Real.exp ((2 - α) * c) * B) := by ring
  linarith [hexp_rhs]

/-- **Erratum 2 counterexample (`thm9(i)`, `main.tex:1083-1094`)**:
the printed weights `V^{τ + (1 - 2p)(μ - λ)}` (left) and `V^{τ + μ - λ}` (right) fail at
`lam = 0`, `mu = 1`, `C = 2`, `p = 2`, `α = -4`, `u ≡ c`, `ρ(x) = exp(-c)‖x‖` for large `c`. -/
theorem thm9_le_printed_counterexample_on_euclidean3 :
    let I := 𝓘(ℝ, E3)
    let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
    let lam : ℝ := 0
    let mu : ℝ := 1
    let α : ℝ := -4
    let p : ℝ := 2
    let C : ℝ := 2
    (1 < p ∧ 0 < C ∧ C + α + 1 < 0) ∧
      ∃ (c : ℝ) (φ : E3 → ℝ),
        let u : E3 → ℝ := fun _ ↦ c
        let ρ : E3 → ℝ := fun x ↦ Real.exp (-c) * ‖x‖
        ContMDiff I 𝓘(ℝ) ∞ u ∧ ContMDiffOn I 𝓘(ℝ) ∞ ρ Ω ∧
          (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
          (∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1) ∧
          IsWeakAffineLaplacianLe I lam mu u ρ
            (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω ∧
          ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          ∫ x, ρ x ^ (α + p) *
              |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
              Real.exp ((affineTau E3 lam mu + (1 - 2 * p) * (mu - lam)) * u x)
              ∂TauCeti.riemannianVolume I E3 <
            (|C + α + 1| / p) ^ p *
              ∫ x, ρ x ^ α * |φ x| ^ p *
                Real.exp ((affineTau E3 lam mu + mu - lam) * u x)
                ∂TauCeti.riemannianVolume I E3 := by
  intro I Ω lam mu α p C
  obtain ⟨c, φ, hu, hρ, hρnn, hρpos, hgrad1, hΔle, _, hφ, hφc, hφsupp, hlt⟩ :=
    thm9_printed_counterexample_aux (-4) ((|(2 : ℝ) + (-4) + 1| / 2) ^ (2 : ℝ)) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, c, φ, hu, hρ, hρnn, hρpos, hgrad1, hΔle,
    hφ, hφc, hφsupp, ?_⟩
  simpa [lam, mu, α, p, C] using hlt

/-- The printed weight formula of `thm9(i)` is false. -/
theorem thm9_le_printed_weights_false :
    ¬ (∀ (lam mu α p C : ℝ) {Ω : Set E3}, IsOpen Ω →
      ∀ {u ρ φ : E3 → ℝ}, 1 < p → 0 < C → C + α + 1 < 0 →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ ρ Ω →
      (∀ x, 0 ≤ ρ x) → (∀ x ∈ Ω, 0 < ρ x) →
      (∀ x ∈ Ω, ‖affineGrad 𝓘(ℝ, E3) lam mu u ρ x‖ = 1) →
      IsWeakAffineLaplacianLe 𝓘(ℝ, E3) lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (|C + α + 1| / p) ^ p *
          ∫ x, ρ x ^ α * |φ x| ^ p *
            Real.exp ((affineTau E3 lam mu + mu - lam) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 ≤
        ∫ x, ρ x ^ (α + p) *
            |inner ℝ (affineGrad 𝓘(ℝ, E3) lam mu u ρ x)
              (affineGrad 𝓘(ℝ, E3) lam mu u φ x)| ^ p *
            Real.exp ((affineTau E3 lam mu + (1 - 2 * p) * (mu - lam)) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3) := by
  intro hall
  obtain ⟨⟨hp, hC, hCα⟩, c, φ, hu, hρ, hρnn, hρpos, hgrad1, hΔ, hφ, hφc, hφsupp, hlt⟩ :=
    thm9_le_printed_counterexample_on_euclidean3
  exact (not_le_of_gt hlt)
    (hall 0 1 (-4) 2 2 isOpen_omega3 (φ := φ) hp hC hCα hu hρ hρnn hρpos hgrad1 hΔ hφ hφc hφsupp)

/-- **Erratum 2 counterexample (`thm9(ii)`, `main.tex:1096-1102`)**:
the printed weights `V^{τ + (1 - 2p)(μ - λ)}` (left) and `V^{τ + μ - λ}` (right) fail at
`lam = 0`, `mu = 1`, `C = 2`, `p = 2`, `α = 0`, `u ≡ c`, `ρ(x) = exp(-c)‖x‖` for large `c`. -/
theorem thm9_ge_printed_counterexample_on_euclidean3 :
    let I := 𝓘(ℝ, E3)
    let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
    let lam : ℝ := 0
    let mu : ℝ := 1
    let α : ℝ := 0
    let p : ℝ := 2
    let C : ℝ := 2
    (1 < p ∧ 0 < C ∧ 0 < C + α + 1) ∧
      ∃ (c : ℝ) (φ : E3 → ℝ),
        let u : E3 → ℝ := fun _ ↦ c
        let ρ : E3 → ℝ := fun x ↦ Real.exp (-c) * ‖x‖
        ContMDiff I 𝓘(ℝ) ∞ u ∧ ContMDiffOn I 𝓘(ℝ) ∞ ρ Ω ∧
          (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
          (∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1) ∧
          IsWeakAffineLaplacianGe I lam mu u ρ
            (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω ∧
          ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          ∫ x, ρ x ^ (α + p) *
              |inner ℝ (affineGrad I lam mu u ρ x) (affineGrad I lam mu u φ x)| ^ p *
              Real.exp ((affineTau E3 lam mu + (1 - 2 * p) * (mu - lam)) * u x)
              ∂TauCeti.riemannianVolume I E3 <
            ((C + α + 1) / p) ^ p *
              ∫ x, ρ x ^ α * |φ x| ^ p *
                Real.exp ((affineTau E3 lam mu + mu - lam) * u x)
                ∂TauCeti.riemannianVolume I E3 := by
  intro I Ω lam mu α p C
  obtain ⟨c, φ, hu, hρ, hρnn, hρpos, hgrad1, _, hΔge, hφ, hφc, hφsupp, hlt⟩ :=
    thm9_printed_counterexample_aux 0 ((((2 : ℝ) + 0 + 1) / 2) ^ (2 : ℝ)) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, c, φ, hu, hρ, hρnn, hρpos, hgrad1, hΔge,
    hφ, hφc, hφsupp, ?_⟩
  simpa [lam, mu, α, p, C] using hlt

/-- The printed weight formula of `thm9(ii)` is false. -/
theorem thm9_ge_printed_weights_false :
    ¬ (∀ (lam mu α p C : ℝ) {Ω : Set E3}, IsOpen Ω →
      ∀ {u ρ φ : E3 → ℝ}, 1 < p → 0 < C → 0 < C + α + 1 →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ ρ Ω →
      (∀ x, 0 ≤ ρ x) → (∀ x ∈ Ω, 0 < ρ x) →
      (∀ x ∈ Ω, ‖affineGrad 𝓘(ℝ, E3) lam mu u ρ x‖ = 1) →
      IsWeakAffineLaplacianGe 𝓘(ℝ, E3) lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ((C + α + 1) / p) ^ p *
          ∫ x, ρ x ^ α * |φ x| ^ p *
            Real.exp ((affineTau E3 lam mu + mu - lam) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 ≤
        ∫ x, ρ x ^ (α + p) *
            |inner ℝ (affineGrad 𝓘(ℝ, E3) lam mu u ρ x)
              (affineGrad 𝓘(ℝ, E3) lam mu u φ x)| ^ p *
            Real.exp ((affineTau E3 lam mu + (1 - 2 * p) * (mu - lam)) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3) := by
  intro hall
  obtain ⟨⟨hp, hC, hCα⟩, c, φ, hu, hρ, hρnn, hρpos, hgrad1, hΔ, hφ, hφc, hφsupp, hlt⟩ :=
    thm9_ge_printed_counterexample_on_euclidean3
  exact (not_le_of_gt hlt)
    (hall 0 1 0 2 2 isOpen_omega3 (φ := φ) hp hC hCα hu hρ hρnn hρpos hgrad1 hΔ hφ hφc hφsupp)

end Erratum2

end Papers.arxiv_2402_01101

end
