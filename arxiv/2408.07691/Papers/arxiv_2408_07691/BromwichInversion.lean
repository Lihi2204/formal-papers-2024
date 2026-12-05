module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Adam R. Gerlach, "A family
   of high-order accurate contour integral methods for strongly continuous semigroups",
   arXiv:2408.07691, https://arxiv.org/abs/2408.07691. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07691.BromwichCalculus
public import Papers.arxiv_2408_07691.ContourVanishing
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regularized Bromwich Inversion Formula for Strongly Continuous Semigroups

This module proves the regularized Bromwich functional calculus identity
(`regBromwichIntegral_poleRegularizer_eq_realOperator`), showing that for a generator $A$ of a
complex-linear $C_0$-semigroup $(K(t))_{t \ge 0}$ with growth bound $\|K(t)\| \le M$, $\delta > 0$,
$t > 0$, $m \ge 2$, poles $s_0, \dots, s_{m-1}$ with $\mathrm{Re}\,s_k > \delta$, and
$x \in D(A^m)$,
$$\frac{1}{2\pi} \int_{-\infty}^\infty r(\delta + i u) e^{t(\delta + i u)}
R_A(\delta + i u)\,[r(A)^{-1} x]\,du = K(t) x.$$

## Main declarations

* `Papers.arxiv_2408_07691.regBromwichIntegral_poleRegularizer_eq_realOperator`: regularized
  Bromwich inversion $\mathrm{regBromwichIntegral}\,A\,r\,\delta\,t\,(r(A)^{-1} x) = K(t) x$ for
  $t > 0$ and $x \in D(A^m)$ ($m \ge 2$).

## Source correspondence

`sn-article.tex` (`arXiv:2408.07691`):
* Section 2.2, Equations (5)--(6),
  Section 3.2, Equation (10), and Section 5, Equation (17):
  `regBromwichIntegral_poleRegularizer_eq_realOperator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval
open TauCeti.Semigroups

namespace Papers.arxiv_2408_07691

section BromwichInversion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hprod]
    exact h1.mul h2

private lemma real_prod_le_pow {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B) :
    ∏ i ∈ s, f i ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul ha0.2 ih'
      (Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1) hB

omit [CompleteSpace X] in
private lemma eq_of_forall_dual_eq_complex {u v : X}
    (h : ∀ φ : X →L[ℂ] ℂ, φ u = φ v) : u = v := by
  by_contra hne
  have hnorm : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℂ (u - v) hnorm
  have hzero : g (u - v) = 0 := by rw [map_sub, h g, sub_self]
  rw [hzero] at hg
  exact hnorm (Complex.ofReal_eq_zero.mp hg.symm)

private lemma integrableOn_id_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-c * s)) (Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hdom : IntegrableOn (fun s : ℝ ↦ (2 / c) * Real.exp (-(c / 2) * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc2) 0).const_mul (2 / c)
  refine hdom.mono' ((continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
  have hexp1 : (c / 2) * s ≤ Real.exp ((c / 2) * s) := by
    linarith [Real.add_one_le_exp ((c / 2) * s)]
  have hexp2 : Real.exp ((c / 2) * s) * Real.exp (-c * s) = Real.exp (-(c / 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc s * Real.exp (-c * s)
      = (2 / c) * (((c / 2) * s) * Real.exp (-c * s)) := by field_simp [hc.ne']
    _ ≤ (2 / c) * (Real.exp ((c / 2) * s) * Real.exp (-c * s)) := by
        gcongr
    _ = (2 / c) * Real.exp (-(c / 2) * s) := by rw [hexp2]

private lemma integral_Ioi_cexp_neg_mul_cexp {c : ℂ} {r : ℝ} (hc : c.re < r) :
    (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (s : ℂ)) * Complex.exp (c * (s : ℂ))) =
      ((r : ℂ) - c)⁻¹ := by
  let α : ℂ := (r : ℂ) - c
  have hα_re : 0 < α.re := by simp [α, hc]
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα_re
  let F : ℝ → ℂ := fun s ↦ -α⁻¹ * Complex.exp (-α * (s : ℂ))
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt F (Complex.exp (-(r : ℂ) * (s : ℂ)) * Complex.exp (c * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ -α * (x : ℂ)) (-α) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-α))
    convert (h1.cexp.const_mul (-α⁻¹)) using 1
    rw [← Complex.exp_add]
    have hexp_eq : -(r : ℂ) * (s : ℂ) + c * (s : ℂ) = -α * (s : ℂ) := by dsimp [α]; ring
    rw [hexp_eq]
    field_simp [hα_ne]
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hnorm : Tendsto (fun s : ℝ ↦ ‖α⁻¹‖ * Real.exp (-α.re * s)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun s : ℝ ↦ -α.re * s) atTop atBot := by
        simpa [mul_comm] using Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hα_re) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul ‖α⁻¹‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun s ↦ ?_) hnorm
    rw [sub_zero]
    dsimp [F]
    rw [norm_mul, norm_neg, Complex.norm_exp, show (-α * (s : ℂ)).re = -α.re * s by simp]
  have h_int := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
    (by
      have heq : (fun s : ℝ ↦ Complex.exp (-(r : ℂ) * (s : ℂ)) * Complex.exp (c * (s : ℂ))) =
          fun s : ℝ ↦ Complex.exp (-α * (s : ℂ)) := by
        ext s; rw [← Complex.exp_add]; congr 1; dsimp [α]; ring
      rw [heq]
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_re) 0).norm.mono' ?_
        (Eventually.of_forall fun s ↦ ?_)
      · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable
      · rw [Complex.norm_exp, show (-α * (s : ℂ)).re = -α.re * s by simp, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)])
    hF_tend
  simpa [F] using h_int

private lemma integral_Ioi_cexp_neg_mul_ofReal_mul_cexp {c : ℂ} {r : ℝ} (hc : c.re < r) :
    (∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp (c * (s : ℂ)))) =
      ((r : ℂ) - c)⁻¹ ^ 2 := by
  let α : ℂ := (r : ℂ) - c
  have hα_re : 0 < α.re := by simp [α, hc]
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα_re
  let F : ℝ → ℂ := fun s ↦ (-α⁻¹ * (s : ℂ) - α⁻¹ ^ 2) * Complex.exp (-α * (s : ℂ))
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt F
        (Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp (c * (s : ℂ)))) s := by
    intro s _
    have h_lin : HasDerivAt (fun x : ℝ ↦ -α⁻¹ * (x : ℂ) - α⁻¹ ^ 2) (-α⁻¹) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul (-α⁻¹)).sub_const (α⁻¹ ^ 2))
    have h_exp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-α * (x : ℂ)))
        (Complex.exp (-α * (s : ℂ)) * (-α)) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul (-α)).cexp)
    convert h_lin.mul h_exp using 1
    have hexp_eq : -(r : ℂ) * (s : ℂ) + c * (s : ℂ) = -α * (s : ℂ) := by dsimp [α]; ring
    rw [mul_left_comm, ← Complex.exp_add, hexp_eq]
    field_simp [hα_ne]
    ring
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have h1 :
        Tendsto (fun s : ℝ ↦ (‖α⁻¹‖ * s + ‖α⁻¹ ^ 2‖) * Real.exp (-α.re * s)) atTop (𝓝 0) := by
      have h_lin_exp : Tendsto (fun s : ℝ ↦ s * Real.exp (-α.re * s)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hdiv : Tendsto (fun s : ℝ ↦ α.re * s) atTop atTop :=
          Tendsto.const_mul_atTop hα_re tendsto_id
        have hcomp := (h.comp hdiv).const_mul (α.re⁻¹)
        simpa [pow_one, neg_mul, mul_left_comm, mul_assoc, inv_mul_cancel_left₀ hα_re.ne'] using
          hcomp
      have h_const_exp : Tendsto (fun s : ℝ ↦ (‖α‖ ^ 2)⁻¹ * Real.exp (-α.re * s)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun s : ℝ ↦ -α.re * s) atTop atBot := by
          simpa [mul_comm] using Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hα_re) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul ((‖α‖ ^ 2)⁻¹)
      have h_sum := (h_lin_exp.const_mul ‖α⁻¹‖).add h_const_exp
      rw [mul_zero, add_zero] at h_sum
      refine h_sum.congr fun s ↦ ?_
      simp only [norm_pow, norm_inv]
      ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [sub_zero]
    dsimp [F]
    rw [norm_mul, Complex.norm_exp, show (-α * (s : ℂ)).re = -α.re * s by simp]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ‖-α⁻¹ * (s : ℂ) - α⁻¹ ^ 2‖
        ≤ ‖-α⁻¹ * (s : ℂ)‖ + ‖α⁻¹ ^ 2‖ := norm_sub_le _ _
      _ = ‖α⁻¹‖ * s + ‖α⁻¹ ^ 2‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  have hint_fn : IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp (c * (s : ℂ))))
      (Ioi 0) := by
    refine (integrableOn_id_mul_exp_neg_mul_Ioi hα_re).mono' ?_ ?_
    · exact ((continuous_const.mul Complex.continuous_ofReal).cexp.mul
        (Complex.continuous_ofReal.mul
          ((continuous_const.mul Complex.continuous_ofReal).cexp))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
      have heq : Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp (c * (s : ℂ))) =
          (s : ℂ) * Complex.exp (-α * (s : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [α]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Complex.norm_exp,
        show (-α * (s : ℂ)).re = -α.re * s by simp]
  have h_int := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_fn hF_tend
  simpa [F] using h_int

private lemma bromwichHalfPlane_neg_one_sq {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    bromwichHalfPlane δ (fun z : ℂ ↦ ((-1 : ℂ) - z)⁻¹ ^ 2) t = (t : ℂ) * Real.exp (-t) := by
  let F : ℂ → ℂ := fun z ↦ ((-1 : ℂ) - z)⁻¹ ^ 2
  have hF : HasHalfPlaneDecay 0 0 F := by
    refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
    · refine DifferentiableOn.pow ?_ 2
      refine ((differentiable_const (-1 : ℂ)).sub differentiable_id).differentiableOn.inv ?_
      intro z hz heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith [show (0 : ℝ) < z.re from hz]
    · refine ⟨(1 + 2 / σ₁) ^ 2, by positivity, fun z hz ↦ ?_⟩
      have hlow : 1 + σ₁ ≤ ‖(-1 : ℂ) - z‖ := by
        calc 1 + σ₁ ≤ 1 + z.re := by linarith
          _ = -((-1 : ℂ) - z).re := by simp; ring
          _ ≤ |((-1 : ℂ) - z).re| := neg_le_abs _
          _ ≤ ‖(-1 : ℂ) - z‖ := Complex.abs_re_le_norm _
      have hz_tri : 1 + ‖z‖ ≤ (1 + 2 / σ₁) * ‖(-1 : ℂ) - z‖ := by
        have h1 : ‖z‖ ≤ 1 + ‖(-1 : ℂ) - z‖ := by
          have := norm_sub_le (-1 : ℂ) ((-1 : ℂ) - z)
          simpa using this
        calc 1 + ‖z‖ ≤ 2 + ‖(-1 : ℂ) - z‖ := by linarith
          _ = 2 * 1 + ‖(-1 : ℂ) - z‖ := by ring
          _ ≤ 2 * (‖(-1 : ℂ) - z‖ / σ₁) + ‖(-1 : ℂ) - z‖ := by
            gcongr
            exact (one_le_div hσ₁).mpr (by linarith)
          _ = (1 + 2 / σ₁) * ‖(-1 : ℂ) - z‖ := by field_simp [hσ₁.ne']; ring
      dsimp [F]
      rw [norm_pow, norm_inv]
      have h_inv : ‖(-1 : ℂ) - z‖⁻¹ ≤ (1 + 2 / σ₁) / (1 + ‖z‖) := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖(-1 : ℂ) - z‖⁻¹ * (1 + ‖z‖)
            ≤ ‖(-1 : ℂ) - z‖⁻¹ * ((1 + 2 / σ₁) * ‖(-1 : ℂ) - z‖) :=
              mul_le_mul_of_nonneg_left hz_tri (inv_nonneg.mpr (norm_nonneg _))
          _ = 1 + 2 / σ₁ := by field_simp [(by linarith : ‖(-1 : ℂ) - z‖ ≠ 0)]
      calc ‖(-1 : ℂ) - z‖⁻¹ ^ 2
          ≤ ((1 + 2 / σ₁) / (1 + ‖z‖)) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h_inv 2
        _ = (1 + 2 / σ₁) ^ 2 / (1 + ‖z‖) ^ 2 := div_pow _ _ 2
  let ψ : ℝ → ℂ := fun s ↦ (s : ℂ) * Real.exp (-s)
  have h_lap_eq : ∀ r ∈ Ioi (0 : ℝ),
      (∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * (bromwichHalfPlane δ F s).re) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * (ψ s).re := by
    intro r (hr : 0 < r)
    have h1 :=
      integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF hδ (z := (r : ℂ)) (by simpa using hr)
    have h1_re : Complex.reCLM (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(r : ℂ) * (s : ℂ)) * bromwichHalfPlane δ F s) = (F r).re :=
      congrArg Complex.re h1
    have h_int1 :=
      integrableOn_cexp_neg_mul_bromwichHalfPlane hF hδ (z := (r : ℂ)) (by simpa using hr)
    have h_int1_Ioi : IntegrableOn
        (fun s : ℝ ↦ Complex.exp (-(r : ℂ) * (s : ℂ)) * bromwichHalfPlane δ F s) (Ioi 0) :=
      h_int1.mono_set Ioi_subset_Ici_self
    have h1_re' : (∫ s in Ioi (0 : ℝ),
        Complex.reCLM (Complex.exp (-(r : ℂ) * (s : ℂ)) * bromwichHalfPlane δ F s)) =
        (F r).re := by
      calc (∫ s in Ioi (0 : ℝ),
            Complex.reCLM (Complex.exp (-(r : ℂ) * (s : ℂ)) * bromwichHalfPlane δ F s))
          = Complex.reCLM (∫ s in Ioi (0 : ℝ),
              Complex.exp (-(r : ℂ) * (s : ℂ)) * bromwichHalfPlane δ F s) :=
            Complex.reCLM.integral_comp_comm h_int1_Ioi
        _ = (F r).re := h1_re
    have h_lhs_eq : (∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * (bromwichHalfPlane δ F s).re) =
        ∫ s in Ioi (0 : ℝ),
          Complex.reCLM (Complex.exp (-(r : ℂ) * (s : ℂ)) * bromwichHalfPlane δ F s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        Complex.re_ofReal_mul]
      congr 2; ring
    have h2 := integral_Ioi_cexp_neg_mul_ofReal_mul_cexp
      (c := (-1 : ℂ)) (r := r) (by simpa using by linarith)
    have h2_re : Complex.reCLM (∫ s in Ioi (0 : ℝ),
        Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ)))) =
        (((r : ℂ) - (-1 : ℂ))⁻¹ ^ 2).re :=
      congrArg Complex.re h2
    have h_int2 : IntegrableOn
        (fun s : ℝ ↦
          Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ))))
        (Ioi 0) := by
      refine (integrableOn_id_mul_exp_neg_mul_Ioi (by linarith : 0 < r + 1)).mono' ?_ ?_
      · exact ((continuous_const.mul Complex.continuous_ofReal).cexp.mul
          (Complex.continuous_ofReal.mul
            ((continuous_const.mul Complex.continuous_ofReal).cexp))).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
        have heq :
            Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ))) =
            (s : ℂ) * Complex.exp (-((r + 1 : ℝ) : ℂ) * (s : ℂ)) := by
          rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Complex.norm_exp,
          show (-((r + 1 : ℝ) : ℂ) * (s : ℂ)).re = -(r + 1) * s by simp]
    have h2_re' : (∫ s in Ioi (0 : ℝ), Complex.reCLM
        (Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ))))) =
        (((r : ℂ) - (-1 : ℂ))⁻¹ ^ 2).re := by
      calc (∫ s in Ioi (0 : ℝ), Complex.reCLM
            (Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ)))))
          = Complex.reCLM (∫ s in Ioi (0 : ℝ),
              Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ)))) :=
            Complex.reCLM.integral_comp_comm h_int2
        _ = (((r : ℂ) - (-1 : ℂ))⁻¹ ^ 2).re := h2_re
    have h_rhs_eq : (∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * (ψ s).re) =
        ∫ s in Ioi (0 : ℝ), Complex.reCLM
          (Complex.exp (-(r : ℂ) * (s : ℂ)) * ((s : ℂ) * Complex.exp ((-1 : ℂ) * (s : ℂ)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      change Real.exp (-(r * s)) * ((s : ℂ) * Real.exp (-s)).re = _
      have hexp : -(r : ℂ) * (s : ℂ) + (-1 : ℂ) * (s : ℂ) = ↑(-(r * s + s)) := by
        push_cast; ring
      rw [Complex.reCLM_apply, mul_left_comm, ← Complex.exp_add, hexp, ← Complex.ofReal_exp,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.ofReal_re,
        neg_add, Real.exp_add]
      ring
    refine h_lhs_eq.trans (h1_re'.trans ?_)
    rw [h_rhs_eq, h2_re']
    congr 1; dsimp [F]
    rw [show (-1 : ℂ) - (r : ℂ) = -((r : ℂ) - (-1 : ℂ)) by ring, inv_neg, neg_sq]
  have h_im_zero : ∀ s : ℝ, (bromwichHalfPlane δ F s).im = 0 := by
    refine im_bromwichHalfPlane_eq_zero_of_conj hδ fun z _ ↦ ?_
    dsimp [F]
    simp [map_sub, map_inv₀, map_pow]
  have h_re_eq := eq_of_laplace_eq_of_continuousOn
    (f := fun s : ℝ ↦ (bromwichHalfPlane δ F s).re) (g := fun s : ℝ ↦ (ψ s).re) (s₀ := 1)
    (Complex.continuous_re.comp (continuous_bromwichHalfPlane hF hδ)).continuousOn
    (Complex.continuous_re.comp (by simp only [ψ]; fun_prop)).continuousOn
    (by
      have h := integrableOn_cexp_neg_mul_bromwichHalfPlane hF hδ (z := (1 : ℂ)) (by simp)
      have hcont : Continuous
          (fun s : ℝ ↦ Real.exp (-(1 * s)) * (bromwichHalfPlane δ F s).re) := by
        have h1 : Continuous (fun s : ℝ ↦ Real.exp (-(1 * s))) := by fun_prop
        have h2 : Continuous (fun s : ℝ ↦ (bromwichHalfPlane δ F s).re) :=
          Complex.continuous_re.comp (continuous_bromwichHalfPlane hF hδ)
        exact h1.mul h2
      refine (h.mono_set Ioi_subset_Ici_self).norm.mono' hcont.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_mul, Complex.norm_exp,
        show (-(1 : ℂ) * (s : ℂ)).re = -(1 * s) by simp]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le)
    (by
      have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(1 * s)) * (ψ s).re) := by
        simp only [ψ]
        fun_prop
      refine (integrableOn_id_mul_exp_neg_mul_Ioi zero_lt_one).mono' hcont.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
      change |Real.exp (-(1 * s)) * ((s : ℂ) * Real.exp (-s)).re| ≤ s * Real.exp (-1 * s)
      rw [Complex.re_ofReal_mul, Complex.ofReal_re, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_mul, abs_of_pos hs, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, mul_comm (Real.exp (-(1 * s))) s, mul_assoc, ← Real.exp_add]
      gcongr
      linarith)
    (fun r hr ↦ h_lap_eq r (lt_of_lt_of_le zero_lt_one hr))
    ht
  apply Complex.ext
  · exact h_re_eq
  · rw [h_im_zero t]
    rw [← Complex.ofReal_mul, Complex.ofReal_im]

private lemma tendsto_intervalIntegral_neg_one_inv_cexp {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
        ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)))
      atTop (𝓝 (-Complex.exp (-t))) := by
  let u_fn : ℝ → ℂ := fun y ↦ ((-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹
  let u'_fn : ℝ → ℂ := fun y ↦ Complex.I * (((-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹) ^ 2
  let v_fn : ℝ → ℂ := fun y ↦
    (Complex.I * (t : ℂ))⁻¹ * Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))
  let v'_fn : ℝ → ℂ := fun y ↦ Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))
  have hne : ∀ y : ℝ, (-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y heq
    have hre := congrArg Complex.re heq
    simp at hre
    linarith
  have hu_deriv : ∀ y : ℝ, HasDerivAt u_fn (u'_fn y) y := by
    intro y
    have hlin : HasDerivAt
        (fun x : ℝ ↦ (-1 : ℂ) - ((δ : ℂ) + (x : ℂ) * Complex.I)) (-Complex.I) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      convert ((hasDerivAt_const y (-1 : ℂ)).sub ((hasDerivAt_const y (δ : ℂ)).add
        (h1.mul_const Complex.I))) using 1
      ring
    convert hlin.inv (hne y) using 1
    dsimp [u'_fn]
    field_simp [hne y]
  have hv_deriv : ∀ y : ℝ, HasDerivAt v_fn (v'_fn y) y := by
    intro y
    have hlin : HasDerivAt (fun x : ℝ ↦ (t : ℂ) * ((δ : ℂ) + (x : ℂ) * Complex.I))
        ((t : ℂ) * Complex.I) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      convert ((hasDerivAt_const y (t : ℂ)).mul ((hasDerivAt_const y (δ : ℂ)).add
        (h1.mul_const Complex.I))) using 1
      ring
    convert hlin.cexp.const_mul ((Complex.I * (t : ℂ))⁻¹) using 1
    dsimp [v'_fn]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
  have h_ibp : ∀ R : ℝ,
      (∫ y in (-R)..R, u_fn y * v'_fn y) =
        u_fn R * v_fn R - u_fn (-R) * v_fn (-R) -
          (t : ℂ)⁻¹ * ∫ y in (-R)..R,
            (((-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹ ^ 2) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R
    have hu_cont : Continuous u_fn :=
      ((continuous_const.sub (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).inv₀ hne)
    have hv_cont : Continuous v_fn :=
      continuous_const.mul ((continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).cexp)
    have hu'_cont : Continuous u'_fn := continuous_const.mul (hu_cont.pow 2)
    have hv'_cont : Continuous v'_fn :=
      (continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).cexp
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hu_deriv y) (fun y _ ↦ hv_deriv y)
      (hu'_cont.intervalIntegrable (-R) R) (hv'_cont.intervalIntegrable (-R) R)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u'_fn, v_fn]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
  have h_bdry : ∀ (sign : ℝ), |sign| = 1 →
      Tendsto (fun R : ℝ ↦ u_fn (sign * R) * v_fn (sign * R)) atTop (𝓝 0) := by
    intro sign hsign
    have htend0 : Tendsto (fun R : ℝ ↦ R⁻¹ * (t⁻¹ * Real.exp (δ * t))) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (t⁻¹ * Real.exp (δ * t))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [sub_zero, norm_mul]
    dsimp [u_fn, v_fn]
    rw [norm_inv, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp,
      show ((t : ℂ) * ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)).re = t * δ by simp,
      mul_comm t δ]
    have hden : R ≤ ‖(-1 : ℂ) - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ := by
      have him : |((-1 : ℂ) - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)).im| ≤
          ‖(-1 : ℂ) - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
      have him_eq : ((-1 : ℂ) - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)).im =
          -(sign * R) := by simp
      rw [him_eq, abs_neg, abs_mul, hsign, one_mul, abs_of_pos hR] at him
      exact him
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hR hden) (by positivity)
  have h1 := h_bdry 1 (abs_of_pos zero_lt_one)
  have h2 := h_bdry (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at h1 h2
  have hint2 : Integrable
      (fun y : ℝ ↦ (((-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹ ^ 2) *
        Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) volume := by
    refine (integrable_inv_one_add_sq.const_mul (Real.exp (δ * t))).mono' ?_ ?_
    · have hcont : Continuous
          (fun y : ℝ ↦ (((-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹ ^ 2) *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))) :=
        (((continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).inv₀ hne).pow 2).mul
          ((continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).cexp)
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ?_
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_exp,
        show ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)).re = t * δ by simp, mul_comm t δ,
        mul_comm _ (Real.exp (δ * t))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hsq : 1 + y ^ 2 ≤ ‖(-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, sub_re, neg_re, one_re, add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, sub_im, neg_im,
          one_im, neg_zero, add_im, mul_im, zero_add, zero_sub]
        nlinarith [sq_nonneg δ]
      rw [inv_pow]
      exact inv_anti₀ (by positivity) hsq
  have ht_dbl : Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ y in (-R)..R,
        (((-1 : ℂ) - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹ ^ 2) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (bromwichHalfPlane δ (fun z : ℂ ↦ ((-1 : ℂ) - z)⁻¹ ^ 2) t)) := by
    have hlim :=
      (intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id).const_mul
        ((2 * Real.pi : ℝ)⁻¹ : ℂ)
    convert hlim using 2
    · dsimp only [id_eq]
    · rw [bromwichHalfPlane_def, verticalLineIntegral_def]
      simp only [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 2
      funext u
      ring
  rw [bromwichHalfPlane_neg_one_sq hδ ht] at ht_dbl
  have ht_dbl' := ht_dbl.const_mul ((t : ℂ)⁻¹)
  have h_tot := ((h1.sub h2).const_mul ((2 * Real.pi : ℝ)⁻¹ : ℂ)).sub ht_dbl'
  have h_lim_eq : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (0 - 0) -
      (t : ℂ)⁻¹ * ((t : ℂ) * Real.exp (-t)) = -Complex.exp (-t) := by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
    field_simp [htC]
    ring
  rw [h_lim_eq] at h_tot
  refine h_tot.congr fun R ↦ ?_
  rw [h_ibp R]
  ring

/-- **Regularized Bromwich inversion formula** (Equations (5), (6), (10), and (17) of
Horning--Gerlach): for a generator $A$ of a complex-linear $C_0$-semigroup $(K(t))_{t \ge 0}$ with
growth bound $\|K(t)\| \le M$, $\delta > 0$, $t > 0$, $m \ge 2$, poles $s_0, \dots, s_{m-1}$
satisfying $\mathrm{Re}\,s_k > \delta$, and $x \in D(A^m)$,
$$\frac{1}{2\pi} \int_{-\infty}^\infty r(\delta + i u) e^{t(\delta + i u)}
R_A(\delta + i u)\,[r(A)^{-1} x]\,du = K(t) x.$$ -/
theorem regBromwichIntegral_poleRegularizer_eq_realOperator
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    {m : ℕ} (hm : 2 ≤ m) (s : Fin m → ℂ) (hs : ∀ k : Fin m, δ < (s k).re)
    (x : (S.complexGenerator hS).domainPow m) :
    regBromwichIntegral (S.complexGenerator hS) (poleRegularizer s) δ t
      (polePolyInvOp (S.complexGenerator hS) s x) = S.realOperator t (x : X) := by
  let A := S.complexGenerator hS
  let y := polePolyInvOp A s x
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  let σ_star : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun k : Fin m ↦ (s k).re)
  have hσ_star : δ < σ_star := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hs k
  let a : ℝ := min (δ / 2) ((σ_star - δ) / 2)
  have ha_pos : 0 < a := lt_min (by linarith) (by linarith)
  have ha_lt_δ : a < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_diff : DifferentiableOn ℂ (poleRegularizer s) {z : ℂ | δ - a < z.re ∧ z.re < δ + a} := by
    refine differentiableOn_finset_prod Finset.univ _ fun k _ ↦ ?_
    refine (((differentiable_const (s k)).sub differentiable_id).differentiableOn).inv
      fun z hz heq ↦ ?_
    have hre := congrArg Complex.re heq
    change (s k - z).re = 0 at hre
    simp only [sub_re] at hre
    have hk : σ_star ≤ (s k).re := Finset.inf'_le (fun j ↦ (s j).re) (Finset.mem_univ k)
    have hza : a ≤ (σ_star - δ) / 2 := min_le_right _ _
    linarith [hz.2]
  have hgap : 0 < σ_star - (δ + a) := by
    have : a ≤ (σ_star - δ) / 2 := min_le_right _ _
    linarith
  let R_s : ℝ := Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun k : Fin m ↦ ‖s k‖)
  have hR_s : 0 ≤ R_s :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun k ↦ ‖s k‖) (Finset.mem_univ ⟨0, hm_pos⟩))
  let C₁ : ℝ := 1 + (1 + R_s) / (σ_star - (δ + a))
  have hC₁ : 0 < C₁ := by positivity
  let C_r : ℝ := C₁ ^ 2 * ((σ_star - (δ + a))⁻¹) ^ (m - 2)
  have hr_pt : ∀ b ∈ Set.Ioo (-a) a, ∀ u : ℝ,
      ‖poleRegularizer s (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (2 * C_r) * (1 + u ^ 2)⁻¹ := by
    intro b hb_mem u
    have h_fac : ∀ k : Fin m,
        ‖(s k - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ (σ_star - (δ + a))⁻¹ ∧
          ‖(s k - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤ C₁ / (1 + |u|) := by
      intro k
      set ζ : ℂ := ((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I
      have hk_re : σ_star ≤ (s k).re := Finset.inf'_le (fun j ↦ (s j).re) (Finset.mem_univ k)
      have hk_norm : ‖s k‖ ≤ R_s := Finset.le_sup' (fun j ↦ ‖s j‖) (Finset.mem_univ k)
      have hlow : σ_star - (δ + a) ≤ ‖s k - ζ‖ := by
        calc σ_star - (δ + a) ≤ (s k).re - ζ.re := by simp [ζ]; linarith [hb_mem.1]
          _ = (s k - ζ).re := by simp
          _ ≤ ‖s k - ζ‖ := Complex.re_le_norm _
      have hu_norm : |u| ≤ ‖ζ‖ := by
        have : ζ.im = u := by simp [ζ]
        rw [← this]; exact Complex.abs_im_le_norm ζ
      have h1 : ‖(s k - ζ)⁻¹‖ ≤ (σ_star - (δ + a))⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ hgap hlow
      have h_z_le : 1 + |u| ≤ C₁ * ‖s k - ζ‖ := by
        have htri : ‖ζ‖ ≤ ‖s k‖ + ‖s k - ζ‖ := by
          simpa [sub_sub_cancel] using norm_sub_le (s k) (s k - ζ)
        calc 1 + |u| ≤ 1 + R_s + ‖s k - ζ‖ := by linarith
          _ = (1 + R_s) * 1 + ‖s k - ζ‖ := by ring
          _ ≤ (1 + R_s) * (‖s k - ζ‖ / (σ_star - (δ + a))) + ‖s k - ζ‖ := by
            gcongr; exact (one_le_div hgap).mpr hlow
          _ = C₁ * ‖s k - ζ‖ := by dsimp [C₁]; field_simp [hgap.ne']; ring
      have h2 : ‖(s k - ζ)⁻¹‖ ≤ C₁ / (1 + |u|) := by
        rw [norm_inv, le_div_iff₀ (by positivity)]
        calc ‖s k - ζ‖⁻¹ * (1 + |u|) ≤ ‖s k - ζ‖⁻¹ * (C₁ * ‖s k - ζ‖) :=
              mul_le_mul_of_nonneg_left h_z_le (inv_nonneg.mpr (norm_nonneg _))
          _ = C₁ := by field_simp [(hgap.trans_le hlow).ne']
      exact ⟨h1, h2⟩
    rw [poleRegularizer_apply]
    rw [norm_prod]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 := (h_fac 0).2
    have h1 := (h_fac 1).2
    have hrest :
        ∏ j : Fin m', ‖(s j.succ.succ - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤
          ((σ_star - (δ + a))⁻¹) ^ m' := by
      calc ∏ j : Fin m', ‖(s j.succ.succ - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖
          ≤ ((σ_star - (δ + a))⁻¹) ^ Finset.univ.card :=
            real_prod_le_pow Finset.univ _ (by positivity) fun j _ ↦
              ⟨norm_nonneg _, (h_fac j.succ.succ).1⟩
        _ = ((σ_star - (δ + a))⁻¹) ^ m' := by simp
    have hsq_le : 1 + u ^ 2 ≤ 2 * (1 + |u|) ^ 2 := by
      have h1 : (1 + |u|) ^ 2 = 1 + 2 * |u| + |u| ^ 2 := by ring
      rw [h1, sq_abs]; nlinarith [abs_nonneg u]
    have hinv_le : ((1 + |u|) ^ 2)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have h1 : (2 * (1 + |u|) ^ 2)⁻¹ ≤ (1 + u ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_le
      calc ((1 + |u|) ^ 2)⁻¹ = 2 * (2 * (1 + |u|) ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 zero_le_two
    calc ‖(s 0 - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ *
          (‖(s 1 - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ *
            ∏ j : Fin m', ‖(s j.succ.succ - (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖)
        ≤ (C₁ / (1 + |u|)) * ((C₁ / (1 + |u|)) * ((σ_star - (δ + a))⁻¹) ^ m') :=
          mul_le_mul h0 (mul_le_mul h1 hrest (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity)) (by positivity) (by positivity)
      _ = C_r * (1 + |u|)⁻¹ ^ 2 := by
          dsimp only [C_r]
          rw [Nat.add_sub_cancel]
          simp only [div_eq_mul_inv]
          ring
      _ ≤ C_r * (2 * (1 + u ^ 2)⁻¹) := by
          rw [inv_pow]
          exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * C_r) * (1 + u ^ 2)⁻¹ := by ring
  have hr_int_b : ∀ b ∈ Set.Ioo (-a) a,
      Integrable
        (fun u : ℝ ↦ poleRegularizer s (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I)) volume := by
    intro b hb_mem
    have hδb_hi : δ - b < δ + a := by linarith [hb_mem.1]
    refine (integrable_inv_one_add_sq.const_mul (2 * C_r)).mono' ?_
      (Eventually.of_forall (hr_pt b hb_mem))
    have hcont : Continuous (fun u : ℝ ↦ (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hr_diff.continuousOn.comp_continuous hcont fun u ↦ by
      simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      exact ⟨by linarith [hb_mem.2], hδb_hi⟩).aestronglyMeasurable
  let L_bound : ℝ := (2 * C_r) * ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hr_L1 : ∀ b ∈ Set.Ioo (-a) a,
      ∫ u : ℝ, ‖poleRegularizer s (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ L_bound := by
    intro b hb_mem
    calc ∫ u : ℝ, ‖poleRegularizer s (((δ - b : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ ∫ u : ℝ, (2 * C_r) * (1 + u ^ 2)⁻¹ :=
          integral_mono (hr_int_b b hb_mem).norm (integrable_inv_one_add_sq.const_mul (2 * C_r))
            (hr_pt b hb_mem)
      _ = L_bound := integral_const_mul (2 * C_r) _
  have hint_strip0 : Integrable
      (fun u : ℝ ↦ regBromwichStripIntegrand A (poleRegularizer s) δ t y (u : ℂ)) volume := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha_pos⟩
    have h := (strip_int_bound_of_width S hS hb (t := t) ha_lt_δ (poleRegularizer s) hr_diff
      hr_int_b hr_L1 y).2.1 0 h0_mem
    simpa using h
  have hint_vec : Integrable
      (fun u : ℝ ↦ regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I))
      volume := by
    have h := hint_strip0.smul (2 * Real.pi)
    refine h.congr (Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.smul_apply, regBromwichStripIntegrand_ofReal, smul_smul]
    have h1 : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    rw [h1, one_smul]
  refine eq_of_forall_dual_eq_complex fun φ : X →L[ℂ] ℂ ↦ ?_
  rw [regBromwichIntegral_def]
  have h_smul : φ ((2 * Real.pi)⁻¹ • ∫ s_1 : ℝ,
      regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (s_1 : ℂ) * Complex.I)) =
      ((2 * Real.pi)⁻¹ : ℝ) • φ (∫ s_1 : ℝ,
        regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (s_1 : ℂ) * Complex.I)) :=
    (φ.restrictScalars ℝ).map_smul _ _
  rw [h_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← φ.integral_comp_comm hint_vec]
  have hint_sc : Integrable
      (fun u : ℝ ↦
        φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I)))
      volume := φ.integrable_comp hint_vec
  have htend_sc : Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
        φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I)))
      atTop
      (𝓝 (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ,
        φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I)))) :=
    (intervalIntegral_tendsto_integral hint_sc tendsto_neg_atTop_atBot tendsto_id).const_mul _
  let s_d : Fin 2 → ℂ := fun _ ↦ (-1 : ℂ)
  let x₂ : A.domainPow 2 := ⟨(x : X), LinearPMap.domainPow_antitone A hm x.2⟩
  let y_d : X := polePolyInvOp A s_d x₂
  let w_d : X := polePolyInvOp A (fun _ : Fin 1 ↦ (-1 : ℂ))
    ⟨(x : X), LinearPMap.domainPow_antitone A (by norm_num : 1 ≤ 2) x₂.2⟩
  let F_d : ℂ → ℂ := fun z ↦ ((-1 : ℂ) - z)⁻¹ ^ 2 * φ (A.resolvent z y_d)
  have hFd_decay : HasHalfPlaneDecay 0 0 F_d := by
    refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
    · have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ ((-1 : ℂ) - z)⁻¹ ^ 2) {z : ℂ | (0 : ℝ) < z.re} := by
        refine DifferentiableOn.pow ?_ 2
        refine ((differentiable_const (-1 : ℂ)).sub differentiable_id).differentiableOn.inv ?_
        intro z hz heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith [show (0 : ℝ) < z.re from hz]
      have h2 :
          DifferentiableOn ℂ (fun z : ℂ ↦ φ (A.resolvent z y_d)) {z : ℂ | (0 : ℝ) < z.re} :=
        (φ.comp (ContinuousLinearMap.apply ℂ X y_d)).differentiable.comp_differentiableOn
          (S.analyticOnNhd_resolvent_complexGenerator hS hb).differentiableOn
      exact h1.mul h2
    · refine ⟨(1 + 2 / σ₁) ^ 2 * (‖φ‖ * (M / σ₁) * ‖y_d‖), by
          have := hb.one_le; positivity, fun z hz ↦ ?_⟩
      have hlow : 1 + σ₁ ≤ ‖(-1 : ℂ) - z‖ := by
        calc 1 + σ₁ ≤ 1 + z.re := by linarith
          _ = -((-1 : ℂ) - z).re := by simp; ring
          _ ≤ |((-1 : ℂ) - z).re| := neg_le_abs _
          _ ≤ ‖(-1 : ℂ) - z‖ := Complex.abs_re_le_norm _
      have hz_tri : 1 + ‖z‖ ≤ (1 + 2 / σ₁) * ‖(-1 : ℂ) - z‖ := by
        have h1 : ‖z‖ ≤ 1 + ‖(-1 : ℂ) - z‖ := by
          simpa using norm_sub_le (-1 : ℂ) ((-1 : ℂ) - z)
        calc 1 + ‖z‖ ≤ 2 + ‖(-1 : ℂ) - z‖ := by linarith
          _ = 2 * 1 + ‖(-1 : ℂ) - z‖ := by ring
          _ ≤ 2 * (‖(-1 : ℂ) - z‖ / σ₁) + ‖(-1 : ℂ) - z‖ := by
            gcongr; exact (one_le_div hσ₁).mpr (by linarith)
          _ = (1 + 2 / σ₁) * ‖(-1 : ℂ) - z‖ := by field_simp [hσ₁.ne']; ring
      have h_inv : ‖(-1 : ℂ) - z‖⁻¹ ≤ (1 + 2 / σ₁) * (1 + ‖z‖)⁻¹ := by
        rw [inv_le_comm₀ (by linarith) (by positivity)]
        calc ((1 + 2 / σ₁) * (1 + ‖z‖)⁻¹)⁻¹
            = (1 + ‖z‖) / (1 + 2 / σ₁) := by rw [mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
          _ ≤ ‖(-1 : ℂ) - z‖ := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hres_le : ‖φ (A.resolvent z y_d)‖ ≤ ‖φ‖ * (M / σ₁) * ‖y_d‖ := by
        calc ‖φ (A.resolvent z y_d)‖ ≤ ‖φ‖ * ‖A.resolvent z y_d‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * (‖A.resolvent z‖ * ‖y_d‖) :=
              mul_le_mul_of_nonneg_left ((A.resolvent z).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖φ‖ * ((M / z.re) * ‖y_d‖) := by
              have hres_bd :=
                S.norm_resolvent_complexGenerator_le hS hb (lambda := z) (lt_of_lt_of_le hσ₁ hz)
              rw [sub_zero] at hres_bd
              dsimp [A]
              gcongr
          _ ≤ ‖φ‖ * ((M / σ₁) * ‖y_d‖) := by
              have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
              gcongr
          _ = ‖φ‖ * (M / σ₁) * ‖y_d‖ := by ring
      dsimp [F_d]
      rw [norm_mul, norm_pow, norm_inv]
      calc ‖(-1 : ℂ) - z‖⁻¹ ^ 2 * ‖φ (A.resolvent z y_d)‖
          ≤ ((1 + 2 / σ₁) * (1 + ‖z‖)⁻¹) ^ 2 * (‖φ‖ * (M / σ₁) * ‖y_d‖) :=
            mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h_inv 2) hres_le
              (norm_nonneg _) (by positivity)
        _ = (1 + 2 / σ₁) ^ 2 * (‖φ‖ * (M / σ₁) * ‖y_d‖) / (1 + ‖z‖) ^ 2 := by
            rw [mul_pow, inv_pow, ← mul_assoc, mul_comm ((1 + 2 / σ₁) ^ 2) _, mul_assoc,
              mul_assoc, inv_mul_eq_div]
  let ψ : ℝ → ℂ := fun τ ↦
    φ (S.realOperator τ (x : X)) - Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ (x : X) +
      (τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ w_d
  have hFd_eq_psi : bromwichHalfPlane δ F_d t = ψ t := by
    have h_res_id : ∀ z : ℂ, (0 : ℝ) < z.re →
        F_d z = φ (A.resolvent z (x : X)) + ((-1 : ℂ) - z)⁻¹ * φ (x : X) +
          ((-1 : ℂ) - z)⁻¹ ^ 2 * φ w_d := by
      intro z hz
      have hres_z : z ∈ A.resolventSet := S.mem_resolventSet_complexGenerator hS hb hz
      have hne_d : ∀ k : Fin 2, s_d k ≠ z := fun _ heq ↦ by
        have hre := congrArg Complex.re heq; simp [s_d] at hre; linarith
      have hexp := poleRegularizer_mul_resolvent_polePolyInvOp hres_z s_d hne_d x₂
      have hφ := congrArg φ hexp
      simp only [poleRegularizer_const, map_smul, smul_eq_mul, map_add, Fin.sum_univ_two,
        Fin.val_zero, Fin.val_one, Nat.zero_add, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, polePolyInvOp_zero, s_d, x₂] at hφ
      have hw : polePolyInvOp A (fun _ : Fin 1 ↦ (-1 : ℂ)) ⟨(x : X),
          LinearPMap.domainPow_antitone A (by norm_num : 1 ≤ 2) x₂.2⟩ = w_d := rfl
      rw [hw] at hφ
      dsimp [F_d]
      rw [hφ]
      ring
    have h_lap_dir : ∀ (z₀ : ℂ) (r : ℝ), r ∈ Ioi (0 : ℝ) →
        (∫ τ in Ioi (0 : ℝ), Real.exp (-(r * τ)) * (z₀ * bromwichHalfPlane δ F_d τ).re) =
          ∫ τ in Ioi (0 : ℝ), Real.exp (-(r * τ)) * (z₀ * ψ τ).re := by
      intro z₀ r (hr : 0 < r)
      have h1 := congrArg (fun w : ℂ ↦ (z₀ * w).re)
        (integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hFd_decay hδ (z := (r : ℂ))
          (by simpa using hr))
      have h_int1 := (integrableOn_cexp_neg_mul_bromwichHalfPlane hFd_decay hδ
        (z := (r : ℂ)) (by simpa using hr)).mono_set Ioi_subset_Ici_self
      have h_L1 : (z₀ * ∫ τ in Ioi (0 : ℝ),
          Complex.exp (-(r : ℂ) * (τ : ℂ)) * bromwichHalfPlane δ F_d τ).re =
          ∫ τ in Ioi (0 : ℝ),
            (z₀ * (Complex.exp (-(r : ℂ) * (τ : ℂ)) * bromwichHalfPlane δ F_d τ)).re := by
        rw [← integral_const_mul z₀]
        exact (Complex.reCLM.integral_comp_comm (h_int1.const_mul z₀)).symm
      have h_lhs_eq :
          (∫ τ in Ioi (0 : ℝ), Real.exp (-(r * τ)) * (z₀ * bromwichHalfPlane δ F_d τ).re) =
          ∫ τ in Ioi (0 : ℝ),
            (z₀ * (Complex.exp (-(r : ℂ) * (τ : ℂ)) * bromwichHalfPlane δ F_d τ)).re := by
        refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        have hexp_eq : (Real.exp (-(r * τ)) : ℂ) = Complex.exp (-(r : ℂ) * (τ : ℂ)) := by
          rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
          congr 1; ring
        rw [← Complex.re_ofReal_mul, hexp_eq, ← mul_assoc, mul_comm _ z₀, mul_assoc]
      rw [h_lhs_eq, ← h_L1, h1, h_res_id (r : ℂ) (by simpa using hr)]
      have h_sg_int : IntegrableOn
          (fun τ : ℝ ↦ Complex.exp (-(r : ℂ) * (τ : ℂ)) • S.realOperator τ (x : X)) (Ioi 0) := by
        have hdom : IntegrableOn (fun τ : ℝ ↦ (M * ‖(x : X)‖) * Real.exp (-r * τ)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by linarith : -r < 0) 0).const_mul _
        refine hdom.mono' ?_ ?_
        · exact ((continuous_const.mul Complex.continuous_ofReal).cexp.smul
            (S.continuous_realOperator_apply (x : X))).aestronglyMeasurable
        · rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun τ (hτ : 0 < τ) ↦ ?_
          rw [norm_smul, Complex.norm_exp, show (-(r : ℂ) * (τ : ℂ)).re = -r * τ by simp]
          have hb_τ := hb.bound τ hτ.le
          rw [zero_mul, Real.exp_zero, mul_one] at hb_τ
          have hnorm_x : ‖S.realOperator τ (x : X)‖ ≤ M * ‖(x : X)‖ :=
            (S.realOperator τ).le_of_opNorm_le hb_τ (x : X)
          calc Real.exp (-r * τ) * ‖S.realOperator τ (x : X)‖
              ≤ Real.exp (-r * τ) * (M * ‖(x : X)‖) :=
                mul_le_mul_of_nonneg_left hnorm_x (Real.exp_pos _).le
            _ = (M * ‖(x : X)‖) * Real.exp (-r * τ) := by ring
      have h_res_lap : φ (A.resolvent (r : ℂ) (x : X)) =
          ∫ τ in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (τ : ℂ)) * φ (S.realOperator τ (x : X)) := by
        have h_sg_int' : IntegrableOn
            (fun t : ℝ ↦ Complex.exp (-((r : ℂ) * (t : ℂ))) • S.realOperator t (x : X))
            (Ioi 0) := by
          simpa only [neg_mul] using h_sg_int
        rw [S.resolvent_complexGenerator_apply hS hb (by simpa using hr) (x : X),
          ← φ.integral_comp_comm h_sg_int']
        refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp [smul_eq_mul]
      have h_e1 :=
        integral_Ioi_cexp_neg_mul_cexp (c := (-1 : ℂ)) (r := r) (by simpa using by linarith)
      have h_e2 := integral_Ioi_cexp_neg_mul_ofReal_mul_cexp (c := (-1 : ℂ)) (r := r)
        (by simpa using by linarith)
      have h_inv1 : ((-1 : ℂ) - (r : ℂ))⁻¹ = -((r : ℂ) - (-1 : ℂ))⁻¹ := by
        have hneg : (-1 : ℂ) - (r : ℂ) = -((r : ℂ) - (-1 : ℂ)) := by ring
        rw [hneg, inv_neg]
      rw [h_res_lap, h_inv1, neg_sq, ← h_e2, ← h_e1]
      have h_int_sg_sc : IntegrableOn
          (fun τ : ℝ ↦
            Complex.exp (-(r : ℂ) * (τ : ℂ)) * φ (S.realOperator τ (x : X))) (Ioi 0) := by
        have h0 : IntegrableOn
            (fun τ : ℝ ↦ φ (Complex.exp (-(r : ℂ) * (τ : ℂ)) • S.realOperator τ (x : X)))
            (Ioi 0) := φ.integrable_comp h_sg_int
        exact h0.congr_fun (fun τ _ ↦ by simp [smul_eq_mul]) measurableSet_Ioi
      have h_int_e1 : IntegrableOn
          (fun τ : ℝ ↦ Complex.exp (-(r : ℂ) * (τ : ℂ)) * Complex.exp ((-1 : ℂ) * (τ : ℂ)))
          (Ioi 0) := by
        have heq :
            (fun τ : ℝ ↦ Complex.exp (-(r : ℂ) * (τ : ℂ)) * Complex.exp ((-1 : ℂ) * (τ : ℂ))) =
            fun τ : ℝ ↦ Complex.exp (-((r + 1 : ℝ) : ℂ) * (τ : ℂ)) := by
          ext τ; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [heq]
        refine (integrableOn_exp_mul_Ioi (by linarith : -(r + 1) < 0) 0).norm.mono' ?_
          (Eventually.of_forall fun τ ↦ ?_)
        · exact ((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable
        · rw [Complex.norm_exp, show (-((r + 1 : ℝ) : ℂ) * (τ : ℂ)).re = -(r + 1) * τ by simp,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h_int_e2 : IntegrableOn
          (fun τ : ℝ ↦
            Complex.exp (-(r : ℂ) * (τ : ℂ)) * ((τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ))))
          (Ioi 0) := by
        refine (integrableOn_id_mul_exp_neg_mul_Ioi (by linarith : 0 < r + 1)).mono' ?_ ?_
        · exact ((continuous_const.mul Complex.continuous_ofReal).cexp.mul
            (Complex.continuous_ofReal.mul
              ((continuous_const.mul Complex.continuous_ofReal).cexp))).aestronglyMeasurable
        · rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun τ (hτ : 0 < τ) ↦ ?_
          have heq :
              Complex.exp (-(r : ℂ) * (τ : ℂ)) * ((τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ))) =
              (τ : ℂ) * Complex.exp (-((r + 1 : ℝ) : ℂ) * (τ : ℂ)) := by
            rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, Complex.norm_exp,
            show (-((r + 1 : ℝ) : ℂ) * (τ : ℂ)).re = -(r + 1) * τ by simp]
      have h_sum_int : IntegrableOn
          (fun τ : ℝ ↦ Complex.exp (-(r : ℂ) * (τ : ℂ)) * ψ τ) (Ioi 0) := by
        have h1 := h_int_sg_sc.sub (h_int_e1.mul_const (φ (x : X)))
        have h2 := h1.add (h_int_e2.mul_const (φ w_d))
        refine h2.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
        dsimp [ψ]; ring
      have h_comb :
          (∫ τ in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (τ : ℂ)) * φ (S.realOperator τ (x : X))) +
            -(∫ τ in Ioi (0 : ℝ),
              Complex.exp (-(r : ℂ) * (τ : ℂ)) * Complex.exp ((-1 : ℂ) * (τ : ℂ))) * φ (x : X) +
            (∫ τ in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (τ : ℂ)) *
              ((τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ)))) * φ w_d =
          ∫ τ in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (τ : ℂ)) * ψ τ := by
        symm
        calc ∫ τ in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (τ : ℂ)) * ψ τ
            = ∫ τ in Ioi (0 : ℝ),
                ((Complex.exp (-(r : ℂ) * (τ : ℂ)) * φ (S.realOperator τ (x : X)) -
                    Complex.exp (-(r : ℂ) * (τ : ℂ)) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) *
                      φ (x : X)) +
                  Complex.exp (-(r : ℂ) * (τ : ℂ)) *
                    ((τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ))) * φ w_d) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
              dsimp [ψ]; ring
          _ = (∫ τ in Ioi (0 : ℝ),
                (Complex.exp (-(r : ℂ) * (τ : ℂ)) * φ (S.realOperator τ (x : X)) -
                  Complex.exp (-(r : ℂ) * (τ : ℂ)) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) *
                    φ (x : X))) +
                ∫ τ in Ioi (0 : ℝ),
                  Complex.exp (-(r : ℂ) * (τ : ℂ)) *
                    ((τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ))) * φ w_d :=
              integral_add (h_int_sg_sc.sub (h_int_e1.mul_const (φ (x : X))))
                (h_int_e2.mul_const (φ w_d))
          _ = ((∫ τ in Ioi (0 : ℝ),
                  Complex.exp (-(r : ℂ) * (τ : ℂ)) * φ (S.realOperator τ (x : X))) -
                ∫ τ in Ioi (0 : ℝ),
                  Complex.exp (-(r : ℂ) * (τ : ℂ)) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) *
                    φ (x : X)) +
                ∫ τ in Ioi (0 : ℝ),
                  Complex.exp (-(r : ℂ) * (τ : ℂ)) *
                    ((τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ))) * φ w_d := by
              congr 1
              exact integral_sub h_int_sg_sc (h_int_e1.mul_const (φ (x : X)))
          _ = _ := by
              simp only [integral_mul_const, neg_mul, sub_eq_add_neg]
      rw [h_comb]
      have h_L2 := Complex.reCLM.integral_comp_comm (h_sum_int.const_mul z₀)
      rw [← integral_const_mul z₀]
      change Complex.reCLM (∫ τ in Ioi (0 : ℝ),
        z₀ * (Complex.exp (-(r : ℂ) * (τ : ℂ)) * ψ τ)) = _
      rw [← h_L2]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        ← mul_assoc, mul_comm z₀, mul_assoc, Complex.re_ofReal_mul]
      congr 2; ring
    have h_dir_eq : ∀ z₀ : ℂ, (z₀ * bromwichHalfPlane δ F_d t).re = (z₀ * ψ t).re := by
      intro z₀
      have h_cont_psi : Continuous ψ := by
        dsimp [ψ]
        exact (φ.continuous.comp (S.continuous_realOperator_apply (x : X))).sub
          (((continuous_const.mul Complex.continuous_ofReal).cexp).mul continuous_const) |>.add
          ((Complex.continuous_ofReal.mul
            ((continuous_const.mul Complex.continuous_ofReal).cexp)).mul continuous_const)
      refine eq_of_laplace_eq_of_continuousOn (s₀ := 1)
        (Complex.continuous_re.comp
          (continuous_const.mul (continuous_bromwichHalfPlane hFd_decay hδ))).continuousOn
        (Complex.continuous_re.comp (continuous_const.mul h_cont_psi)).continuousOn
        (by
          have h := (integrableOn_cexp_neg_mul_bromwichHalfPlane hFd_decay hδ
            (z := (1 : ℂ)) (by simp)).mono_set Ioi_subset_Ici_self
          refine (h.norm.const_mul ‖z₀‖).mono'
            ((Continuous.aestronglyMeasurable
                (f := fun τ : ℝ ↦ Real.exp (-(1 * τ)))
                (Real.continuous_exp.comp
                  (((continuous_const (y := (1 : ℝ))).mul continuous_id').neg))).mul
              (Continuous.aestronglyMeasurable
                (f := fun τ : ℝ ↦ (z₀ * bromwichHalfPlane δ F_d τ).re)
                (Complex.continuous_re.comp
                  ((continuous_const (y := z₀)).mul
                    (continuous_bromwichHalfPlane hFd_decay hδ))))) ?_
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun τ _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_mul, Complex.norm_exp,
            show (-(1 : ℂ) * (τ : ℂ)).re = -(1 * τ) by simp, mul_left_comm ‖z₀‖]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc |(z₀ * bromwichHalfPlane δ F_d τ).re|
              ≤ ‖z₀ * bromwichHalfPlane δ F_d τ‖ := Complex.abs_re_le_norm _
            _ = ‖z₀‖ * ‖bromwichHalfPlane δ F_d τ‖ := norm_mul _ _)
        (by
          have hdom : IntegrableOn
              (fun τ : ℝ ↦ ‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖ + τ * ‖φ w_d‖) *
                Real.exp (-τ)) (Ioi 0) := by
            have h0 := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
              (‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖))
            have h1 := (integrableOn_id_mul_exp_neg_mul_Ioi zero_lt_one).const_mul
              (‖z₀‖ * ‖φ w_d‖)
            have h01 : IntegrableOn
                ((fun τ : ℝ ↦ ‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖) * Real.exp (-1 * τ)) +
                  (fun τ : ℝ ↦ ‖z₀‖ * ‖φ w_d‖ * (τ * Real.exp (-1 * τ)))) (Ioi 0) :=
              h0.add h1
            refine h01.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
            dsimp; ring
          refine hdom.mono'
            ((Continuous.aestronglyMeasurable
                (f := fun τ : ℝ ↦ Real.exp (-(1 * τ)))
                (Real.continuous_exp.comp
                  (((continuous_const (y := (1 : ℝ))).mul continuous_id').neg))).mul
              (Continuous.aestronglyMeasurable
                (f := fun τ : ℝ ↦ (z₀ * ψ τ).re)
                (Complex.continuous_re.comp
                  ((continuous_const (y := z₀)).mul h_cont_psi)))) ?_
          · rw [ae_restrict_iff' measurableSet_Ioi]
            refine Eventually.of_forall fun τ (hτ : 0 < τ) ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
            have hψ_le : |(z₀ * ψ τ).re| ≤
                ‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖ + τ * ‖φ w_d‖) := by
              calc |(z₀ * ψ τ).re| ≤ ‖z₀ * ψ τ‖ := Complex.abs_re_le_norm _
                _ = ‖z₀‖ * ‖ψ τ‖ := norm_mul _ _
                _ ≤ ‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖ + τ * ‖φ w_d‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  dsimp [ψ]
                  have hb_τ := hb.bound τ hτ.le
                  rw [zero_mul, Real.exp_zero, mul_one] at hb_τ
                  have h1 : ‖φ (S.realOperator τ (x : X))‖ ≤ M * ‖(x : X)‖ * ‖φ‖ := by
                    calc ‖φ (S.realOperator τ (x : X))‖
                        ≤ ‖φ‖ * ‖S.realOperator τ (x : X)‖ := φ.le_opNorm _
                      _ ≤ ‖φ‖ * (M * ‖(x : X)‖) :=
                          mul_le_mul_of_nonneg_left ((S.realOperator τ).le_of_opNorm_le hb_τ _)
                            (norm_nonneg _)
                      _ = M * ‖(x : X)‖ * ‖φ‖ := by ring
                  have h2 : ‖Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ (x : X)‖ ≤ ‖φ (x : X)‖ := by
                    rw [norm_mul, Complex.norm_exp, show ((-1 : ℂ) * (τ : ℂ)).re = -τ by simp]
                    exact mul_le_of_le_one_left (norm_nonneg _)
                      (Real.exp_le_one_iff.mpr (by linarith))
                  have h3 : ‖(τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ w_d‖ ≤ τ * ‖φ w_d‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
                      Complex.norm_exp, show ((-1 : ℂ) * (τ : ℂ)).re = -τ by simp]
                    have hle1 : τ * Real.exp (-τ) ≤ τ * 1 :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hτ.le
                    nlinarith [norm_nonneg (φ w_d)]
                  calc ‖φ (S.realOperator τ (x : X)) -
                          Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ (x : X) +
                          (τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ w_d‖
                      ≤ ‖φ (S.realOperator τ (x : X)) -
                            Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ (x : X)‖ +
                          ‖(τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ w_d‖ := norm_add_le _ _
                    _ ≤ ‖φ (S.realOperator τ (x : X))‖ +
                          ‖Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ (x : X)‖ +
                          ‖(τ : ℂ) * Complex.exp ((-1 : ℂ) * (τ : ℂ)) * φ w_d‖ := by
                          gcongr; exact norm_sub_le _ _
                    _ ≤ M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖ + τ * ‖φ w_d‖ := by linarith
            calc Real.exp (-τ) * |(z₀ * ψ τ).re|
                ≤ Real.exp (-τ) * (‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖ + τ * ‖φ w_d‖)) :=
                  mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos _).le
              _ = ‖z₀‖ * (M * ‖(x : X)‖ * ‖φ‖ + ‖φ (x : X)‖ + τ * ‖φ w_d‖) * Real.exp (-τ) := by
                  ring)
        (fun r hr ↦ h_lap_dir z₀ r (lt_of_lt_of_le zero_lt_one hr))
        ht
    apply Complex.ext
    · simpa using h_dir_eq 1
    · have h_im := h_dir_eq (-Complex.I)
      simpa using h_im
  have h_pt_id : ∀ u : ℝ,
      φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I)) =
        F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)) -
          (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ (x : X) -
          (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d +
          ∑ k : Fin m,
            ((∏ l : Fin (k.val + 1),
              (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
                ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
              φ (polePolyInvOp A
                (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
                ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩) := by
    intro u
    set z : ℂ := (δ : ℂ) + (u : ℂ) * Complex.I
    have hz_re : z.re = δ := by simp [z]
    have hres_z : z ∈ A.resolventSet :=
      S.mem_resolventSet_complexGenerator hS hb (hz_re ▸ hδ)
    have hne_s : ∀ k : Fin m, s k ≠ z := fun k heq ↦ by
      have hre := congrArg Complex.re heq; rw [hz_re] at hre; linarith [hs k]
    have hne_d : ∀ k : Fin 2, s_d k ≠ z := fun _ heq ↦ by
      have hre := congrArg Complex.re heq; simp [s_d, hz_re] at hre; linarith
    have hexp_s := congrArg φ (poleRegularizer_mul_resolvent_polePolyInvOp hres_z s hne_s x)
    have hexp_d := congrArg φ (poleRegularizer_mul_resolvent_polePolyInvOp hres_z s_d hne_d x₂)
    simp only [map_smul, smul_eq_mul, map_add, map_sum] at hexp_s
    simp only [poleRegularizer_const, map_smul, smul_eq_mul, map_add, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Nat.zero_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, polePolyInvOp_zero, s_d, x₂] at hexp_d
    have hw : polePolyInvOp A (fun _ : Fin 1 ↦ (-1 : ℂ)) ⟨(x : X),
        LinearPMap.domainPow_antitone A (by norm_num : 1 ≤ 2) x₂.2⟩ = w_d := rfl
    rw [hw] at hexp_d
    rw [regBromwichIntegrand_apply]
    dsimp only [F_d, y]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 :
        poleRegularizer s z *
          (Complex.exp ((t : ℂ) * z) * φ (A.resolvent z (polePolyInvOp A s x))) =
        Complex.exp ((t : ℂ) * z) *
          (poleRegularizer s z * φ (A.resolvent z (polePolyInvOp A s x))) := by
      ring
    rw [h1, hexp_s, mul_add, Finset.mul_sum]
    have h_res_sub : φ (A.resolvent z (x : X)) =
        ((-1 : ℂ) - z)⁻¹ ^ 2 * φ (A.resolvent z y_d) -
          ((-1 : ℂ) - z)⁻¹ * φ (x : X) - ((-1 : ℂ) - z)⁻¹ ^ 2 * φ w_d := by
      dsimp only [y_d, z] at hexp_d ⊢
      linear_combination -hexp_d
    rw [h_res_sub]
    ring
  have h_lim_Fd : Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
        F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)))
      atTop (𝓝 (bromwichHalfPlane δ F_d t)) := by
    have hint_Fd := hFd_decay.verticalIntegrable_cexp_mul hδ t
    have hint_Fd' : Integrable
        (fun u : ℝ ↦ F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) volume := by
      refine hint_Fd.congr (Eventually.of_forall fun u ↦ ?_)
      ring
    have hlim :=
      (intervalIntegral_tendsto_integral hint_Fd' tendsto_neg_atTop_atBot tendsto_id).const_mul
        ((2 * Real.pi : ℝ)⁻¹ : ℂ)
    convert hlim using 2
    · dsimp only [id_eq]
    · rw [bromwichHalfPlane_def, verticalLineIntegral_def]
      simp only [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 2
      funext u
      ring
  have h_lim_e1 := (tendsto_intervalIntegral_neg_one_inv_cexp hδ ht).mul_const (φ (x : X))
  have h_lim_e2 : Tendsto
      (fun R : ℝ ↦ (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
        ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d)
      atTop (𝓝 (((t : ℂ) * Real.exp (-t)) * φ w_d)) := by
    have hint2 : Integrable
        (fun u : ℝ ↦ ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) volume := by
      refine (integrable_inv_one_add_sq.const_mul (Real.exp (δ * t))).mono' ?_ ?_
      · have hne : ∀ u : ℝ, (-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
          intro u heq; have hre := congrArg Complex.re heq; simp at hre; linarith
        exact ((((continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).inv₀ hne).pow 2).mul
          ((continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).cexp)).aestronglyMeasurable
      · refine Eventually.of_forall fun u ↦ ?_
        rw [norm_mul, norm_pow, norm_inv, Complex.norm_exp,
          show ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)).re = t * δ by simp, mul_comm t δ,
          mul_comm _ (Real.exp (δ * t))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hsq : 1 + u ^ 2 ≤ ‖(-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, sub_re, neg_re, one_re, add_re, ofReal_re, mul_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, sub_im, neg_im,
            one_im, neg_zero, add_im, mul_im, zero_add, zero_sub]
          nlinarith [sq_nonneg δ]
        rw [inv_pow]
        exact inv_anti₀ (by positivity) hsq
    have hlim :=
      ((intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id).const_mul
        ((2 * Real.pi : ℝ)⁻¹ : ℂ)).mul_const (φ w_d)
    have h_eq_br : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ,
        ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)) =
        bromwichHalfPlane δ (fun z : ℂ ↦ ((-1 : ℂ) - z)⁻¹ ^ 2) t := by
      rw [bromwichHalfPlane_def, verticalLineIntegral_def]
      simp only [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 2
      funext u
      ring
    convert hlim using 2
    · dsimp only [id_eq]
    · rw [h_eq_br, bromwichHalfPlane_neg_one_sq hδ ht]
  have h_lim_sum : Tendsto
      (fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∑ k : Fin m,
        (∫ u in (-R)..R,
          (∏ l : Fin (k.val + 1),
            (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
              ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
          φ (polePolyInvOp A
            (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
            ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩))
      atTop (𝓝 0) := by
    have h_each : ∀ k : Fin m,
        Tendsto
          (fun R : ℝ ↦ (∫ u in (-R)..R,
            (∏ l : Fin (k.val + 1),
              (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
                ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
            φ (polePolyInvOp A
              (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
              ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩))
          atTop (𝓝 0) := by
      intro k
      simpa using (tendsto_intervalIntegral_polePrefix_cexp
        (fun l : Fin (k.val + 1) ↦ s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩)
        ht (fun l ↦ hs _)).mul_const _
    have h_sum_lim : ∀ s_idx : Finset (Fin m),
        Tendsto
          (fun R : ℝ ↦ ∑ k ∈ s_idx,
            (∫ u in (-R)..R,
              (∏ l : Fin (k.val + 1),
                (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
                  ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
                Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
              φ (polePolyInvOp A
                (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
                ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩))
          atTop (𝓝 0) := by
      intro s_idx
      induction s_idx using Finset.induction_on with
      | empty => simp
      | @insert a s_idx ha ih =>
        simpa only [Finset.sum_insert ha, zero_add] using (h_each a).add ih
    simpa using (h_sum_lim Finset.univ).const_mul ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  have h_tot := ((h_lim_Fd.sub h_lim_e1).sub h_lim_e2).add h_lim_sum
  have h_lim_val : bromwichHalfPlane δ F_d t - (-Complex.exp (-t)) * φ (x : X) -
      ((t : ℂ) * Real.exp (-t)) * φ w_d + 0 = φ (S.realOperator t (x : X)) := by
    rw [hFd_eq_psi]
    dsimp [ψ]
    simp only [neg_one_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  rw [h_lim_val] at h_tot
  have h_eq_R : (fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
      φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I))) =
      fun R : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ u in (-R)..R,
        F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) -
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
          ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ (x : X) -
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u in (-R)..R,
          ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d +
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∑ k : Fin m,
          (∫ u in (-R)..R,
            (∏ l : Fin (k.val + 1),
              (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
                ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
            φ (polePolyInvOp A
              (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
              ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩) := by
    ext R
    have h_int_congr : (∫ u in (-R)..R,
        φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I))) =
        (∫ u in (-R)..R, F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) -
        (∫ u in (-R)..R, ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ (x : X) -
        (∫ u in (-R)..R, ((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d +
        ∑ k : Fin m, (∫ u in (-R)..R,
          (∏ l : Fin (k.val + 1),
            (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
              ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
          φ (polePolyInvOp A
            (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
            ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩) := by
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) volume (-R) R := by
        have h := hFd_decay.verticalIntegrable_cexp_mul hδ t
        exact (h.congr (Eventually.of_forall fun u ↦ by ring)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun u : ℝ ↦
          (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ (x : X))
          volume (-R) R := by
        have hne : ∀ u : ℝ, (-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
          intro u heq; have hre := congrArg Complex.re heq; simp at hre; linarith
        exact ((((continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).inv₀ hne).mul
          ((continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).cexp)).mul
          continuous_const).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun u : ℝ ↦
          (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
            Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d) volume (-R) R := by
        have hne : ∀ u : ℝ, (-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
          intro u heq; have hre := congrArg Complex.re heq; simp at hre; linarith
        exact (((((continuous_const.sub (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).inv₀ hne).pow 2).mul
          ((continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).cexp)).mul
          continuous_const).intervalIntegrable _ _
      let g : Fin m → ℝ → ℂ := fun k u ↦
        ((∏ l : Fin (k.val + 1),
          (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
            ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) *
          φ (polePolyInvOp A
            (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
            ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩)
      have hg : ∀ k : Fin m, IntervalIntegrable (g k) volume (-R) R := by
        intro k
        have hne_l : ∀ (l : Fin (k.val + 1)) (u : ℝ),
            s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
              ((δ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
          intro l u heq; have hre := congrArg Complex.re heq; simp at hre
          linarith [hs ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩]
        have hcont_p : Continuous (fun u : ℝ ↦ ∏ l : Fin (k.val + 1),
            (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
              ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) := by
          have haux : ∀ s_idx : Finset (Fin (k.val + 1)),
              Continuous (fun u : ℝ ↦ ∏ l ∈ s_idx,
                (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ -
                  ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) := by
            intro s_idx
            induction s_idx using Finset.induction_on with
            | empty => simp [continuous_const]
            | @insert a s_idx ha ih =>
              simp only [Finset.prod_insert ha]
              exact ((continuous_const.sub (continuous_const.add
                (Complex.continuous_ofReal.mul continuous_const))).inv₀ (hne_l a)).mul ih
          exact haux Finset.univ
        exact ((hcont_p.mul ((continuous_const.mul (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).cexp)).mul
          continuous_const).intervalIntegrable _ _
      have hi4_sub : ∀ s_idx : Finset (Fin m),
          IntervalIntegrable (fun u : ℝ ↦ ∑ k ∈ s_idx, g k u) volume (-R) R := by
        intro s_idx
        induction s_idx using Finset.induction_on with
        | empty => simp
        | @insert a s_idx ha ih =>
          simpa only [Finset.sum_insert ha] using (hg a).add ih
      have hi4 : IntervalIntegrable (fun u : ℝ ↦ ∑ k : Fin m, g k u) volume (-R) R :=
        hi4_sub Finset.univ
      have hsum_int :
          (∫ u in (-R)..R, ∑ k : Fin m, g k u) = ∑ k : Fin m, ∫ u in (-R)..R, g k u := by
        have haux : ∀ s_idx : Finset (Fin m),
            (∫ u in (-R)..R, ∑ k ∈ s_idx, g k u) = ∑ k ∈ s_idx, ∫ u in (-R)..R, g k u := by
          intro s_idx
          induction s_idx using Finset.induction_on with
          | empty => simp
          | @insert a s_idx ha ih =>
            simp only [Finset.sum_insert ha]
            rw [intervalIntegral.integral_add (hg a) (hi4_sub s_idx), ih]
        exact haux Finset.univ
      calc (∫ u in (-R)..R,
            φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I)))
          = ∫ u in (-R)..R, (F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)) -
            (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ (x : X) -
            (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d +
            ∑ k : Fin m, g k u) :=
            intervalIntegral.integral_congr fun u _ ↦ h_pt_id u
        _ = (∫ u in (-R)..R, F_d ((δ : ℂ) + (u : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) -
            (∫ u in (-R)..R, (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ (x : X)) -
            (∫ u in (-R)..R, (((-1 : ℂ) - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ ^ 2 *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I))) * φ w_d) +
            (∫ u in (-R)..R, ∑ k : Fin m, g k u) := by
            rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
              intervalIntegral.integral_sub (hi1.sub hi2) hi3,
              intervalIntegral.integral_sub hi1 hi2]
        _ = _ := by
            rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hsum_int]
            simp only [g, intervalIntegral.integral_mul_const]
    rw [h_int_congr, mul_add, mul_sub, mul_sub]
    simp only [mul_assoc]
  rw [h_eq_R] at htend_sc
  have h_final :
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ u : ℝ,
          φ (regBromwichIntegrand A (poleRegularizer s) t y ((δ : ℂ) + (u : ℂ) * Complex.I)) =
      φ (S.realOperator t (x : X)) :=
    tendsto_nhds_unique htend_sc h_tot
  simpa [smul_eq_mul] using h_final

end BromwichInversion

end Papers.arxiv_2408_07691

end
