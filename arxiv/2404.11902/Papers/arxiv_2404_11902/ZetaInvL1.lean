module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2404_11902.HMinus

import PaperLib.Analysis.MellinTransform.Differential
import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2404_11902.MellinKernels
import Papers.arxiv_2404_11902.ZetaInvMellin

/-!
# Global $L^1(\mathbb{R})$ Integrability of $Z^{-1}F$ on $\mathcal{H}_-$

This module establishes the global Lebesgue integrability `integrable_zetaInv_of_isHMinus` of
$Z^{-1}F$ on $\mathbb{R}$ for every $F \in \mathcal{H}_-$, used in the dominated convergence
and Fubini arguments for Lemma 2.1 and Theorem 1.1 of Xian-Jin Li, *"On the spectrum of a
differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`):

## Main declarations

* `integrable_zetaInv_of_isHMinus`: `Integrable (zetaInv F) volume` whenever `IsHMinus F`.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology

namespace Papers.arxiv_2404_11902

private noncomputable def invZetaExtL1 (s : ℂ) : ℂ :=
  (s - 1) * (riemannZeta₁ s)⁻¹

private lemma invZetaExtL1_eq_inv {s : ℂ} (hs : s ≠ 1) :
    invZetaExtL1 s = (riemannZeta s)⁻¹ :=
  (inv_riemannZeta_eq_sub_mul_of_ne_one hs).symm

private lemma riemannZeta₁_ne_zero_of_one_le_re_l1 {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, riemannZeta₁_one]; exact one_ne_zero
  · rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff h1]; exact riemannZeta_ne_zero_of_one_le_re hs

private lemma differentiableAt_invZetaExtL1 {s : ℂ} (hs : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ invZetaExtL1 s :=
  ((differentiable_id.sub (differentiable_const 1)) s).mul ((differentiable_riemannZeta₁ s).inv hs)

private lemma exists_norm_pow_mul_norm_mellin_strip_le_l1 {F : ℝ → ℂ} (hF : IsHMinus F) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 → ‖s‖ ^ n * ‖mellin F s‖ ≤ M := by
  have hG : IsHMinus (eulerDiffOp^[n] F) := by
    induction n generalizing F with
    | zero => exact hF
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih (eulerDiffOp_mem_HMinus hF)
  let M : ℝ := max (mellinL1Norm (eulerDiffOp^[n] F) (1 / 2) +
    mellinL1Norm (eulerDiffOp^[n] F) 3) 1
  refine ⟨M, by positivity, fun s hs1 hs2 ↦ ?_⟩
  have hid : ‖s‖ ^ n * ‖mellin F s‖ = ‖mellin (eulerDiffOp^[n] F) s‖ := by
    rw [mellin_eulerDiffOp_iterate_of_isHMinus hF n s, norm_mul, norm_pow]
  rw [hid]
  refine (MeasureTheory.norm_mellin_le_mellinL1Norm (eulerDiffOp^[n] F) s).trans ?_
  have hint_half : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (mellinConvergent_of_isHMinus hG (1 / 2)).norm (fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]) measurableSet_Ioi
  have hint_three : IntegrableOn (fun t : ℝ ↦ t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (mellinConvergent_of_isHMinus hG 3).norm (fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]) measurableSet_Ioi
  have hle_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(t : ℂ) ^ ((s.re : ℂ) - 1) • (eulerDiffOp^[n] F) t‖ ≤
      t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ +
        t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ := by
    intro t (ht : 0 < t)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.ofReal_re, Complex.one_re]
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht ht1
          (y := s.re - 1) (z := (1 / 2 : ℝ) - 1) (by linarith))
        (norm_nonneg ((eulerDiffOp^[n] F) t))
      have h2 : 0 ≤ t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ := by positivity
      exact h1.trans (le_add_of_nonneg_right h2)
    · have h1 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ht1.le
          (y := s.re - 1) (z := (3 : ℝ) - 1) (by linarith))
        (norm_nonneg ((eulerDiffOp^[n] F) t))
      have h2 : 0 ≤ t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖ := by positivity
      exact h1.trans (le_add_of_nonneg_left h2)
  have hnorm_re :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (eulerDiffOp^[n] F) t‖) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s.re : ℂ) - 1) • (eulerDiffOp^[n] F) t‖ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rw [← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm, hnorm_re]
  refine (setIntegral_mono_on (mellinConvergent_of_isHMinus hG (s.re : ℂ)).norm
    (hint_half.add hint_three) measurableSet_Ioi hle_pt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hint_half hint_three]
  have heq_half :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖) =
      MeasureTheory.mellinL1Norm (eulerDiffOp^[n] F) (1 / 2) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℂ)).re by norm_num,
      ← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have heq_three :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * ‖(eulerDiffOp^[n] F) t‖) =
      MeasureTheory.mellinL1Norm (eulerDiffOp^[n] F) 3 := by
    rw [show (3 : ℝ) = ((3 : ℂ)).re by norm_num,
      ← MeasureTheory.integral_norm_cpow_smul_Ioi_eq_mellinL1Norm]
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rw [heq_half, heq_three]
  exact le_max_left _ _

private lemma integrable_rpow_neg_two_l1 :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-2 : ℝ)) volume := by
  refine integrable_inv_one_add_sq.mono'
    (((continuous_const.add continuous_abs).rpow_const fun y ↦
      Or.inl (by dsimp; positivity)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy_pos : 0 < 1 + |y| := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), Real.rpow_neg hy_pos.le]
  norm_num
  refine inv_anti₀ (by positivity) ?_
  nlinarith [abs_nonneg y, sq_abs y]

private lemma integrableOn_inv_mul_log_sq_Ioc :
    IntegrableOn (fun x : ℝ ↦ (x * (Real.log x) ^ 2)⁻¹) (Set.Ioc 0 (1 / 2)) := by
  let g : ℝ → ℝ := Set.indicator (Set.Iic (-Real.log 2)) (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
  have hg_int : Integrable g volume := integrable_inv_one_add_sq.indicator measurableSet_Iic
  have hlog_int : IntegrableOn (fun x : ℝ ↦ x⁻¹ * g (Real.log x)) (Set.Ioi 0) := by
    simpa [smul_eq_mul] using (MeasureTheory.integrableOn_comp_log_Ioi_zero g).mpr hg_int
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1 + ((Real.log 2) ^ 2)⁻¹
  have hC_pos : 0 < C := by positivity
  refine (hlog_int.mono_set Set.Ioc_subset_Ioi_self |>.const_mul C).mono'
    (((continuousOn_id.mul
      ((Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) ↦
        ne_of_gt hx.1).pow 2)).inv₀
      fun x (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) ↦ mul_ne_zero (ne_of_gt hx.1) (pow_ne_zero 2
        (Real.log_ne_zero_of_pos_of_ne_one hx.1 (by linarith [hx.2])))).aestronglyMeasurable
      measurableSet_Ioc)
    (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ ?_)
  have hx0 : 0 < x := hx.1
  have hx12 : x ≤ 1 / 2 := hx.2
  have hlog_le : Real.log x ≤ -Real.log 2 := by
    have h1 : Real.log x ≤ Real.log (1 / 2) := Real.log_le_log hx0 hx12
    rw [one_div, Real.log_inv] at h1
    exact h1
  have hlog_neg : Real.log x < 0 := lt_of_le_of_lt hlog_le (neg_lt_zero.mpr hlog2_pos)
  have hsq_ge : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by
    nlinarith
  have hg_val : g (Real.log x) = (1 + (Real.log x) ^ 2)⁻¹ :=
    Set.indicator_of_mem hlog_le _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hx0.le (sq_nonneg _))), hg_val,
    mul_inv, mul_comm (x⁻¹)]
  have h1_le : 1 + (Real.log x) ^ 2 ≤ C * (Real.log x) ^ 2 := by
    dsimp [C]
    have hmul : (1 + ((Real.log 2) ^ 2)⁻¹) * (Real.log x) ^ 2 =
        (Real.log x) ^ 2 + ((Real.log 2) ^ 2)⁻¹ * (Real.log x) ^ 2 := by ring
    rw [hmul]
    have hge1 : 1 ≤ ((Real.log 2) ^ 2)⁻¹ * (Real.log x) ^ 2 := by
      rw [inv_mul_eq_div, one_le_div (sq_pos_of_pos hlog2_pos)]
      exact hsq_ge
    linarith
  have hinv_le : ((Real.log x) ^ 2)⁻¹ ≤ C * (1 + (Real.log x) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have h2 : (1 + (Real.log x) ^ 2) * ((Real.log x) ^ 2)⁻¹ ≤
        (C * (Real.log x) ^ 2) * ((Real.log x) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right h1_le (inv_nonneg.mpr (sq_nonneg _))
    rwa [mul_assoc, mul_inv_cancel₀ (sq_pos_of_neg hlog_neg).ne', mul_one] at h2
  calc ((Real.log x) ^ 2)⁻¹ * x⁻¹ ≤ (C * (1 + (Real.log x) ^ 2)⁻¹) * x⁻¹ :=
        mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hx0.le)
    _ = C * (x⁻¹ * (1 + (Real.log x) ^ 2)⁻¹) := by ring

/-- Global Lebesgue integrability of `zetaInv F` on `ℝ` for every `IsHMinus F`. -/
theorem integrable_zetaInv_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) :
    Integrable (zetaInv F) volume := by
  let ψ : ℂ → ℂ := fun s ↦ mellin F s * invZetaExtL1 s
  let V : Set ℂ := {z : ℂ | 1 / 2 < z.re ∧ riemannZeta₁ z ≠ 0}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne.preimage differentiable_riemannZeta₁.continuous)
  have hψ_diff_V : DifferentiableOn ℂ ψ V := fun z hz ↦
    ((differentiable_mellin_of_isHMinus hF z).mul
      (differentiableAt_invZetaExtL1 hz.2)).differentiableWithinAt
  have hd1_diff_V : DifferentiableOn ℂ (deriv ψ) V := hψ_diff_V.deriv hV_open
  have hd2_diff_V : DifferentiableOn ℂ (deriv (deriv ψ)) V := hd1_diff_V.deriv hV_open
  let g : ℝ → ℂ := fun y ↦ ψ ((1 : ℂ) + (y : ℂ) * Complex.I)
  let g' : ℝ → ℂ := fun y ↦ deriv ψ ((1 : ℂ) + (y : ℂ) * Complex.I) * Complex.I
  let g'' : ℝ → ℂ := fun y ↦ -deriv (deriv ψ) ((1 : ℂ) + (y : ℂ) * Complex.I)
  have hline_mem_V : ∀ y : ℝ, ((1 : ℂ) + (y : ℂ) * Complex.I) ∈ V := fun y ↦
    ⟨by simp; norm_num, riemannZeta₁_ne_zero_of_one_le_re_l1 (by simp)⟩
  have hg_hasDeriv : ∀ y : ℝ, HasDerivAt g (g' y) y := by
    intro y
    have hf : DifferentiableAt ℂ ψ ((1 : ℂ) + (y : ℂ) * Complex.I) :=
      hψ_diff_V.differentiableAt (hV_open.mem_nhds (hline_mem_V y))
    have hpath : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (1 : ℂ))
    have hcomp := hf.hasDerivAt.scomp y hpath
    convert hcomp using 1
    · rfl
    · rw [smul_eq_mul, mul_comm]
  have hg'_hasDeriv : ∀ y : ℝ, HasDerivAt g' (g'' y) y := by
    intro y
    have hf : DifferentiableAt ℂ (deriv ψ) ((1 : ℂ) + (y : ℂ) * Complex.I) :=
      hd1_diff_V.differentiableAt (hV_open.mem_nhds (hline_mem_V y))
    have hpath : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
      simpa using (((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (1 : ℂ))
    have hcomp := (hf.hasDerivAt.scomp y hpath).mul_const Complex.I
    convert hcomp using 1
    · rfl
    · dsimp [g'']
      calc -deriv (deriv ψ) ((1 : ℂ) + (y : ℂ) * Complex.I)
          = deriv (deriv ψ) ((1 : ℂ) + (y : ℂ) * Complex.I) * (Complex.I * Complex.I) := by
            rw [Complex.I_mul_I]; ring
        _ = Complex.I • deriv (deriv ψ) ((1 : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
            rw [smul_eq_mul]; ring
  obtain ⟨Cz, r₀, hCz, hr₀, hr₀_le, _, hzeta_ball⟩ := exists_inv_norm_riemannZeta_le_of_one_le_re
  obtain ⟨M19, hM19, hmellin19⟩ := exists_norm_pow_mul_norm_mellin_strip_le_l1 hF 19
  have hpath_cont : Continuous (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcomp_maps : Set.MapsTo (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I)
      (Set.Icc (-1 : ℝ) 1) V := fun y _ ↦ hline_mem_V y
  obtain ⟨M0_comp, hM0_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ_diff_V.continuousOn.comp hpath_cont.continuousOn hcomp_maps)
  obtain ⟨M1_comp, hM1_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd1_diff_V.continuousOn.comp hpath_cont.continuousOn hcomp_maps)
  obtain ⟨M2_comp, hM2_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_diff_V.continuousOn.comp hpath_cont.continuousOn hcomp_maps)
  let Mcomp : ℝ := max (max (max M0_comp M1_comp) M2_comp) 1
  have hMcomp_pos : 0 < Mcomp := by positivity
  let C0 : ℝ := Cz * M19 * (4 : ℝ) ^ 19
  let C1 : ℝ := C0 * (2 / r₀)
  let C2 : ℝ := C1 * (2 / r₀)
  let Ctot : ℝ := max (4 * Mcomp) (max C0 (max C1 C2))
  have hCtot_pos : 0 < Ctot := by positivity
  have hdecay_all : ∀ y : ℝ,
      ‖g y‖ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) ∧
      ‖g' y‖ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) ∧
      ‖g'' y‖ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) := by
    intro y
    have hy_pos : 0 < 1 + |y| := by positivity
    rcases le_or_gt |y| 1 with hy1 | hy1
    · have hy_icc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy1
      have hpow2 : (1 : ℝ) ≤ 4 * (1 + |y|) ^ (-2 : ℝ) := by
        have h1 : (2 : ℝ) ^ (-2 : ℝ) ≤ (1 + |y|) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by norm_num)
        rw [Real.rpow_neg hy_pos.le]
        norm_num at h1 ⊢; linarith
      have hMcomp_bd : Mcomp ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) := by
        calc Mcomp = Mcomp * 1 := by ring
          _ ≤ Mcomp * (4 * (1 + |y|) ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow2 hMcomp_pos.le
          _ = (4 * Mcomp) * (1 + |y|) ^ (-2 : ℝ) := by ring
          _ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy_pos.le _)
      refine ⟨?_, ?_, ?_⟩
      · exact (hM0_comp y hy_icc).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hMcomp_bd)))
      · dsimp [g']; rw [norm_mul, Complex.norm_I, mul_one]
        exact (hM1_comp y hy_icc).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hMcomp_bd)))
      · dsimp [g'']; rw [norm_neg]
        exact (hM2_comp y hy_icc).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans hMcomp_bd))
    · let c : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
      let R : ℝ := r₀ * (1 + |y|) ^ (-6 : ℝ)
      let r : ℝ := (r₀ / 2) * (1 + |y|) ^ (-6 : ℝ)
      have hR_pos : 0 < R := by positivity
      have hr_pos : 0 < r := by positivity
      have hR_le : R ≤ 1 / 4 := by
        have hp : (1 + |y|) ^ (-6 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg y]) (by norm_num)
        calc R = r₀ * (1 + |y|) ^ (-6 : ℝ) := rfl
          _ ≤ r₀ * 1 := mul_le_mul_of_nonneg_left hp hr₀.le
          _ ≤ 1 / 4 := by linarith
      have hball_V : Metric.closedBall c R ⊆ V := by
        intro z hz
        rw [Metric.mem_closedBall, Complex.dist_eq] at hz
        have hre_ge : 1 / 2 < z.re := by
          have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
          have h2 : (z - c).re = z.re - 1 := by simp [c]
          rw [h2, abs_le] at h1
          linarith [h1.1, hz, hR_le]
        have hz_ne1 : z ≠ 1 := (hzeta_ball y z hy1.le (by
          rw [Metric.mem_closedBall, Complex.dist_eq]; exact hz)).1
        have hzeta_ne : riemannZeta z ≠ 0 := (hzeta_ball y z hy1.le (by
          rw [Metric.mem_closedBall, Complex.dist_eq]; exact hz)).2.1
        have hz1_ne : riemannZeta₁ z ≠ 0 := by
          rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff hz_ne1]; exact hzeta_ne
        exact ⟨hre_ge, hz1_ne⟩
      have hψ_ball_bd : ∀ z ∈ Metric.closedBall c R,
          ‖ψ z‖ ≤ C0 * (1 + |y|) ^ (-14 : ℝ) := by
        intro z hz
        have hz_dist : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
        have hz_re1 : 1 / 2 ≤ z.re := (hball_V hz).1.le
        have hz_re2 : z.re ≤ 3 := by
          have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
          have h2 : (z - c).re = z.re - 1 := by simp [c]
          rw [h2, abs_le] at h1
          linarith [h1.2, hz_dist, hR_le]
        have hnorm_z : 1 + |y| ≤ 4 * ‖z‖ := by
          have him1 : |(z - c).im| ≤ ‖z - c‖ := Complex.abs_im_le_norm _
          have him2 : (z - c).im = z.im - y := by simp [c]
          rw [him2, abs_le] at him1
          have hy_abs : |y| ≤ |z.im| + 1 / 4 := by
            rcases le_total 0 y with hy0 | hy0
            · rw [abs_of_nonneg hy0]
              have : z.im ≤ |z.im| := le_abs_self _
              linarith [him1.1]
            · rw [abs_of_nonpos hy0]
              have : -z.im ≤ |z.im| := neg_le_abs _
              linarith [him1.2]
          linarith [Complex.abs_im_le_norm z]
        have hm19 : ‖mellin F z‖ ≤ M19 * (4 : ℝ) ^ 19 * (1 + |y|) ^ (-19 : ℝ) := by
          have hp19 : ((1 + |y|) / 4) ^ 19 ≤ ‖z‖ ^ 19 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 19
          have h1 : ((1 + |y|) / 4) ^ 19 * ‖mellin F z‖ ≤ M19 :=
            (mul_le_mul_of_nonneg_right hp19 (norm_nonneg _)).trans
              (hmellin19 z hz_re1 hz_re2)
          rw [Real.rpow_neg hy_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
          rw [div_pow, ← Real.rpow_natCast (1 + |y|) 19] at h1
          calc ‖mellin F z‖ * (1 + |y|) ^ (19 : ℝ)
              = (4 : ℝ) ^ 19 * (((1 + |y|) ^ (19 : ℝ) / (4 : ℝ) ^ 19) * ‖mellin F z‖) := by ring
            _ ≤ (4 : ℝ) ^ 19 * M19 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = M19 * (4 : ℝ) ^ 19 := by ring
        obtain ⟨hz_ne1, _, hz_inv_bd⟩ := hzeta_ball y z hy1.le hz
        have hinv_bd : ‖invZetaExtL1 z‖ ≤ Cz * (1 + |y|) ^ (5 : ℝ) := by
          rw [invZetaExtL1_eq_inv hz_ne1, norm_inv]
          norm_num
          exact hz_inv_bd
        dsimp [ψ]; rw [norm_mul]
        calc ‖mellin F z‖ * ‖invZetaExtL1 z‖
            ≤ (M19 * (4 : ℝ) ^ 19 * (1 + |y|) ^ (-19 : ℝ)) * (Cz * (1 + |y|) ^ (5 : ℝ)) :=
              mul_le_mul hm19 hinv_bd (norm_nonneg _) (by positivity)
          _ = C0 * ((1 + |y|) ^ (-19 : ℝ) * (1 + |y|) ^ (5 : ℝ)) := by dsimp [C0]; ring
          _ = C0 * (1 + |y|) ^ (-14 : ℝ) := by
              rw [← Real.rpow_add hy_pos]; congr 2; ring
      have hd1_ball_bd : ∀ w ∈ Metric.closedBall c r,
          ‖deriv ψ w‖ ≤ C1 * (1 + |y|) ^ (-8 : ℝ) := by
        intro w hw
        have hsub_R : Metric.closedBall w r ⊆ Metric.closedBall c R := by
          intro z hz
          rw [Metric.mem_closedBall] at hw hz ⊢
          calc dist z c ≤ dist z w + dist w c := dist_triangle z w c
            _ ≤ r + r := add_le_add hz hw
            _ = R := by dsimp [r, R]; ring
        have hd_on : DifferentiableOn ℂ ψ (Metric.closedBall w r) :=
          hψ_diff_V.mono (hsub_R.trans hball_V)
        have hdiff_cl : DiffContOnCl ℂ ψ (Metric.ball w r) :=
          ⟨hd_on.mono Metric.ball_subset_closedBall, by
            rw [closure_ball w hr_pos.ne']; exact hd_on.continuousOn⟩
        refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff_cl
          fun z hz ↦ hψ_ball_bd z (hsub_R (Metric.sphere_subset_closedBall hz))).trans_eq ?_
        dsimp [C1, r]
        rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hy_pos.le, Real.rpow_neg hy_pos.le]
        norm_num
        field_simp [hr₀.ne', hy_pos.ne']
      have hd2_bd : ‖deriv (deriv ψ) c‖ ≤ C2 * (1 + |y|) ^ (-2 : ℝ) := by
        have hd_on : DifferentiableOn ℂ (deriv ψ) (Metric.closedBall c r) :=
          hd1_diff_V.mono ((Metric.closedBall_subset_closedBall (by dsimp [r, R]; linarith)).trans
            hball_V)
        have hdiff_cl : DiffContOnCl ℂ (deriv ψ) (Metric.ball c r) :=
          ⟨hd_on.mono Metric.ball_subset_closedBall, by
            rw [closure_ball c hr_pos.ne']; exact hd_on.continuousOn⟩
        refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff_cl
          fun w hw ↦ hd1_ball_bd w (Metric.sphere_subset_closedBall hw)).trans_eq ?_
        dsimp [C2, r]
        rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hy_pos.le, Real.rpow_neg hy_pos.le]
        norm_num
        field_simp [hr₀.ne', hy_pos.ne']
      have hpow14_le : (1 + |y|) ^ (-14 : ℝ) ≤ (1 + |y|) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
      have hpow8_le : (1 + |y|) ^ (-8 : ℝ) ≤ (1 + |y|) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
      refine ⟨?_, ?_, ?_⟩
      · calc ‖g y‖ ≤ C0 * (1 + |y|) ^ (-14 : ℝ) :=
              hψ_ball_bd c (Metric.mem_closedBall_self hR_pos.le)
          _ ≤ C0 * (1 + |y|) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow14_le (by positivity)
          _ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
                (Real.rpow_nonneg hy_pos.le _)
      · dsimp [g']; rw [norm_mul, Complex.norm_I, mul_one]
        calc ‖deriv ψ c‖ ≤ C1 * (1 + |y|) ^ (-8 : ℝ) :=
              hd1_ball_bd c (Metric.mem_closedBall_self hr_pos.le)
          _ ≤ C1 * (1 + |y|) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow8_le (by positivity)
          _ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
                (Real.rpow_nonneg hy_pos.le _)
      · dsimp [g'']; rw [norm_neg]
        calc ‖deriv (deriv ψ) c‖ ≤ C2 * (1 + |y|) ^ (-2 : ℝ) := hd2_bd
          _ ≤ Ctot * (1 + |y|) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
                (Real.rpow_nonneg hy_pos.le _)
  have hg_int : Integrable g volume :=
    (integrable_rpow_neg_two_l1.const_mul Ctot).mono'
      (continuous_iff_continuousAt.mpr fun y ↦ (hg_hasDeriv y).continuousAt).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ (hdecay_all y).1)
  have hg'_int : Integrable g' volume :=
    (integrable_rpow_neg_two_l1.const_mul Ctot).mono'
      (continuous_iff_continuousAt.mpr fun y ↦ (hg'_hasDeriv y).continuousAt).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ (hdecay_all y).2.1)
  have hg''_int : Integrable g'' volume :=
    (integrable_rpow_neg_two_l1.const_mul Ctot).mono'
      ((hd2_diff_V.continuousOn.comp_continuous hpath_cont hline_mem_V).neg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ (hdecay_all y).2.2)
  let Cibp : ℝ := (2 * π)⁻¹ * ∫ y : ℝ, ‖g'' y‖
  have hsmall_bd : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      ‖zetaInv F x‖ ≤ Cibp * (x * (Real.log x) ^ 2)⁻¹ := by
    intro x hx0 hx12
    have hx_ne1 : x ≠ 1 := by linarith
    let a : ℝ := -Real.log x
    have ha_ne : a ≠ 0 := neg_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hx0 hx_ne1)
    let c : ℂ := (a : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha_ne) Complex.I_ne_zero
    let e : ℝ → ℂ := fun y : ℝ ↦ Complex.exp (c * (y : ℂ))
    have he_norm : ∀ y : ℝ, ‖e y‖ = 1 := fun y ↦ by
      have h1 : c * (y : ℂ) = ((a * y : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; rw [Complex.ofReal_mul]; ring
      dsimp [e]; rw [h1]; exact Complex.norm_exp_ofReal_mul_I (a * y)
    have he_hasDeriv : ∀ y : ℝ, HasDerivAt e (c * e y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c y := by
        simpa using (hasDerivAt_id y).ofReal_comp.const_mul c
      simpa [e, mul_comm] using h1.cexp
    have hint_prod : ∀ {f : ℝ → ℂ},
        Integrable f volume → Integrable (fun y : ℝ ↦ f y * e y) volume := by
      intro f hf
      refine hf.norm.mono'
        (hf.aestronglyMeasurable.mul
          (continuous_iff_continuousAt.mpr fun y ↦
            (he_hasDeriv y).continuousAt).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by rw [norm_mul, he_norm y, mul_one])
    have hibp1 : ∫ y : ℝ, g y * (c * e y) = -∫ y : ℝ, g' y * e y :=
      MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun y _ ↦ hg_hasDeriv y) (fun y _ ↦ he_hasDeriv y)
        (((hint_prod hg_int).const_mul c).congr
          (Filter.Eventually.of_forall fun y ↦ by dsimp [Pi.mul_apply]; ring))
        (hint_prod hg'_int) (hint_prod hg_int)
    have hibp2 : ∫ y : ℝ, g' y * (c * e y) = -∫ y : ℝ, g'' y * e y :=
      MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun y _ ↦ hg'_hasDeriv y) (fun y _ ↦ he_hasDeriv y)
        (((hint_prod hg'_int).const_mul c).congr
          (Filter.Eventually.of_forall fun y ↦ by dsimp [Pi.mul_apply]; ring))
        (hint_prod hg''_int) (hint_prod hg'_int)
    have hpull1 : (∫ y : ℝ, g y * (c * e y)) = c * ∫ y : ℝ, g y * e y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    have hpull2 : (∫ y : ℝ, g' y * (c * e y)) = c * ∫ y : ℝ, g' y * e y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    have hsq_eq : c ^ 2 * ∫ y : ℝ, g y * e y = ∫ y : ℝ, g'' y * e y := by
      calc c ^ 2 * ∫ y : ℝ, g y * e y = c * (c * ∫ y : ℝ, g y * e y) := by ring
        _ = c * (-∫ y : ℝ, g' y * e y) := by rw [← hpull1, hibp1]
        _ = -(c * ∫ y : ℝ, g' y * e y) := by ring
        _ = -(-∫ y : ℝ, g'' y * e y) := by rw [← hpull2, hibp2]
        _ = ∫ y : ℝ, g'' y * e y := neg_neg _
    have hnorm_ge : ‖c ^ 2 * ∫ y : ℝ, g y * e y‖ ≤ ∫ y : ℝ, ‖g'' y‖ := by
      rw [hsq_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [norm_mul, he_norm y, mul_one])
    have hc2_norm : ‖c ^ 2‖ = (Real.log x) ^ 2 := by
      rw [norm_pow]
      dsimp [c, a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, Complex.norm_I, mul_one,
        sq_abs]
    rw [norm_mul, hc2_norm] at hnorm_ge
    have hcpow_eq : ∀ y : ℝ, (x : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) =
        (x⁻¹ : ℂ) * e y := by
      intro y
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
        ← Complex.ofReal_log hx0.le]
      dsimp [e, c, a]
      have harg : (Real.log x : ℂ) * -((1 : ℂ) + (y : ℂ) * Complex.I) =
          (-(Real.log x) : ℂ) + (-Real.log x : ℝ) * Complex.I * (y : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx0]
    have hzeta_repr : zetaInv F x = (2 * π)⁻¹ • ((x⁻¹ : ℂ) * ∫ y : ℝ, g y * e y) := by
      rw [zetaInv_eq_mellinInv_one_div_riemannZeta hF hx0, mellinInv]
      have hae : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
      have hcongr_int : (∫ y : ℝ, (x : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) •
          (mellin F ((1 : ℂ) + (y : ℂ) * Complex.I) /
            riemannZeta ((1 : ℂ) + (y : ℂ) * Complex.I))) =
          ∫ y : ℝ, (x⁻¹ : ℂ) * (g y * e y) := by
        refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
        dsimp only
        have hne1 : ((1 : ℂ) + (y : ℂ) * Complex.I) ≠ 1 := by
          intro h1
          have h1' := congrArg Complex.im h1
          simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
            mul_one, mul_zero, add_zero, zero_add] at h1'
          exact hy h1'
        have hpsi : ψ ((1 : ℂ) + (y : ℂ) * Complex.I) =
            mellin F ((1 : ℂ) + (y : ℂ) * Complex.I) /
              riemannZeta ((1 : ℂ) + (y : ℂ) * Complex.I) := by
          dsimp [ψ]; rw [invZetaExtL1_eq_inv hne1, div_eq_mul_inv]
        rw [smul_eq_mul, hcpow_eq y, ← hpsi]
        dsimp [g]; ring
      congr 1
      · exact one_div _
      · rw [Complex.ofReal_one, hcongr_int, integral_const_mul]
    rw [hzeta_repr, norm_smul, norm_mul, Real.norm_of_nonneg (by positivity),
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hlog_sq_pos : 0 < (Real.log x) ^ 2 :=
      sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hx0 hx_ne1)
    have hint_le : ‖∫ y : ℝ, g y * e y‖ ≤ (∫ y : ℝ, ‖g'' y‖) * ((Real.log x) ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hlog_sq_pos, mul_comm]
      exact hnorm_ge
    calc (2 * π)⁻¹ * (x⁻¹ * ‖∫ y : ℝ, g y * e y‖)
        ≤ (2 * π)⁻¹ * (x⁻¹ * ((∫ y : ℝ, ‖g'' y‖) * ((Real.log x) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hx0.le))
            (by positivity)
      _ = Cibp * (x * (Real.log x) ^ 2)⁻¹ := by
          dsimp [Cibp]; rw [mul_inv]; ring
  have hint_small : IntegrableOn (zetaInv F) (Set.Ioc 0 (1 / 2)) := by
    refine (integrableOn_inv_mul_log_sq_Ioc.const_mul Cibp).mono'
      ((continuousOn_zetaInv_Ioi hF).mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable
        measurableSet_Ioc)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ hsmall_bd x hx.1 hx.2)
  obtain ⟨Cbig, hCbig, hbig_bd⟩ := norm_zetaInv_le_rpow hF 2
  have hmax2 : max (2 : ℝ) 2 = 2 := max_self 2
  have hint_large : IntegrableOn (zetaInv F) (Set.Ioi (1 / 2)) := by
    have hrpow2_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi (1 / 2)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine (hrpow2_Ioi.const_mul Cbig).mono'
      ((continuousOn_zetaInv_Ioi hF).mono (Set.Ioi_subset_Ioi (by norm_num))
        |>.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun x (hx : 1 / 2 < x) ↦ ?_)
    have h1 := hbig_bd x (by linarith)
    rwa [hmax2] at h1
  have hint_Ioi : IntegrableOn (zetaInv F) (Set.Ioi 0) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / 2) ∪ Set.Ioi (1 / 2) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    exact hint_small.union hint_large
  have hint_Iio : IntegrableOn (zetaInv F) (Set.Iio 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ zetaInv F (-x)) (Set.Iio 0) := by
      rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
      rw [hpre]
      simpa [Function.comp_def] using hint_Ioi
    exact hcomp.congr_fun (fun x _ ↦ zetaInv_neg F x) measurableSet_Iio
  have hint_Ici : IntegrableOn (zetaInv F) (Set.Ici 0) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hint_univ : IntegrableOn (zetaInv F) Set.univ := by
    rw [← Set.Iio_union_Ici]
    exact hint_Iio.union hint_Ici
  exact integrableOn_univ.mp hint_univ

end Papers.arxiv_2404_11902
