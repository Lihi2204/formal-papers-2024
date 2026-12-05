module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.SolutionSpaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Uniqueness of Cylindrical and Moving-Boundary Solutions (`arXiv:2406.18793`)

Section 4 (`\label{501}`–`\label{eq60}`): `e^x`-weighted `L²` Grönwall uniqueness of classical
three-boundary-condition and eight-boundary-condition solutions on the cylindrical domain
`[0, 1] × [0, T]` and on the moving-boundary closure `movingClosure α β T`, verified under
standard Lean axioms.

## Main declarations

* `cylThreeBCSol_eqOn_of_initial_eq`: uniqueness on `[0, 1] × [0, T]` for three-BC cylindrical
  solutions with equal initial data.
* `cylEightBCSol_eqOn_of_initial_eq`: uniqueness on `[0, 1] × [0, T]` for eight-BC cylindrical
  solutions.
* `movingThreeBCSol_eqOn_of_initial_eq`: uniqueness on `movingClosure α β T` for three-BC
  moving-boundary solutions.
* `movingEightBCSol_eqOn_of_initial_eq`: uniqueness on `movingClosure α β T` for eight-BC
  moving-boundary solutions.

## Source correspondence

* Section 4, Theorem 4.1 (`\label{501}`–`\label{eq60}`): `cylThreeBCSol_eqOn_of_initial_eq`,
  `cylEightBCSol_eqOn_of_initial_eq`, `movingThreeBCSol_eqOn_of_initial_eq`,
  `movingEightBCSol_eqOn_of_initial_eq`.
-/

public section
namespace Papers.arxiv_2406_18793

open Filter MeasureTheory Set Topology intervalIntegral

section Uniqueness

variable {α β : ℝ → ℝ} {γ χ T : ℝ} {u w : ℝ → ℝ → ℂ} {u₀ w₀ : ℝ → ℂ}
variable {v₁ v₂ : ℝ → ℝ → ℂ} {v₀₁ v₀₂ : ℝ → ℂ}

private lemma continuousOn_weightedL2SqNorm {z : ℝ → ℝ → ℂ} {q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hq : ContinuousOn q (Icc 0 1))
    (hz : ContinuousOn (Function.uncurry z) (Icc 0 1 ×ˢ Icc 0 T)) :
    ContinuousOn (fun τ ↦ weightedL2SqNorm q (fun x ↦ z x τ)) (Icc 0 T) := by
  let cx : ℝ → Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let ct : ℝ → Icc (0 : ℝ) T := Set.projIcc 0 T hT
  have hqc : Continuous fun x : Icc (0 : ℝ) 1 ↦ q x :=
    continuousOn_iff_continuous_domRestrict.1 hq
  have hzc : Continuous fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 T) ↦ Function.uncurry z p.1 :=
    continuousOn_iff_continuous_domRestrict.1 hz
  let pair : ℝ × ℝ → ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
    fun p ↦ ⟨((cx p.1).1, (ct p.2).1), ⟨(cx p.1).2, (ct p.2).2⟩⟩
  have hpair : Continuous pair := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))) _
  have hG : Continuous (fun p : ℝ × ℝ ↦ q (cx p.1) * ‖Function.uncurry z (pair p).1‖ ^ 2) :=
    (hqc.comp (continuous_projIcc.comp continuous_fst)).mul
      (((hzc.comp hpair).norm).pow 2)
  have hc : Continuous (Function.uncurry fun τ x ↦
      q (cx x) * ‖Function.uncurry z (pair (x, τ)).1‖ ^ 2) :=
    hG.comp (continuous_snd.prodMk continuous_fst)
  refine (continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1).continuousOn.congr ?_
  intro τ hτ
  dsimp only
  rw [weightedL2SqNorm_apply]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hcx : (cx x : ℝ) = x := by simp [cx, Set.projIcc_of_mem zero_le_one hx]
  have hct : (ct τ : ℝ) = τ := by simp [ct, Set.projIcc_of_mem hT hτ]
  simp [pair, hcx, hct, Function.uncurry_apply_pair]

private lemma compact_pos_bounds_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hpos : ∀ t ∈ Icc 0 T, 0 < f t) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Icc 0 T, m ≤ f t ∧ f t ≤ M := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.2 hT⟩
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨t₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  exact ⟨f t₁, f t₂, hpos t₁ ht₁, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

private lemma compact_norm_bound_prod {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖f (x, t)‖ ≤ M := by
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc 0 T).Nonempty :=
    ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 hT⟩⟩
  obtain ⟨p, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hf.norm
  exact ⟨‖f p‖, norm_nonneg _, fun x hx t ht ↦ hmax ⟨hx, ht⟩⟩

private lemma two_mul_norm_mul_le {ε : ℝ} (hε : 0 < ε) (M a b : ℝ) :
    2 * M * a * b ≤ (M ^ 2 / ε) * a ^ 2 + ε * b ^ 2 := by
  have hsq : 0 ≤ (ε * b - M * a) ^ 2 := sq_nonneg _
  rw [← sub_nonneg]
  have h : (M ^ 2 / ε) * a ^ 2 + ε * b ^ 2 - 2 * M * a * b =
      (ε * b - M * a) ^ 2 / ε := by
    field_simp [hε.ne']
    ring
  rw [h]
  exact div_nonneg hsq hε.le

private lemma gronwall_exp_le_zero {E : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T)
    (hEc : ContinuousOn E (Icc 0 T)) (hE0 : E 0 ≤ 0)
    (hEd : ∀ t ∈ Ioo 0 T, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' ≤ K * E t) :
    ∀ t ∈ Icc 0 T, E t ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * E t
  have hgc : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hEc
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hgc (f' := fun t ↦
      -K * Real.exp (-K * t) * E t + Real.exp (-K * t) * deriv E t) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨E', hE', _⟩ := hEd t ht
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-K * τ)) (-K * Real.exp (-K * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-K)).exp
      rw [hE'.deriv]
      exact (hexp.mul hE').hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨E', hE', hle⟩ := hEd t ht
      rw [hE'.deriv]
      have heq : -K * Real.exp (-K * t) * E t + Real.exp (-K * t) * E' =
          Real.exp (-K * t) * (E' - K * E t) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hle)
  intro t ht
  have hg0 : g 0 ≤ 0 := by simpa [g] using hE0
  have hgt : g t ≤ 0 := (hanti (left_mem_Icc.2 hT) ht ht.1).trans hg0
  nlinarith [Real.exp_pos (-K * t)]

private lemma cylThreeBCSol_eqOn_of_coeffL_bound (hT : 0 < T) (hχ : 0 < χ)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hlt : ∀ t ∈ Icc 0 T, α t < β t)
    {ML : ℝ} (hML : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T, |coeffL α β x t| ≤ ML)
    (hu : IsClassicalCylThreeBCSol α β γ χ T u₀ u)
    (hw : IsClassicalCylThreeBCSol α β γ χ T w₀ w)
    (hinit : ∀ x ∈ Icc 0 1, u₀ x = w₀ x) :
    ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, u x t = w x t := by
  obtain ⟨hru, hpdeu, hiu, hbcu⟩ := isClassicalCylThreeBCSol_iff.1 hu
  obtain ⟨hrw, hpdew, hiw, hbcw⟩ := isClassicalCylThreeBCSol_iff.1 hw
  let z : ℝ → ℝ → ℂ := fun x t ↦ u x t - w x t
  have hz : IsClassicalReg z T := hru.sub hrw
  have hzc : ContinuousOn (Function.uncurry z) (Icc 0 1 ×ˢ Icc 0 T) :=
    (isClassicalReg_iff.1 hz).1
  have hbc : HasThreeBC z T := hasThreeBC_iff.2 fun t ht ↦ by
    have hbu := (hasThreeBC_iff.1 hbcu) t ht
    have hbw := (hasThreeBC_iff.1 hbcw) t ht
    refine ⟨by simp [z, hbu.1, hbw.1], by simp [z, hbu.2.1, hbw.2.1], ?_⟩
    rw [hru.dx_sub hrw ht 1, hbu.2.2, hbw.2.2, sub_zero]
  have hne : ∀ t ∈ Icc 0 T, β t - α t ≠ 0 := fun t ht ↦ (sub_pos.2 (hlt t ht)).ne'
  obtain ⟨pmin, pmax, hpmin, hpbd⟩ := compact_pos_bounds_Icc hT.le
    (continuousOn_widthInv hα hβ hne) fun t ht ↦ widthInv_pos_of_lt (hlt t ht)
  obtain ⟨Mu, _, hMu⟩ := compact_norm_bound_prod hT.le (isClassicalReg_iff.1 hru).1
  obtain ⟨Mw, _, hMw⟩ := compact_norm_bound_prod hT.le (isClassicalReg_iff.1 hrw).1
  let Bmin := pmin ^ 3
  let Bmax := pmax ^ 3
  let Cmax := pmax ^ 2
  have hBmin : 0 < Bmin := pow_pos hpmin 3
  let ε := χ * Bmin
  have hε : 0 < ε := mul_pos hχ hBmin
  let Mγ := |γ| * Cmax
  let K : ℝ := χ * Bmax + Mγ ^ 2 / ε + ML ^ 2 / ε + 2 * (Mu + Mw) * Mw
  let E : ℝ → ℝ := fun τ ↦ weightedL2SqNorm Real.exp (fun x ↦ z x τ)
  have hEc : ContinuousOn E (Icc 0 T) :=
    continuousOn_weightedL2SqNorm hT.le Real.continuous_exp.continuousOn hzc
  have hE0 : E 0 ≤ 0 := by
    have hz0 : ∀ x ∈ uIcc (0 : ℝ) 1, Real.exp x * ‖z x 0‖ ^ 2 = 0 := fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      simp [z, hiu x hx, hiw x hx, hinit x hx]
    rw [show E 0 = 0 by simp [E, weightedL2SqNorm_apply, integral_congr hz0]]
  have hEd : ∀ t ∈ Ioo 0 T, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' ≤ K * E t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hq : ContDiff ℝ 3 Real.exp := Real.contDiff_exp.of_le le_top
    have hI : ContinuousOn (fun x ↦ coeffI α β x t) (Icc 0 1) := by
      have hL : ContinuousOn (fun x ↦ coeffL α β x t) (Icc 0 1) := by
        simp only [coeffL_def]
        exact continuousOn_const.sub
          ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL)).congr
        fun x _ ↦ coeffI_apply α β x t
    let R : ℝ → ℂ := fun x ↦ ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t - ((‖w x t‖ ^ 2 : ℝ) : ℂ) * w x t
    have hR : ContinuousOn R (Icc 0 1) := by
      have huc := hru.continuousOn_u_x ht'
      have hwc := hrw.continuousOn_u_x ht'
      exact ((Complex.continuous_ofReal.comp_continuousOn (huc.norm.pow 2)).mul huc).sub
        ((Complex.continuous_ofReal.comp_continuousOn (hwc.norm.pow 2)).mul hwc)
    have hpde : ∀ x ∈ Ioo 0 1,
        Complex.I * dt z x t + Complex.I * (χ : ℂ) * (coeffB α β t : ℂ) * dxxx z x t +
          (γ : ℂ) * (coeffC α β t : ℂ) * dxx z x t + coeffI α β x t * dx z x t = R x := by
      intro x hx
      have hpu := hpdeu x hx t ht
      have hpw := hpdew x hx t ht
      rw [hnlsOp_apply] at hpu hpw
      have hx' := Ioo_subset_Icc_self hx
      rw [hru.dt_sub hrw hx' ht', hru.dxxx_sub hrw ht' x, hru.dxx_sub hrw ht' x,
        hru.dx_sub hrw ht' x]
      linear_combination hpu - hpw
    have hd := hasDerivAt_weightedL2SqNorm_of_pde_eq hz hbc hq hI hR ht hpde
    refine ⟨_, hd, ?_⟩
    have hpt_bd := hpbd t ht'
    have hB_lo : Bmin ≤ coeffB α β t := by
      rw [coeffB_apply]; exact pow_le_pow_left₀ hpmin.le hpt_bd.1 3
    have hB_hi : coeffB α β t ≤ Bmax := by
      rw [coeffB_apply]; exact pow_le_pow_left₀ (hpmin.le.trans hpt_bd.1) hpt_bd.2 3
    have hC_hi : |coeffC α β t| ≤ Cmax := by
      rw [coeffC_apply, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hpmin.le.trans hpt_bd.1) hpt_bd.2 2
    have hq3 : weightedL2SqNorm (iteratedDeriv 3 Real.exp) (fun x ↦ z x t) = E t := by
      simp [E, iteratedDeriv_eq_iterate]
    have hq1 : weightedL2SqNorm (deriv Real.exp) (fun x ↦ dx z x t) =
        weightedL2SqNorm Real.exp (fun x ↦ dx z x t) := by
      simp [Real.deriv_exp]
    let D := weightedL2SqNorm Real.exp (fun x ↦ dx z x t)
    have hE_nonneg : 0 ≤ E t := weightedL2SqNorm_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    have hD_nonneg : 0 ≤ D := weightedL2SqNorm_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    have hz_int : IntervalIntegrable (fun x ↦ Real.exp x * ‖z x t‖ ^ 2) volume 0 1 :=
      (Real.continuous_exp.continuousOn.mul
        ((hz.continuousOn_u_x ht').norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hdx_int : IntervalIntegrable (fun x ↦ Real.exp x * ‖dx z x t‖ ^ 2) volume 0 1 :=
      (Real.continuous_exp.continuousOn.mul
        ((hz.continuousOn_dx_x ht').norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hγ_int : IntervalIntegrable
        (fun x ↦ 2 * γ * coeffC α β t * (deriv Real.exp x * (star (z x t) * dx z x t).im))
        volume 0 1 :=
      (continuousOn_const.mul ((Real.continuous_exp.continuousOn.congr
        fun x _ ↦ by rw [Real.deriv_exp]).mul
        (Complex.imCLM.continuous.comp_continuousOn
          ((hz.continuousOn_u_x ht').star.mul
            (hz.continuousOn_dx_x ht'))))).intervalIntegrable_of_Icc zero_le_one
    have hI_int : IntervalIntegrable
        (fun x ↦ -2 * (Real.exp x * (coeffI α β x t * star (z x t) * dx z x t).im))
        volume 0 1 :=
      (continuousOn_const.mul (Real.continuous_exp.continuousOn.mul
        (Complex.imCLM.continuous.comp_continuousOn
          ((hI.mul (hz.continuousOn_u_x ht').star).mul
            (hz.continuousOn_dx_x ht'))))).intervalIntegrable_of_Icc zero_le_one
    have hR_int : IntervalIntegrable
        (fun x ↦ 2 * (Real.exp x * (R x * star (z x t)).im)) volume 0 1 :=
      (continuousOn_const.mul (Real.continuous_exp.continuousOn.mul
        (Complex.imCLM.continuous.comp_continuousOn
          (hR.mul (hz.continuousOn_u_x ht').star)))).intervalIntegrable_of_Icc zero_le_one
    have hγ_bd : 2 * γ * coeffC α β t *
        (∫ x in (0 : ℝ)..1, deriv Real.exp x * (star (z x t) * dx z x t).im) ≤
        (Mγ ^ 2 / ε) * E t + ε * D := by
      rw [← intervalIntegral.integral_const_mul]
      have hrhs : (Mγ ^ 2 / ε) * E t + ε * D =
          ∫ x in (0 : ℝ)..1, Real.exp x * ((Mγ ^ 2 / ε) * ‖z x t‖ ^ 2 + ε * ‖dx z x t‖ ^ 2) := by
        simp only [E, D, weightedL2SqNorm_apply]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hz_int.const_mul _) (hdx_int.const_mul _)]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hrhs]
      have hrhs_int : IntervalIntegrable (fun x ↦ Real.exp x * ((Mγ ^ 2 / ε) * ‖z x t‖ ^ 2 +
          ε * ‖dx z x t‖ ^ 2)) volume 0 1 :=
        (Real.continuous_exp.continuousOn.mul
          ((continuousOn_const.mul ((hz.continuousOn_u_x ht').norm.pow 2)).add
            (continuousOn_const.mul
              ((hz.continuousOn_dx_x ht').norm.pow 2)))).intervalIntegrable_of_Icc zero_le_one
      refine intervalIntegral.integral_mono_on zero_le_one hγ_int hrhs_int fun x _ ↦ ?_
      rw [Real.deriv_exp]
      have him : |(star (z x t) * dx z x t).im| ≤ ‖z x t‖ * ‖dx z x t‖ := by
        simpa [norm_mul, norm_star] using
          Complex.abs_im_le_norm (star (z x t) * dx z x t)
      have h1 : 2 * γ * coeffC α β t * (Real.exp x * (star (z x t) * dx z x t).im) ≤
          Real.exp x * (2 * Mγ * ‖z x t‖ * ‖dx z x t‖) := by
        have hM : |γ * coeffC α β t| ≤ Mγ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hC_hi (abs_nonneg _)
        have hmul : (γ * coeffC α β t) * (star (z x t) * dx z x t).im ≤
            Mγ * (‖z x t‖ * ‖dx z x t‖) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hM him (abs_nonneg _) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        calc 2 * γ * coeffC α β t * (Real.exp x * (star (z x t) * dx z x t).im)
            = Real.exp x * (2 * ((γ * coeffC α β t) * (star (z x t) * dx z x t).im)) := by ring
          _ ≤ Real.exp x * (2 * (Mγ * (‖z x t‖ * ‖dx z x t‖))) := by gcongr
          _ = Real.exp x * (2 * Mγ * ‖z x t‖ * ‖dx z x t‖) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        (two_mul_norm_mul_le hε Mγ ‖z x t‖ ‖dx z x t‖) (Real.exp_pos _).le)
    have hI_bd : -2 * (∫ x in (0 : ℝ)..1,
        Real.exp x * (coeffI α β x t * star (z x t) * dx z x t).im) ≤
        (ML ^ 2 / ε) * E t + ε * D := by
      rw [← intervalIntegral.integral_const_mul]
      have hrhs : (ML ^ 2 / ε) * E t + ε * D =
          ∫ x in (0 : ℝ)..1, Real.exp x * ((ML ^ 2 / ε) * ‖z x t‖ ^ 2 + ε * ‖dx z x t‖ ^ 2) := by
        simp only [E, D, weightedL2SqNorm_apply]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hz_int.const_mul _) (hdx_int.const_mul _)]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hrhs]
      have hrhs_int : IntervalIntegrable (fun x ↦ Real.exp x * ((ML ^ 2 / ε) * ‖z x t‖ ^ 2 +
          ε * ‖dx z x t‖ ^ 2)) volume 0 1 :=
        (Real.continuous_exp.continuousOn.mul
          ((continuousOn_const.mul ((hz.continuousOn_u_x ht').norm.pow 2)).add
            (continuousOn_const.mul
              ((hz.continuousOn_dx_x ht').norm.pow 2)))).intervalIntegrable_of_Icc zero_le_one
      refine intervalIntegral.integral_mono_on zero_le_one hI_int hrhs_int fun x hx ↦ ?_
      have him : |(coeffI α β x t * star (z x t) * dx z x t).im| ≤
          ML * ‖z x t‖ * ‖dx z x t‖ := by
        have hna := Complex.abs_im_le_norm (coeffI α β x t * star (z x t) * dx z x t)
        rw [norm_mul, norm_mul, norm_star, norm_coeffI] at hna
        exact hna.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hML x hx t ht) (norm_nonneg _)) (norm_nonneg _))
      have h1 : -2 * (Real.exp x * (coeffI α β x t * star (z x t) * dx z x t).im) ≤
          Real.exp x * (2 * ML * ‖z x t‖ * ‖dx z x t‖) := by
        calc -2 * (Real.exp x * (coeffI α β x t * star (z x t) * dx z x t).im)
            = Real.exp x * (2 * -(coeffI α β x t * star (z x t) * dx z x t).im) := by ring
          _ ≤ Real.exp x * (2 * |(coeffI α β x t * star (z x t) * dx z x t).im|) := by
              gcongr; exact neg_le_abs _
          _ ≤ Real.exp x * (2 * (ML * ‖z x t‖ * ‖dx z x t‖)) := by gcongr
          _ = Real.exp x * (2 * ML * ‖z x t‖ * ‖dx z x t‖) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        (two_mul_norm_mul_le hε ML ‖z x t‖ ‖dx z x t‖) (Real.exp_pos _).le)
    have hR_bd : 2 * (∫ x in (0 : ℝ)..1, Real.exp x * (R x * star (z x t)).im) ≤
        2 * (Mu + Mw) * Mw * E t := by
      rw [← intervalIntegral.integral_const_mul]
      have hrhs : 2 * (Mu + Mw) * Mw * E t =
          ∫ x in (0 : ℝ)..1, Real.exp x * (2 * (Mu + Mw) * Mw * ‖z x t‖ ^ 2) := by
        simp only [E, weightedL2SqNorm_apply, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hrhs]
      have hrhs_int : IntervalIntegrable
          (fun x ↦ Real.exp x * (2 * (Mu + Mw) * Mw * ‖z x t‖ ^ 2)) volume 0 1 :=
        (Real.continuous_exp.continuousOn.mul
          (continuousOn_const.mul ((hz.continuousOn_u_x ht').norm.pow 2))).intervalIntegrable_of_Icc
          zero_le_one
      refine intervalIntegral.integral_mono_on zero_le_one hR_int hrhs_int fun x hx ↦ ?_
      have hR_eq : R x * star (z x t) =
          ((‖u x t‖ ^ 2 : ℝ) : ℂ) * (z x t * star (z x t)) +
            (((‖u x t‖ ^ 2 - ‖w x t‖ ^ 2 : ℝ) : ℂ) * (w x t * star (z x t))) := by
        simp only [R, z]; push_cast; ring
      have him0 : (((‖u x t‖ ^ 2 : ℝ) : ℂ) * (z x t * star (z x t))).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
      have him : (R x * star (z x t)).im =
          (‖u x t‖ ^ 2 - ‖w x t‖ ^ 2) * (w x t * star (z x t)).im := by
        rw [hR_eq, Complex.add_im, him0, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      have hMu_nn : 0 ≤ Mu := (norm_nonneg _).trans (hMu x hx t ht')
      have hMw_nn : 0 ≤ Mw := (norm_nonneg _).trans (hMw x hx t ht')
      have hdiff : |‖u x t‖ ^ 2 - ‖w x t‖ ^ 2| ≤ (Mu + Mw) * ‖z x t‖ := by
        rw [show ‖u x t‖ ^ 2 - ‖w x t‖ ^ 2 = (‖u x t‖ + ‖w x t‖) * (‖u x t‖ - ‖w x t‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (add_le_add (hMu x hx t ht') (hMw x hx t ht'))
          (abs_norm_sub_norm_le (u x t) (w x t)) (abs_nonneg _) (add_nonneg hMu_nn hMw_nn)
      have hpt : (R x * star (z x t)).im ≤ (Mu + Mw) * Mw * ‖z x t‖ ^ 2 := by
        rw [him]
        calc (‖u x t‖ ^ 2 - ‖w x t‖ ^ 2) * (w x t * star (z x t)).im
            ≤ |‖u x t‖ ^ 2 - ‖w x t‖ ^ 2| * |(w x t * star (z x t)).im| :=
              (le_abs_self _).trans (by rw [abs_mul])
          _ ≤ (Mu + Mw) * ‖z x t‖ * (Mw * ‖z x t‖) := by
              refine mul_le_mul hdiff ?_ (abs_nonneg _)
                (mul_nonneg (add_nonneg hMu_nn hMw_nn) (norm_nonneg _))
              have hb := Complex.abs_im_le_norm (w x t * star (z x t))
              rw [norm_mul, norm_star] at hb
              exact hb.trans (mul_le_mul_of_nonneg_right (hMw x hx t ht') (norm_nonneg _))
          _ = (Mu + Mw) * Mw * ‖z x t‖ ^ 2 := by ring
      calc 2 * (Real.exp x * (R x * star (z x t)).im)
          = Real.exp x * (2 * (R x * star (z x t)).im) := by ring
        _ ≤ Real.exp x * (2 * ((Mu + Mw) * Mw * ‖z x t‖ ^ 2)) := by gcongr
        _ = Real.exp x * (2 * (Mu + Mw) * Mw * ‖z x t‖ ^ 2) := by ring
    have hbdry : -χ * coeffB α β t * Real.exp 0 * ‖dx z 0 t‖ ^ 2 ≤ 0 := by
      have hBp : 0 < coeffB α β t := hBmin.trans_le hB_lo
      have hpos_prod : 0 ≤ χ * coeffB α β t * Real.exp 0 * ‖dx z 0 t‖ ^ 2 := by positivity
      linarith
    have hcoeffB : χ * coeffB α β t * E t ≤ χ * Bmax * E t := by
      gcongr
    have hD_cancel : -3 * χ * coeffB α β t * D + 2 * ε * D ≤ 0 := by
      have : 2 * ε ≤ 3 * χ * coeffB α β t := by
        dsimp [ε]; nlinarith [hB_lo]
      nlinarith
    rw [hq3, hq1]
    dsimp only [K]
    linarith [hbdry, hcoeffB, hD_cancel, hγ_bd, hI_bd, hR_bd]
  have hE_le : ∀ t ∈ Icc 0 T, E t ≤ 0 := gronwall_exp_le_zero hT.le hEc hE0 hEd
  intro x hx t ht
  have hl2_le : l2SqNorm (fun y ↦ z y t) ≤ E t :=
    l2SqNorm_le_weightedL2SqNorm
      ((hz.continuousOn_u_x ht).norm.pow 2 |>.intervalIntegrable_of_Icc zero_le_one)
      ((Real.continuous_exp.continuousOn.mul
        ((hz.continuousOn_u_x ht).norm.pow 2)).intervalIntegrable_of_Icc zero_le_one)
      fun y hy ↦ Real.one_le_exp hy.1
  have hl2_zero : l2SqNorm (fun y ↦ z y t) = 0 :=
    le_antisymm (hl2_le.trans (hE_le t ht)) (l2SqNorm_nonneg _)
  exact sub_eq_zero.1 (eq_zero_on_Icc_of_l2SqNorm_eq_zero (hz.continuousOn_u_x ht) hl2_zero hx)

/-- Uniqueness of classical cylindrical three-boundary-condition solutions on `[0, 1] × [0, T]`
given equal initial data (`Theorem 4.1`). -/
theorem cylThreeBCSol_eqOn_of_initial_eq (hT : 0 < T) (hχ : 0 < χ)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hlt : ∀ t ∈ Icc 0 T, α t < β t)
    (hu : IsClassicalCylThreeBCSol α β γ χ T u₀ u)
    (hw : IsClassicalCylThreeBCSol α β γ χ T w₀ w)
    (hinit : ∀ x ∈ Icc 0 1, u₀ x = w₀ x) :
    ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, u x t = w x t := by
  have hne : ∀ t ∈ Icc 0 T, β t - α t ≠ 0 := fun t ht ↦ (sub_pos.2 (hlt t ht)).ne'
  have hLc := (continuousOn_coeffL hα hβ hα' hβ' hne).mono
    (prod_mono (subset_univ (Icc (0 : ℝ) 1)) Subset.rfl)
  obtain ⟨ML, _, hML⟩ := compact_norm_bound_prod hT.le hLc
  exact cylThreeBCSol_eqOn_of_coeffL_bound hT hχ hα hβ hlt
    (fun x hx t ht ↦ by simpa [Real.norm_eq_abs] using hML x hx t (Ioo_subset_Icc_self ht))
    hu hw hinit

/-- Uniqueness of classical cylindrical eight-boundary-condition solutions on `[0, 1] × [0, T]`
given equal initial data. -/
theorem cylEightBCSol_eqOn_of_initial_eq (hT : 0 < T) (hχ : 0 < χ)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hlt : ∀ t ∈ Icc 0 T, α t < β t)
    (hu : IsClassicalCylEightBCSol α β γ χ T u₀ u)
    (hw : IsClassicalCylEightBCSol α β γ χ T w₀ w)
    (hinit : ∀ x ∈ Icc 0 1, u₀ x = w₀ x) :
    ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, u x t = w x t :=
  cylThreeBCSol_eqOn_of_initial_eq hT hχ hα hβ hα' hβ' hlt
    hu.isClassicalCylThreeBCSol hw.isClassicalCylThreeBCSol hinit

/-- Uniqueness of classical moving-boundary three-boundary-condition solutions on
`movingClosure α β T` given equal initial data. -/
theorem movingThreeBCSol_eqOn_of_initial_eq (hT : 0 < T) (hχ : 0 < χ)
    (hα : ContDiffOn ℝ 2 α (Icc 0 T)) (hβ : ContDiffOn ℝ 2 β (Icc 0 T))
    (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ)
    (hv : IsClassicalMovingThreeBCSol α β γ χ T v₀₁ v₁)
    (hw : IsClassicalMovingThreeBCSol α β γ χ T v₀₂ v₂)
    (hinit : ∀ ξ ∈ Icc (α 0) (β 0), v₀₁ ξ = v₀₂ ξ) :
    ∀ p ∈ movingClosure α β T, v₁ p.1 p.2 = v₂ p.1 p.2 := by
  have hu₁ := (isClassicalCylThreeBCSol_pullbackMoving_iff hT hα hβ hlt).2 hv
  have hu₂ := (isClassicalCylThreeBCSol_pullbackMoving_iff hT hα hβ hlt).2 hw
  have hinit_cyl : ∀ x ∈ Icc (0 : ℝ) 1,
      v₀₁ (α 0 + (β 0 - α 0) * x) = v₀₂ (α 0 + (β 0 - α 0) * x) := fun x hx ↦ by
    have hpos : 0 < β 0 - α 0 := sub_pos.2 (hlt 0 (left_mem_Icc.2 hT.le))
    refine hinit _ ⟨by nlinarith [hx.1, hpos], by nlinarith [hx.2, hpos]⟩
  have hne : ∀ t ∈ Icc 0 T, β t - α t ≠ 0 := fun t ht ↦ (sub_pos.2 (hlt t ht)).ne'
  obtain ⟨_, pmax, _, hpbd⟩ := compact_pos_bounds_Icc hT.le
    (continuousOn_widthInv hα.continuousOn hβ.continuousOn hne)
    fun t ht ↦ widthInv_pos_of_lt (hlt t ht)
  have hαd : ContinuousOn (derivWithin α (Icc 0 T)) (Icc 0 T) :=
    hα.continuousOn_derivWithin (uniqueDiffOn_Icc hT) (by norm_num)
  have hβd : ContinuousOn (derivWithin β (Icc 0 T)) (Icc 0 T) :=
    hβ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) (by norm_num)
  have hne_Icc : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.2 hT.le⟩
  obtain ⟨t₁, _, hmα⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hαd.norm
  obtain ⟨t₂, _, hmβ⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hβd.norm
  let Mα : ℝ := ‖derivWithin α (Icc 0 T) t₁‖
  let Mβ : ℝ := ‖derivWithin β (Icc 0 T) t₂‖
  let ML : ℝ := (Mα + (Mβ + Mα)) * pmax
  have hML : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T, |coeffL α β x t| ≤ ML := fun x hx t ht ↦ by
    have hnhd : Icc (0 : ℝ) T ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have hda : |deriv α t| ≤ Mα := by
      rw [← Real.norm_eq_abs, ← derivWithin_of_mem_nhds hnhd]
      exact hmα (Ioo_subset_Icc_self ht)
    have hdb : |deriv β t| ≤ Mβ := by
      rw [← Real.norm_eq_abs, ← derivWithin_of_mem_nhds hnhd]
      exact hmβ (Ioo_subset_Icc_self ht)
    have hwt := hpbd t (Ioo_subset_Icc_self ht)
    have hw_nn : 0 ≤ widthInv α β t := (widthInv_pos_of_lt (hlt t (Ioo_subset_Icc_self ht))).le
    rw [coeffL_apply]
    calc |-deriv α t * widthInv α β t - x * (deriv β t - deriv α t) * widthInv α β t|
        ≤ |-deriv α t * widthInv α β t| + |x * (deriv β t - deriv α t) * widthInv α β t| :=
          abs_sub _ _
      _ = |deriv α t| * widthInv α β t + |x| * |deriv β t - deriv α t| * widthInv α β t := by
          simp only [abs_mul, abs_neg, abs_of_nonneg hw_nn]
      _ ≤ Mα * pmax + 1 * (Mβ + Mα) * pmax := by
          refine add_le_add (mul_le_mul hda hwt.2 hw_nn (norm_nonneg _)) ?_
          refine mul_le_mul (mul_le_mul (by rw [abs_of_nonneg hx.1]; exact hx.2)
            ((abs_sub _ _).trans (add_le_add hdb hda)) (abs_nonneg _) zero_le_one) hwt.2
            hw_nn (mul_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = ML := by ring
  have heq := cylThreeBCSol_eqOn_of_coeffL_bound hT hχ hα.continuousOn hβ.continuousOn hlt
    hML hu₁ hu₂ hinit_cyl
  intro p hp
  obtain ⟨hτ, hξ⟩ := mem_movingClosure_iff.1 hp
  have hinv := widthInv_pos_of_lt (hlt p.2 hτ)
  have hx0 : 0 ≤ (p.1 - α p.2) * widthInv α β p.2 := mul_nonneg (sub_nonneg.2 hξ.1) hinv.le
  have hx1 : (p.1 - α p.2) * widthInv α β p.2 ≤ 1 := by
    calc (p.1 - α p.2) * widthInv α β p.2 ≤ (β p.2 - α p.2) * widthInv α β p.2 :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hξ.2 (α p.2)) hinv.le
      _ = 1 := mul_widthInv_self (hne p.2 hτ)
  have hp1 := pushforwardCyl_pullbackMoving (α := α) (β := β) (v := v₁) (ξ := p.1) (τ := p.2)
    (hne p.2 hτ)
  have hp2 := pushforwardCyl_pullbackMoving (α := α) (β := β) (v := v₂) (ξ := p.1) (τ := p.2)
    (hne p.2 hτ)
  rw [← hp1, ← hp2, pushforwardCyl_apply, pushforwardCyl_apply]
  exact heq _ ⟨hx0, hx1⟩ p.2 hτ

/-- Uniqueness of classical moving-boundary eight-boundary-condition solutions on
`movingClosure α β T` given equal initial data. -/
theorem movingEightBCSol_eqOn_of_initial_eq (hT : 0 < T) (hχ : 0 < χ)
    (hα : ContDiffOn ℝ 2 α (Icc 0 T)) (hβ : ContDiffOn ℝ 2 β (Icc 0 T))
    (hlt : ∀ τ ∈ Icc 0 T, α τ < β τ)
    (hv : IsClassicalMovingEightBCSol α β γ χ T v₀₁ v₁)
    (hw : IsClassicalMovingEightBCSol α β γ χ T v₀₂ v₂)
    (hinit : ∀ ξ ∈ Icc (α 0) (β 0), v₀₁ ξ = v₀₂ ξ) :
    ∀ p ∈ movingClosure α β T, v₁ p.1 p.2 = v₂ p.1 p.2 :=
  movingThreeBCSol_eqOn_of_initial_eq hT hχ hα hβ hlt
    hv.isClassicalMovingThreeBCSol hw.isClassicalMovingThreeBCSol hinit

end Uniqueness

end Papers.arxiv_2406_18793
