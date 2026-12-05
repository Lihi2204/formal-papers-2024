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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Exponential `L²` Stability and Critical Eigenmode Disproofs (`arXiv:2406.18793`)

Section 5 (`\label{603}`): `stabWeight`-weighted `L²` exponential stability under the explicit
decay-rate hypothesis `0 < stabDecayRate α₀ β₀ γ χ ML` (`cylThreeBCSol_l2SqNorm_exp_decay`,
`movingThreeBCSol_l2SqNorm_exp_decay`), and critical-mode counterexamples (`critMode`,
`critLinSol`, `l2SqNorm_sub_critLinSol_lower_bound`) refuting the unguarded `e^{-t}` claim of
Theorem 5.1 (`arXiv:2406.18793v1`) at `γ = 2 √3 π, χ = 1`.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section StabilityDecay
variable {α β : ℝ → ℝ} {α₀ β₀ γ χ ML T : ℝ} {u v : ℝ → ℝ → ℂ} {u₀ v₀ : ℝ → ℂ}

/-- Sharp exponential `L²` decay rate
`6 χ β₀⁻³ - (8 γ² α₀⁻¹ / (3 χ) + 32 ML² β₀³ / (3 χ))` arising from `stabWeight`. -/
noncomputable def stabDecayRate (α₀ β₀ γ χ ML : ℝ) : ℝ :=
  6 * χ * β₀⁻¹ ^ 3 - (8 * γ ^ 2 * α₀⁻¹ / (3 * χ) + 32 * ML ^ 2 * β₀ ^ 3 / (3 * χ))
theorem stabDecayRate_def (α₀ β₀ γ χ ML : ℝ) : stabDecayRate α₀ β₀ γ χ ML =
    6 * χ * β₀⁻¹ ^ 3 - (8 * γ ^ 2 * α₀⁻¹ / (3 * χ) + 32 * ML ^ 2 * β₀ ^ 3 / (3 * χ)) := by rfl
@[simp, grind =] theorem stabDecayRate_apply (α₀ β₀ γ χ ML : ℝ) :
    stabDecayRate α₀ β₀ γ χ ML =
      6 * χ * β₀⁻¹ ^ 3 - (8 * γ ^ 2 * α₀⁻¹ / (3 * χ) + 32 * ML ^ 2 * β₀ ^ 3 / (3 * χ)) := by rfl

private lemma continuousOn_weightedL2SqNorm_stab {z : ℝ → ℝ → ℂ} {q : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hq : ContinuousOn q (Icc 0 1))
    (hz : ContinuousOn (Function.uncurry z) (Icc 0 1 ×ˢ Icc 0 T)) :
    ContinuousOn (fun τ ↦ weightedL2SqNorm q (fun x ↦ z x τ)) (Icc 0 T) := by
  let cx := Set.projIcc (0 : ℝ) 1 zero_le_one; let ct := Set.projIcc (0 : ℝ) T hT
  let pair : ℝ × ℝ → ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
    fun p ↦ ⟨((cx p.1).1, (ct p.2).1), ⟨(cx p.1).2, (ct p.2).2⟩⟩
  have hpair : Continuous pair := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))) _
  have hc : Continuous (Function.uncurry fun τ x ↦
      q (cx x) * ‖Function.uncurry z (pair (x, τ)).1‖ ^ 2) :=
    (((continuousOn_iff_continuous_domRestrict.1 hq).comp (continuous_projIcc.comp
      continuous_fst)).mul ((((continuousOn_iff_continuous_domRestrict.1 hz).comp
        hpair).norm).pow 2)).comp (continuous_snd.prodMk continuous_fst)
  refine (continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1).continuousOn.congr fun τ hτ ↦ ?_
  dsimp only; rw [weightedL2SqNorm_apply]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp [pair, cx, ct, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem hT hτ,
    Function.uncurry_apply_pair]

private lemma quad_young_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) : 2 * a * b ≤ ε * a ^ 2 + b ^ 2 / ε := by
  have := div_nonneg (sq_nonneg (ε * a - b)) hε.le
  linarith [show ε * a ^ 2 + b ^ 2 / ε - 2 * a * b = (ε * a - b) ^ 2 / ε by
    field_simp [hε.ne']; ring]
private lemma mul_weightedL2_add_eq {wf wg : ℝ → ℝ} {f g : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable (fun x ↦ wf x * ‖f x‖ ^ 2) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ wg x * ‖g x‖ ^ 2) volume 0 1) :
    a * weightedL2SqNorm wf f + b * weightedL2SqNorm wg g =
      ∫ x in (0 : ℝ)..1, a * (wf x * ‖f x‖ ^ 2) + b * (wg x * ‖g x‖ ^ 2) := by
  simp only [weightedL2SqNorm_apply, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_add (hf.const_mul a) (hg.const_mul b)).symm
private lemma weightedL2SqNorm_one (g : ℝ → ℂ) : weightedL2SqNorm (fun _ ↦ 1) g = l2SqNorm g := by
  simp [weightedL2SqNorm_apply, l2SqNorm_apply]
private lemma l2SqNorm_le_stabWeight {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    l2SqNorm f ≤ weightedL2SqNorm stabWeight f :=
  l2SqNorm_le_weightedL2SqNorm ((hf.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((contDiff_stabWeight.continuous.continuousOn.mul (hf.norm.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one) fun _ hx ↦ one_le_stabWeight hx
private lemma stabWeight_le_four_l2SqNorm {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    weightedL2SqNorm stabWeight f ≤ 4 * l2SqNorm f :=
  weightedL2SqNorm_le_const_mul_l2SqNorm
    ((hf.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((contDiff_stabWeight.continuous.continuousOn.mul (hf.norm.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one) fun _ hx ↦ stabWeight_le_four hx
private lemma im_ofReal_mul_mul_star (r : ℝ) (z : ℂ) : (((r : ℂ) * z) * star z).im = 0 := by
  rw [mul_assoc, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma integral_im_le_weightedL2_add {w wg₁ wg₂ : ℝ → ℝ} {phi dg g : ℝ → ℂ} {c M K : ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hwg₁ : ContinuousOn wg₁ (Icc 0 1))
    (hwg₂ : ContinuousOn wg₂ (Icc 0 1)) (hphi : ContinuousOn phi (Icc 0 1))
    (hdg : ContinuousOn dg (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      c * (w x * (phi x).im) ≤ M * (wg₁ x * ‖dg x‖ ^ 2) + K * (wg₂ x * ‖g x‖ ^ 2)) :
    c * (∫ x in (0 : ℝ)..1, w x * (phi x).im) ≤
      M * weightedL2SqNorm wg₁ dg + K * weightedL2SqNorm wg₂ g := by
  have hint : IntervalIntegrable (fun x ↦ c * (w x * (phi x).im)) volume 0 1 :=
    (continuousOn_const.mul (hw.mul
      (Complex.imCLM.continuous.comp_continuousOn hphi))).intervalIntegrable_of_Icc zero_le_one
  have h1 := (hwg₁.mul (hdg.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h2 := (hwg₂.mul (hg.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [← intervalIntegral.integral_const_mul, mul_weightedL2_add_eq h1 h2]
  exact intervalIntegral.integral_mono_on zero_le_one hint ((h1.const_mul M).add (h2.const_mul K))
    fun x hx ↦ (hpt x hx).trans_eq (by ring)

private lemma integral_deriv_im_young_le {wq wg : ℝ → ℝ} {f df : ℝ → ℂ} {c ε M : ℝ}
    (hε : 0 < ε) (hwq : ContinuousOn wq (Icc 0 1)) (hwg : ContinuousOn wg (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) (hdf : ContinuousOn df (Icc 0 1))
    (hwq_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ wq x)
    (hcoef : ∀ x ∈ Icc (0 : ℝ) 1, wq x * (c / 2) ^ 2 / ε ≤ M * wg x) :
    c * (∫ x in (0 : ℝ)..1, wq x * (star (f x) * df x).im) ≤
      ε * weightedL2SqNorm wq df + M * weightedL2SqNorm wg f := by
  refine integral_im_le_weightedL2_add hwq hwq hwg (hf.star.mul hdf) hdf hf fun x hx ↦ ?_
  have him : |(star (f x) * df x).im| ≤ ‖f x‖ * ‖df x‖ := by
    simpa [norm_mul, norm_star] using Complex.abs_im_le_norm (star (f x) * df x)
  have hle : c * (star (f x) * df x).im ≤ 2 * ‖df x‖ * (|c / 2| * ‖f x‖) := by
    have h1 : c * (star (f x) * df x).im ≤ |c| * (‖f x‖ * ‖df x‖) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left him (abs_nonneg c))
    rw [show |c| = 2 * |c / 2| by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring] at h1
    exact h1.trans_eq (by ring)
  have hpt := mul_le_mul_of_nonneg_left hle (hwq_nn x hx)
  have hy := mul_le_mul_of_nonneg_left (quad_young_le hε ‖df x‖ (|c / 2| * ‖f x‖)) (hwq_nn x hx)
  have hbd : wq x * ((|c / 2| * ‖f x‖) ^ 2 / ε) ≤ M * (wg x * ‖f x‖ ^ 2) := by
    rw [mul_pow, sq_abs, show wq x * ((c / 2) ^ 2 * ‖f x‖ ^ 2 / ε) =
      (wq x * (c / 2) ^ 2 / ε) * ‖f x‖ ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right (hcoef x hx) (sq_nonneg _)).trans_eq (by ring)
  linarith

private lemma gronwall_exp_affine_le {E : ℝ → ℝ} {a C T : ℝ} (hT : 0 ≤ T)
    (hca : C = 0 ∨ a ≠ 0) (hEc : ContinuousOn E (Icc 0 T))
    (hEd : ∀ t ∈ Ioo 0 T, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' ≤ a * E t + C) :
    ∀ t ∈ Icc 0 T, E t ≤ (E 0 + C / a) * Real.exp (a * t) - C / a := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * (E t + C / a)
  have hgc : ContinuousOn g (Icc 0 T) := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.mul (hEc.add continuousOn_const)
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hgc (f' := fun t ↦
      -a * Real.exp (-a * t) * (E t + C / a) + Real.exp (-a * t) * deriv E t) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨E', hE', _⟩ := hEd t ht
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-a * τ)) (-a * Real.exp (-a * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-a)).exp
      rw [hE'.deriv]; exact (hexp.mul (hE'.add_const (C / a))).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨E', hE', hle⟩ := hEd t ht; rw [hE'.deriv]
      have hca_eq : a * (C / a) = C := by
        rcases hca with rfl | ha <;> [simp; exact mul_div_cancel₀ _ ha]
      rw [show -a * Real.exp (-a * t) * (E t + C / a) + Real.exp (-a * t) * E' =
        Real.exp (-a * t) * (E' - (a * E t + a * (C / a))) by ring, hca_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hle)
  intro t ht; have hgt := hanti (left_mem_Icc.2 hT) ht ht.1
  rw [show g 0 = E 0 + C / a by simp [g]] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (a * t)).le
  linarith [show Real.exp (a * t) * g t = E t + C / a by
    dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; simp]

private lemma cylThreeBCSol_l2SqNorm_exp_decay_core (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 T, |coeffL α β x t| ≤ ML)
    (hI_cont : ∀ t ∈ Ioo 0 T, ContinuousOn (fun x ↦ coeffI α β x t) (Icc 0 1))
    (hc : 0 < stabDecayRate α₀ β₀ γ χ ML)
    (hu : IsClassicalCylThreeBCSol α β γ χ T u₀ u) :
    ∀ t ∈ Icc 0 T, l2SqNorm (fun x ↦ u x t) ≤
      4 * l2SqNorm u₀ * Real.exp (-(stabDecayRate α₀ β₀ γ χ ML / 4) * t) := by
  obtain ⟨hru, hpde, hinit, hbc⟩ := isClassicalCylThreeBCSol_iff.1 hu
  let r := stabDecayRate α₀ β₀ γ χ ML
  let E : ℝ → ℝ := fun τ ↦ weightedL2SqNorm stabWeight (fun x ↦ u x τ)
  have hEc := continuousOn_weightedL2SqNorm_stab hT.le
    contDiff_stabWeight.continuous.continuousOn (isClassicalReg_iff.1 hru).1
  have hEd : ∀ t ∈ Ioo 0 T, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' ≤ -(r / 4) * E t + 0 := by
    intro t ht; have ht' := Ioo_subset_Icc_self ht; have ht0 : 0 ≤ t := ht.1.le
    let R : ℝ → ℂ := fun x ↦ ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t
    have huc := hru.continuousOn_u_x ht'; have hdxc := hru.continuousOn_dx_x ht'
    have hR : ContinuousOn R (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (huc.norm.pow 2)).mul huc
    let B := coeffB α β t; let C := coeffC α β t; let L2 := l2SqNorm (fun x ↦ u x t)
    let D := weightedL2SqNorm (deriv stabWeight) (fun x ↦ dx u x t)
    refine ⟨_, hasDerivAt_weightedL2SqNorm_of_pde_eq (χ := χ) (γ := γ) (B := B) (C := C)
      hru hbc (contDiff_stabWeight.of_le le_top) (hI_cont t ht) hR ht (fun x hx ↦ by
        have hp := hpde x hx t ht; rw [hnlsOp_apply] at hp
        dsimp only [R]; exact sub_eq_zero.1 hp), ?_⟩
    have hB_lo := hw.le_coeffB ht0; have hw_pos := hw.widthInv_pos ht0
    have hB_pos : 0 < B := hw.coeffB_pos ht0
    have hε : 0 < (3 / 2 : ℝ) * χ * B := mul_pos (mul_pos (by norm_num) hχ) hB_pos
    have hden : 3 * χ * B ≠ 0 := by positivity
    have hγ_bd : 2 * γ * C * (∫ x in (0 : ℝ)..1,
        deriv stabWeight x * (star (u x t) * dx u x t).im) ≤
        (3 / 2) * χ * B * D + (8 * γ ^ 2 * α₀⁻¹ / (3 * χ)) * L2 := by
      dsimp only [L2]; rw [← weightedL2SqNorm_one (fun x ↦ u x t)]
      refine integral_deriv_im_young_le hε
        (contDiff_stabWeight.continuous_deriv le_top).continuousOn continuousOn_const huc hdxc
        (fun x hx ↦ zero_le_one.trans (one_le_deriv_stabWeight hx)) fun x hx ↦ ?_
      have hC2B : C ^ 2 / B = widthInv α β t := by
        simp only [C, B, coeffC_apply, coeffB_apply]; field_simp [hw_pos.ne']
      have hd4 := deriv_stabWeight_le_four x
      calc deriv stabWeight x * (2 * γ * C / 2) ^ 2 / ((3 / 2) * χ * B)
          = (2 * γ ^ 2 * deriv stabWeight x / (3 * χ)) * (C ^ 2 / B) := by field_simp [hden]
        _ ≤ (2 * γ ^ 2 * 4 / (3 * χ)) * α₀⁻¹ := mul_le_mul (by gcongr)
            (hC2B ▸ hw.widthInv_le ht0) (by positivity) (by positivity)
        _ = (8 * γ ^ 2 * α₀⁻¹ / (3 * χ)) * 1 := by ring
    have hI_bd : -2 * (∫ x in (0 : ℝ)..1,
        stabWeight x * (coeffI α β x t * star (u x t) * dx u x t).im) ≤
        (3 / 2) * χ * B * D + (32 * ML ^ 2 * β₀ ^ 3 / (3 * χ)) * L2 := by
      dsimp only [L2]; rw [← weightedL2SqNorm_one (fun x ↦ u x t)]
      refine integral_im_le_weightedL2_add contDiff_stabWeight.continuous.continuousOn
        (contDiff_stabWeight.continuous_deriv le_top).continuousOn continuousOn_const
        (((hI_cont t ht).mul huc.star).mul hdxc) hdxc huc fun x hx ↦ ?_
      have him : |(coeffI α β x t * star (u x t) * dx u x t).im| ≤ ML * ‖u x t‖ * ‖dx u x t‖ := by
        have hna := Complex.abs_im_le_norm (coeffI α β x t * star (u x t) * dx u x t)
        rw [norm_mul, norm_mul, norm_star, norm_coeffI] at hna
        exact hna.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hL x hx t ht) (norm_nonneg _)) (norm_nonneg _))
      have h2 := (mul_le_mul_of_nonneg_left (neg_le_abs _) (zero_le_one.trans
        (one_le_stabWeight hx))).trans (mul_le_mul (stabWeight_le_four hx) him (abs_nonneg _)
          zero_le_four)
      have hD_le := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg ‖dx u x t‖)
        (one_le_deriv_stabWeight hx)) (by positivity : 0 ≤ (3 / 2 : ℝ) * χ * B)
      have hB_inv : B⁻¹ ≤ β₀ ^ 3 := (inv_anti₀ (pow_pos (inv_pos.2 hw.pos_β₀) 3)
        hB_lo).trans_eq (by rw [← inv_pow, inv_inv])
      have h3 : (4 * ML * ‖u x t‖) ^ 2 / ((3 / 2) * χ * B) ≤
          (32 * ML ^ 2 * β₀ ^ 3 / (3 * χ)) * (1 * ‖u x t‖ ^ 2) := by
        have hB' : (32 * ML ^ 2 / (3 * χ)) * B⁻¹ ≤ 32 * ML ^ 2 * β₀ ^ 3 / (3 * χ) :=
          (mul_le_mul_of_nonneg_left hB_inv (by positivity)).trans_eq (by ring)
        simpa [show (4 * ML * ‖u x t‖) ^ 2 / ((3 / 2) * χ * B) =
            ((32 * ML ^ 2 / (3 * χ)) * B⁻¹) * ‖u x t‖ ^ 2 by field_simp [hden]; ring] using
          mul_le_mul_of_nonneg_right hB' (sq_nonneg ‖u x t‖)
      linarith [quad_young_le hε ‖dx u x t‖ (4 * ML * ‖u x t‖)]
    have hR0 : (∫ x in (0 : ℝ)..1, stabWeight x * (R x * star (u x t)).im) = 0 :=
      (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [R]; rw [im_ofReal_mul_mul_star,
        mul_zero]).trans intervalIntegral.integral_zero
    have hq3 : weightedL2SqNorm (iteratedDeriv 3 stabWeight) (fun x ↦ u x t) = -6 * L2 := by
      simp only [weightedL2SqNorm_apply, iteratedDeriv_three_stabWeight, L2, l2SqNorm_apply]
      exact intervalIntegral.integral_const_mul _ _
    have hbdry : -χ * B * stabWeight 0 * ‖dx u 0 t‖ ^ 2 ≤ 0 := by
      rw [show stabWeight 0 = 1 by simp]; linarith [mul_nonneg hχ.le (mul_nonneg hB_pos.le
        (sq_nonneg ‖dx u 0 t‖))]
    have hB_term : χ * B * weightedL2SqNorm (iteratedDeriv 3 stabWeight) (fun x ↦ u x t) ≤
        -(6 * χ * β₀⁻¹ ^ 3) * L2 := by
      rw [hq3]; linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_lo
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hχ.le))
        (l2SqNorm_nonneg (fun x ↦ u x t) : 0 ≤ L2)]
    have hE_decay := mul_le_mul_of_nonneg_left (stabWeight_le_four_l2SqNorm huc) hc.le
    have hstab : -r * L2 = -(6 * χ * β₀⁻¹ ^ 3) * L2 +
        (8 * γ ^ 2 * α₀⁻¹ / (3 * χ)) * L2 + (32 * ML ^ 2 * β₀ ^ 3 / (3 * χ)) * L2 := by
      dsimp only [r]; rw [stabDecayRate_apply]; ring
    rw [hR0, mul_zero, add_zero]; dsimp only [r, B, C, L2, D, E] at *; linarith
  have hE_exp := gronwall_exp_affine_le hT.le (Or.inl rfl) hEc hEd
  intro t ht
  have hE0_le : E 0 ≤ 4 * l2SqNorm u₀ := by
    rw [show E 0 = weightedL2SqNorm stabWeight u₀ by
      simp only [E, weightedL2SqNorm_apply]
      exact intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [hinit x hx]]
    exact stabWeight_le_four_l2SqNorm ((hru.continuousOn_u_x (left_mem_Icc.2 hT.le)).congr
      fun x hx ↦ (hinit x hx).symm)
  have hEt := hE_exp t ht; rw [zero_div, add_zero, sub_zero] at hEt
  exact (l2SqNorm_le_stabWeight (hru.continuousOn_u_x ht)).trans
    (hEt.trans (mul_le_mul_of_nonneg_right hE0_le (Real.exp_pos _).le))

/-- Exponential `L²` stability for classical cylindrical three-BC solutions whenever
`0 < stabDecayRate α₀ β₀ γ χ ML` (`Theorem 5.1`, sharp form). -/
theorem cylThreeBCSol_l2SqNorm_exp_decay (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |coeffL α β x t| ≤ ML)
    (hc : 0 < stabDecayRate α₀ β₀ γ χ ML)
    (hu : IsClassicalCylThreeBCSol α β γ χ T u₀ u) :
    ∀ t ∈ Icc 0 T, l2SqNorm (fun x ↦ u x t) ≤
      4 * l2SqNorm u₀ * Real.exp (-(stabDecayRate α₀ β₀ γ χ ML / 4) * t) := by
  have hLc := continuousOn_coeffL hα hβ hα' hβ' fun t ht ↦ hw.sub_ne_zero ht.1
  exact cylThreeBCSol_l2SqNorm_exp_decay_core hT hχ hw
    (fun x hx t ht ↦ hL x hx t (Ioo_subset_Icc_self ht)) (fun t ht ↦
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hLc.comp
        (continuousOn_id.prodMk continuousOn_const)
        fun _ _ ↦ ⟨trivial, Ioo_subset_Icc_self ht⟩))).congr fun x _ ↦ coeffI_apply α β x t) hc hu

private lemma integral_movingInterval_norm_sq_eq {a b : ℝ} (hne : b - a ≠ 0) (f : ℝ → ℂ) :
    (∫ ξ in a..b, ‖f ξ‖ ^ 2) = (b - a) * l2SqNorm (fun x ↦ f (a + (b - a) * x)) := by
  rw [l2SqNorm_apply]
  have hint := intervalIntegral.integral_comp_add_mul (fun ξ ↦ ‖f ξ‖ ^ 2) hne a (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hint
  rw [hint, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Moving-domain exponential `L²` stability corollary obtained by pulling back to `[0, 1]`. -/
theorem movingThreeBCSol_l2SqNorm_exp_decay (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiffOn ℝ 2 α (Icc 0 T)) (hβ : ContDiffOn ℝ 2 β (Icc 0 T))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |coeffL α β x t| ≤ ML)
    (hc : 0 < stabDecayRate α₀ β₀ γ χ ML)
    (hv : IsClassicalMovingThreeBCSol α β γ χ T v₀ v) :
    ∀ τ ∈ Icc 0 T,
      (∫ ξ in α τ..β τ, ‖v ξ τ‖ ^ 2) = (β τ - α τ) * l2SqNorm (fun x ↦ pullbackMoving α β v x τ) ∧
      (∫ ξ in α τ..β τ, ‖v ξ τ‖ ^ 2) ≤
        4 * β₀ * α₀⁻¹ * (∫ ξ in α 0..β 0, ‖v₀ ξ‖ ^ 2) *
          Real.exp (-(stabDecayRate α₀ β₀ γ χ ML / 4) * τ) := by
  obtain ⟨hα₀, hbw⟩ := isBoundedMovingWidth_iff.1 hw
  have hu := (isClassicalCylThreeBCSol_pullbackMoving_iff hT hα hβ
    fun τ hτ ↦ lt_of_isBoundedMovingWidth hw hτ.1).2 hv
  have hdec := cylThreeBCSol_l2SqNorm_exp_decay_core hT hχ hw
    (fun x hx t ht ↦ hL x hx t (Ioo_subset_Icc_self ht)) (fun _ _ ↦
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (by
        simp only [coeffL_def]; exact continuousOn_const.sub
          ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)))).congr
        fun x _ ↦ coeffI_apply α β x _)) hc hu
  intro τ hτ
  have heq : (∫ ξ in α τ..β τ, ‖v ξ τ‖ ^ 2) =
      (β τ - α τ) * l2SqNorm (fun x ↦ pullbackMoving α β v x τ) := by
    simpa only [pullbackMoving_apply] using
      integral_movingInterval_norm_sq_eq (hw.sub_ne_zero hτ.1) (fun ξ ↦ v ξ τ)
  have hne_0 := hw.sub_ne_zero le_rfl
  have hl2_0 : l2SqNorm (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)) ≤
      α₀⁻¹ * ∫ ξ in α 0..β 0, ‖v₀ ξ‖ ^ 2 := by
    rw [show l2SqNorm (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)) =
      (β 0 - α 0)⁻¹ * ∫ ξ in α 0..β 0, ‖v₀ ξ‖ ^ 2 by
      rw [integral_movingInterval_norm_sq_eq hne_0 v₀, ← mul_assoc, inv_mul_cancel₀ hne_0, one_mul]]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hα₀ (hbw 0 le_rfl).1)
      (intervalIntegral.integral_nonneg (lt_of_isBoundedMovingWidth hw le_rfl).le
        fun _ _ ↦ sq_nonneg _)
  refine ⟨heq, heq ▸ (mul_le_mul (hbw τ hτ.1).2 ((hdec τ hτ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl2_0 zero_le_four) (Real.exp_pos _).le))
    (l2SqNorm_nonneg _) hw.pos_β₀.le).trans_eq (by ring)⟩
end StabilityDecay

section CriticalModeCounterexamples
variable {δ B T : ℝ} {u : ℝ → ℝ → ℂ}

/-- Critical spatial eigenmode `φ(x) = exp(i (2π / √3) x) (1 - cos(2π x))` for `χ = 1`,
`γ = 2 √3 π`. -/
noncomputable def critMode (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi / Real.sqrt 3 * x : ℝ) : ℂ)) *
    ((1 - Real.cos (2 * Real.pi * x) : ℝ) : ℂ)

theorem critMode_def (x : ℝ) : critMode x =
    Complex.exp (Complex.I * ((2 * Real.pi / Real.sqrt 3 * x : ℝ) : ℂ)) *
      ((1 - Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem critMode_apply (x : ℝ) : critMode x =
    Complex.exp (Complex.I * ((2 * Real.pi / Real.sqrt 3 * x : ℝ) : ℂ)) *
      ((1 - Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by rfl

/-- Real critical eigenvalue `-16 π³ / (3 √3)` satisfying `i φ''' + 2 √3 π φ'' = λ φ`. -/
noncomputable def critEigenval : ℝ := -16 * Real.pi ^ 3 / (3 * Real.sqrt 3)
theorem critEigenval_def : critEigenval = -16 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by rfl

/-- Time-periodic linearized critical solution `v(x, t) = exp(i λ t) φ(x)`. -/
noncomputable def critLinSol (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ)) * critMode x
theorem critLinSol_def (x t : ℝ) : critLinSol x t =
    Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ)) * critMode x := by rfl
@[simp, grind =] theorem critLinSol_apply (x t : ℝ) : critLinSol x t =
    Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ)) * critMode x := by rfl

theorem contDiff_critMode : ContDiff ℝ ⊤ critMode :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp).mul
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))

private noncomputable def critE (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi / Real.sqrt 3 * y : ℝ) : ℂ))
private noncomputable def critG₁ (y : ℝ) : ℂ := ((2 * Real.pi : ℝ) : ℂ) *
  ((Real.sin (2 * Real.pi * y) : ℝ) : ℂ) + Complex.I * ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) *
  (1 - ((Real.cos (2 * Real.pi * y) : ℝ) : ℂ))
private noncomputable def critG₂ (y : ℝ) : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ 2 *
  ((Real.cos (2 * Real.pi * y) : ℝ) : ℂ) + 2 * Complex.I * ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) *
  ((2 * Real.pi : ℝ) : ℂ) * ((Real.sin (2 * Real.pi * y) : ℝ) : ℂ) -
  ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) ^ 2 * (1 - ((Real.cos (2 * Real.pi * y) : ℝ) : ℂ))
private noncomputable def critG₃ (y : ℝ) : ℂ := -(((2 * Real.pi : ℝ) : ℂ) ^ 3 *
  ((Real.sin (2 * Real.pi * y) : ℝ) : ℂ)) + 3 * Complex.I *
  ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ 2 *
  ((Real.cos (2 * Real.pi * y) : ℝ) : ℂ) - 3 * ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) ^ 2 *
  ((2 * Real.pi : ℝ) : ℂ) * ((Real.sin (2 * Real.pi * y) : ℝ) : ℂ) - Complex.I *
  ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) ^ 3 * (1 - ((Real.cos (2 * Real.pi * y) : ℝ) : ℂ))

private lemma critMode_deriv_formulas :
    (∀ x, deriv critMode x = critE x * critG₁ x) ∧
      (∀ x, iteratedDeriv 2 critMode x = critE x * critG₂ x) ∧
      (∀ x, iteratedDeriv 3 critMode x = critE x * critG₃ x) := by
  let k_r : ℝ := 2 * Real.pi / Real.sqrt 3; let m_r : ℝ := 2 * Real.pi
  let S : ℝ → ℂ := fun y ↦ ((Real.sin (m_r * y) : ℝ) : ℂ)
  let C : ℝ → ℂ := fun y ↦ ((Real.cos (m_r * y) : ℝ) : ℂ)
  let k : ℂ := (k_r : ℂ); let m : ℂ := (m_r : ℂ)
  have hE : ∀ y, HasDerivAt critE (Complex.I * k * critE y) y := fun y ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (((hasDerivAt_id' y).const_mul
      k_r).congr_deriv (mul_one _))).const_mul Complex.I).cexp.congr_deriv
      (by dsimp [critE, k]; ring)
  have hS : ∀ y, HasDerivAt S (m * C y) y := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (((Real.hasDerivAt_sin (m_r * y)).comp y
      (((hasDerivAt_id' y).const_mul m_r).congr_deriv (mul_one _))).congr_deriv
      (mul_comm _ _))).congr_deriv (by simp [m, C])
  have hC : ∀ y, HasDerivAt C (-m * S y) y := fun y ↦ by
    have hr : HasDerivAt (fun z ↦ Real.cos (m_r * z)) (-m_r * Real.sin (m_r * y)) y :=
      ((Real.hasDerivAt_cos (m_r * y)).comp y
        (((hasDerivAt_id' y).const_mul m_r).congr_deriv (mul_one _))).congr_deriv (by ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hr).congr_deriv
      (by dsimp [m, S]; push_cast; ring)
  have hg₀ : ∀ y, HasDerivAt (fun z ↦ 1 - C z) (m * S y) y := fun y ↦
    ((hasDerivAt_const y (1 : ℂ)).sub (hC y)).congr_deriv (by ring)
  have hg₁ : ∀ x, HasDerivAt critG₁ (m ^ 2 * C x + Complex.I * k * (m * S x)) x := fun x ↦
    (((hS x).const_mul m).add ((hg₀ x).const_mul (Complex.I * k))).congr_deriv (by ring)
  have hg₂ : ∀ x, HasDerivAt critG₂ (-m ^ 3 * S x + 2 * Complex.I * k * m ^ 2 * C x -
      k ^ 2 * (m * S x)) x := fun x ↦
    ((((hC x).const_mul (m ^ 2)).congr_deriv (by ring)).add
      (((hS x).const_mul (2 * Complex.I * k * m)).congr_deriv (by ring))).sub
      ((hg₀ x).const_mul (k ^ 2))
  have hd1 : ∀ x, deriv critMode x = critE x * critG₁ x := fun x ↦
    ((((hE x).mul (hg₀ x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      rw [critMode_apply, Complex.ofReal_sub, Complex.ofReal_one]; rfl)).congr_deriv
      (by dsimp [critG₁, S, C, k, m]; ring)).deriv
  have hd2 : ∀ x, iteratedDeriv 2 critMode x = critE x * critG₂ x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    exact (((hE x).mul (hg₁ x)).congr_deriv (by
      dsimp [critG₁, critG₂, S, C, k, m]
      linear_combination critE x * k ^ 2 * (1 - C x) * Complex.I_sq)).deriv
  refine ⟨hd1, hd2, fun x ↦ by
    rw [iteratedDeriv_succ, funext hd2]
    exact (((hE x).mul (hg₂ x)).congr_deriv (by
      dsimp [critG₂, critG₃, S, C, k, m]
      linear_combination 2 * critE x * k ^ 2 * m * S x * Complex.I_sq)).deriv⟩

theorem critMode_zero : critMode 0 = 0 := by simp [critMode_apply]
theorem critMode_one : critMode 1 = 0 := by simp [critMode_apply]
theorem deriv_critMode_zero : deriv critMode 0 = 0 := by
  rw [critMode_deriv_formulas.1 0]; simp [critG₁, mul_zero, Real.sin_zero, Real.cos_zero]
theorem deriv_critMode_one : deriv critMode 1 = 0 := by
  rw [critMode_deriv_formulas.1 1]; simp [critG₁, mul_one, Real.sin_two_pi, Real.cos_two_pi]
theorem norm_critMode (x : ℝ) : ‖critMode x‖ = 1 - Real.cos (2 * Real.pi * x) := by
  rw [critMode_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
theorem norm_critMode_le_two (x : ℝ) : ‖critMode x‖ ≤ 2 := by
  rw [norm_critMode]; linarith [Real.neg_one_le_cos (2 * Real.pi * x)]

theorem l2SqNorm_critMode : l2SqNorm critMode = 3 / 2 := by
  rw [l2SqNorm_apply]
  have heq : (fun x : ℝ ↦ ‖critMode x‖ ^ 2) = fun x : ℝ ↦
      (3 / 2 : ℝ) - 2 * Real.cos (2 * Real.pi * x) + 1 / 2 * Real.cos (4 * Real.pi * x) := by
    ext x; rw [norm_critMode]; have hcos := Real.cos_two_mul (2 * Real.pi * x)
    rw [show 2 * (2 * Real.pi * x) = 4 * Real.pi * x by ring] at hcos
    linarith [show (1 - Real.cos (2 * Real.pi * x)) ^ 2 =
      1 - 2 * Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * x) ^ 2 by ring]
  have hcos_int (c : ℝ) : IntervalIntegrable (fun x ↦ Real.cos (c * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hcos0 (n : ℕ) (hn : n ≠ 0) : (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity : (n : ℝ) * Real.pi ≠ 0),
      mul_zero, mul_one, _root_.integral_cos, Real.sin_nat_mul_pi, Real.sin_zero, sub_self,
      smul_zero]
  have h1 := hcos0 2 (by decide); have h2 := hcos0 4 (by decide)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [heq, intervalIntegral.integral_add (intervalIntegrable_const.sub ((hcos_int 2).const_mul 2))
    ((hcos_int 4).const_mul (1 / 2)), intervalIntegral.integral_sub intervalIntegrable_const
    ((hcos_int 2).const_mul 2), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]; norm_num

theorem l2SqNorm_critMode_pos : 0 < l2SqNorm critMode := by rw [l2SqNorm_critMode]; norm_num

theorem critMode_eigen_ode (x : ℝ) :
    Complex.I * iteratedDeriv 3 critMode x +
      ((2 * Real.sqrt 3 * Real.pi : ℝ) : ℂ) * iteratedDeriv 2 critMode x =
        (critEigenval : ℂ) * critMode x := by
  obtain ⟨_, hd2, hd3⟩ := critMode_deriv_formulas
  rw [hd3 x, hd2 x, critMode_apply, critEigenval_def]; dsimp only [critG₃, critG₂, critE]
  rw [Complex.ofReal_sub, Complex.ofReal_one,
    show ∀ (E a b c d : ℂ), a * (E * b) + c * (E * d) = E * (a * b + c * d) from
      fun _ _ _ _ _ ↦ by ring,
    show ∀ (E a b : ℂ), a * (E * b) = E * (a * b) from fun _ _ _ ↦ by ring]
  congr 1; set k : ℂ := ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ)
  set m : ℂ := ((2 * Real.pi : ℝ) : ℂ); set c : ℂ := ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ)
  have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hm2 : m ^ 2 = 3 * k ^ 2 := by
    simpa [m, k] using congrArg (fun r : ℝ ↦ (r : ℂ)) (show (2 * Real.pi) ^ 2 =
      3 * (2 * Real.pi / Real.sqrt 3) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring)
  have hγ : ((2 * Real.sqrt 3 * Real.pi : ℝ) : ℂ) = 3 * k := by
    simpa [k] using congrArg (fun r : ℝ ↦ (r : ℂ)) (show 2 * Real.sqrt 3 * Real.pi =
      3 * (2 * Real.pi / Real.sqrt 3) by field_simp [hs_ne]; rw [Real.sq_sqrt (by norm_num)])
  have hlam : ((-16 * Real.pi ^ 3 / (3 * Real.sqrt 3) : ℝ) : ℂ) = -2 * k ^ 3 := by
    simpa [k] using congrArg (fun r : ℝ ↦ (r : ℂ)) (show -16 * Real.pi ^ 3 / (3 * Real.sqrt 3) =
      -2 * (2 * Real.pi / Real.sqrt 3) ^ 3 by
      rw [div_pow, show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring,
        Real.sq_sqrt (by norm_num)]; ring)
  rw [hγ, hlam, show m ^ 3 = 3 * k ^ 2 * m by rw [show m ^ 3 = m ^ 2 * m by ring, hm2]]
  linear_combination (3 * k * m ^ 2 * c - k ^ 3 * (1 - c)) * Complex.I_sq

private lemma critMode_contDiff_derivs :
    ContDiff ℝ 4 critMode ∧ ContDiff ℝ 3 (deriv critMode) ∧
      ContDiff ℝ 2 (iteratedDeriv 2 critMode) ∧ ContDiff ℝ 1 (iteratedDeriv 3 critMode) := by
  have h0 : ContDiff ℝ 4 critMode := contDiff_critMode.of_le le_top
  have h1 : ContDiff ℝ 3 (deriv critMode) := (h0 : ContDiff ℝ (3 + 1) critMode).deriv'
  have h2 : ContDiff ℝ 2 (iteratedDeriv 2 critMode) :=
    (show iteratedDeriv 2 critMode = deriv (deriv critMode) by ext; simp [iteratedDeriv_succ]) ▸
      (h1 : ContDiff ℝ (2 + 1) (deriv critMode)).deriv'
  exact ⟨h0, h1, h2, (show iteratedDeriv 3 critMode = deriv (iteratedDeriv 2 critMode) by
    ext; simp [iteratedDeriv_succ]) ▸ (h2 : ContDiff ℝ (1 + 1) (iteratedDeriv 2 critMode)).deriv'⟩

private lemma critLinSol_smul_partials (c : ℂ) (x t : ℝ) :
    let E := c * Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ))
    (HasDerivAt (fun z ↦ c * critLinSol z t) (E * deriv critMode x) x ∧
      dx (fun y s ↦ c * critLinSol y s) x t = E * deriv critMode x) ∧
    (HasDerivAt (fun z ↦ dx (fun y s ↦ c * critLinSol y s) z t)
        (E * iteratedDeriv 2 critMode x) x ∧
      dxx (fun y s ↦ c * critLinSol y s) x t = E * iteratedDeriv 2 critMode x) ∧
    (HasDerivAt (fun z ↦ dxx (fun y s ↦ c * critLinSol y s) z t)
        (E * iteratedDeriv 3 critMode x) x ∧
      dxxx (fun y s ↦ c * critLinSol y s) x t = E * iteratedDeriv 3 critMode x) ∧
    (HasDerivAt (fun s ↦ c * critLinSol x s)
        (Complex.I * (critEigenval : ℂ) * (c * critLinSol x t)) t ∧
      dt (fun y s ↦ c * critLinSol y s) x t =
        Complex.I * (critEigenval : ℂ) * (c * critLinSol x t)) := by
  obtain ⟨h0, h1, h2, _⟩ := critMode_contDiff_derivs
  let E := c * Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ))
  have hd0 (y) : HasDerivAt (fun z ↦ c * critLinSol z t) (E * deriv critMode y) y :=
    (((h0.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul
      E).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [E, critLinSol_apply, mul_assoc])
  have hdx (y) : dx (fun z s ↦ c * critLinSol z s) y t = E * deriv critMode y := by
    rw [dx_apply, (hd0 y).deriv]
  have hd1 (y) : HasDerivAt (fun z ↦ dx (fun w s ↦ c * critLinSol w s) z t)
      (E * iteratedDeriv 2 critMode y) y := by
    rw [funext hdx]; exact (show HasDerivAt (deriv critMode) (iteratedDeriv 2 critMode y) y by
      simpa [iteratedDeriv_succ] using
        (h1.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul E
  have hdxx (y) : dxx (fun z s ↦ c * critLinSol z s) y t = E * iteratedDeriv 2 critMode y := by
    rw [dxx_eq_deriv_dx, (hd1 y).deriv]
  have hd2 : HasDerivAt (fun z ↦ dxx (fun w s ↦ c * critLinSol w s) z t)
      (E * iteratedDeriv 3 critMode x) x := by
    rw [funext hdxx]; exact (show HasDerivAt (iteratedDeriv 2 critMode)
      (iteratedDeriv 3 critMode x) x by simpa [iteratedDeriv_succ] using
        (h2.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul E
  have ht0 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((critEigenval * s : ℝ) : ℂ)))
      (Complex.I * (critEigenval : ℂ) *
        Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ))) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id' t).const_mul
      critEigenval).congr_deriv (mul_one _))).const_mul Complex.I).cexp.congr_deriv (by simp; ring)
  have hdt0 : HasDerivAt (fun s ↦ c * critLinSol x s)
      (Complex.I * (critEigenval : ℂ) * (c * critLinSol x t)) t :=
    (((ht0.mul_const (critMode x)).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [critLinSol_apply])).congr_deriv
      (by simp only [critLinSol_apply]; ring)
  exact ⟨⟨hd0 x, hdx x⟩, ⟨hd1 x, hdxx x⟩, ⟨hd2, by rw [dxxx_eq_deriv_dxx, hd2.deriv]⟩, hdt0,
    by rw [dt_apply, hdt0.deriv]⟩

private lemma isClassicalReg_smul_critLinSol (c : ℂ) (T : ℝ) :
    IsClassicalReg (fun x t ↦ c * critLinSol x t) T := by
  obtain ⟨h0, h1, h2, h3⟩ := critMode_contDiff_derivs
  have hEt : Continuous fun t : ℝ ↦ c * Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).const_smul Complex.I).cexp
  refine isClassicalReg_iff.2 ⟨((hEt.comp continuous_snd).mul
      (h0.continuous.comp continuous_fst)).continuousOn.congr (by
        rintro ⟨x, t⟩ _; dsimp only [Function.uncurry_apply_pair, Pi.mul_apply, Function.comp_apply]
        rw [critLinSol_apply, mul_assoc]),
    ((hEt.comp continuous_snd).mul (h1.continuous.comp continuous_fst)).continuousOn.congr
      (fun ⟨_, _⟩ _ ↦ (critLinSol_smul_partials c _ _).1.2),
    ((hEt.comp continuous_snd).mul (h2.continuous.comp continuous_fst)).continuousOn.congr
      (fun ⟨_, _⟩ _ ↦ (critLinSol_smul_partials c _ _).2.1.2),
    ((hEt.comp continuous_snd).mul (h3.continuous.comp continuous_fst)).continuousOn.congr
      (fun ⟨_, _⟩ _ ↦ (critLinSol_smul_partials c _ _).2.2.1.2),
    (((continuous_const : Continuous fun _ : ℝ ↦ Complex.I * (critEigenval : ℂ)).mul hEt).comp
      continuous_snd |>.mul (h0.continuous.comp continuous_fst)).continuousOn.congr (by
        rintro ⟨x, t⟩ _; dsimp only [Function.uncurry_apply_pair, Pi.mul_apply, Function.comp_apply]
        rw [(critLinSol_smul_partials c x t).2.2.2.2, critLinSol_apply]; ring),
    fun t _ x ↦ let ⟨d0, d1, d2, _⟩ := critLinSol_smul_partials c x t
      ⟨d0.2 ▸ d0.1, d1.2 ▸ d1.1, d2.2 ▸ d2.1⟩,
    fun x _ t _ ↦ let p := critLinSol_smul_partials c x t; p.2.2.2.2 ▸ p.2.2.2.1⟩

theorem isClassicalReg_critLinSol (T : ℝ) : IsClassicalReg critLinSol T :=
  (show (fun x t ↦ (1 : ℂ) * critLinSol x t) = critLinSol from
    funext₂ fun _ _ ↦ one_mul _) ▸ isClassicalReg_smul_critLinSol 1 T
theorem critLinSol_bdry_zero (t : ℝ) :
    critLinSol 0 t = 0 ∧ critLinSol 1 t = 0 ∧ dx critLinSol 0 t = 0 ∧ dx critLinSol 1 t = 0 := by
  have h0 := (critLinSol_smul_partials 1 0 t).1.2; have h1 := (critLinSol_smul_partials 1 1 t).1.2
  simp only [one_mul] at h0 h1
  exact ⟨by simp, by simp, by rw [h0, deriv_critMode_zero, mul_zero],
    by rw [h1, deriv_critMode_one, mul_zero]⟩
theorem hasThreeBC_critLinSol (T : ℝ) : HasThreeBC critLinSol T := hasThreeBC_iff.2 fun t _ ↦
  let ⟨h0, h1, _, hd1⟩ := critLinSol_bdry_zero t; ⟨h0, h1, hd1⟩
theorem critLinSol_l2SqNorm_const (t : ℝ) :
    l2SqNorm (fun x ↦ critLinSol x t) = l2SqNorm critMode := by
  simp only [l2SqNorm_apply, critLinSol_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
private lemma smul_critLinSol_linear_pde (c : ℂ) (x t : ℝ) :
    Complex.I * dt (fun y s ↦ c * critLinSol y s) x t +
      Complex.I * dxxx (fun y s ↦ c * critLinSol y s) x t +
      ((2 * Real.sqrt 3 * Real.pi : ℝ) : ℂ) * dxx (fun y s ↦ c * critLinSol y s) x t = 0 := by
  obtain ⟨_, ⟨_, hdxx⟩, ⟨_, hdxxx⟩, ⟨_, hdt⟩⟩ := critLinSol_smul_partials c x t
  rw [hdt, hdxxx, hdxx, critLinSol_apply]
  have hode := congrArg (c * Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ)) * ·)
    (critMode_eigen_ode x)
  linear_combination hode + c * (critEigenval : ℂ) *
    Complex.exp (Complex.I * ((critEigenval * t : ℝ) : ℂ)) * critMode x * Complex.I_sq

theorem critLinSol_linear_pde (x t : ℝ) :
    Complex.I * dt critLinSol x t + Complex.I * dxxx critLinSol x t +
      ((2 * Real.sqrt 3 * Real.pi : ℝ) : ℂ) * dxx critLinSol x t = 0 := by
  simpa using smul_critLinSol_linear_pde 1 x t

private lemma hnlsOp_unit_eq {γ : ℝ} {u : ℝ → ℝ → ℂ} {x t : ℝ} :
    hnlsOp (fun _ ↦ 0) (fun _ ↦ 1) γ 1 u x t = Complex.I * dt u x t + Complex.I * dxxx u x t +
      (γ : ℂ) * dxx u x t - ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t := by
  simp [hnlsOp_apply, coeffB_apply, coeffC_apply, coeffI_apply, coeffL_apply, widthInv_apply]

private lemma l2SqNorm_real_smul (δ : ℝ) (f : ℝ → ℂ) :
    l2SqNorm (fun x ↦ (δ : ℂ) * f x) = δ ^ 2 * l2SqNorm f := by
  rw [l2SqNorm_apply, show (fun x ↦ ‖(δ : ℂ) * f x‖ ^ 2) = fun x ↦ δ ^ 2 * ‖f x‖ ^ 2 from
    funext fun x ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
    intervalIntegral.integral_const_mul, ← l2SqNorm_apply]

private lemma l2SqNorm_le_init_of_threeBC_const_bdry {γ T : ℝ} {u : ℝ → ℝ → ℂ} {u₀ : ℝ → ℂ}
    (hT : 0 < T) (hu : IsClassicalCylThreeBCSol (fun _ ↦ 0) (fun _ ↦ 1) γ 1 T u₀ u) :
    ∀ t ∈ Icc 0 T, l2SqNorm (fun x ↦ u x t) ≤ l2SqNorm u₀ := by
  obtain ⟨hru, hpdeu, hiu, hbcu⟩ := isClassicalCylThreeBCSol_iff.1 hu
  let Lu : ℝ → ℝ := fun τ ↦ weightedL2SqNorm (fun _ ↦ 1) (fun x ↦ u x τ)
  have hLuc : ContinuousOn Lu (Icc 0 T) :=
    continuousOn_weightedL2SqNorm_stab hT.le continuousOn_const (isClassicalReg_iff.1 hru).1
  have hLu_d : ∀ t ∈ Ioo 0 T, ∃ L' : ℝ, HasDerivAt Lu L' t ∧ L' ≤ 0 * Lu t + 0 := fun t ht ↦ by
    have huc := hru.continuousOn_u_x (Ioo_subset_Icc_self ht)
    let R : ℝ → ℂ := fun x ↦ ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t
    have hR : ContinuousOn R (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (huc.norm.pow 2)).mul huc
    have hR0 : (∫ x in (0 : ℝ)..1, (1 : ℝ) * (R x * star (u x t)).im) = 0 :=
      (intervalIntegral.integral_congr fun x _ ↦ by dsimp only [R]; rw [im_ofReal_mul_mul_star,
        mul_zero]).trans intervalIntegral.integral_zero
    have hq1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by ext; simp
    have hq3 : iteratedDeriv 3 (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
      ext; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hq1]; simp
    refine ⟨_, hasDerivAt_weightedL2SqNorm_of_pde_eq (χ := 1) (γ := γ) (B := 1) (C := 1)
      hru hbcu (contDiff_const : ContDiff ℝ 3 (fun _ : ℝ ↦ (1 : ℝ)))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 1)) hR ht
      (fun x hx ↦ by
        have hp := hpdeu x hx t ht; rw [hnlsOp_unit_eq] at hp
        simp only [Complex.ofReal_one]; dsimp only [R]; linear_combination hp), ?_⟩
    simp only [hq1, hq3, hR0, weightedL2SqNorm_apply, Pi.zero_apply, zero_mul,
      intervalIntegral.integral_zero, Complex.zero_im, mul_zero, add_zero]
    linarith [sq_nonneg ‖dx u 0 t‖]
  have hLu_exp := gronwall_exp_affine_le hT.le (Or.inl rfl) hLuc hLu_d
  intro t ht
  have h0 : Lu 0 = l2SqNorm u₀ := by
    simp only [Lu, weightedL2SqNorm_apply, one_mul, l2SqNorm_apply]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; rw [hiu x hx]
  have hres := hLu_exp t ht
  rw [zero_div, add_zero, sub_zero, zero_mul, Real.exp_zero, mul_one, h0] at hres
  exact (weightedL2SqNorm_one (fun x ↦ u x t)).symm.trans_le hres

/-- Explicit `e^x`-weighted nonlinear perturbation lower bound around the critical eigenmode:
for any classical 3-BC solution starting at `δ • critMode` with uniform amplitude bound `B`,
`l2SqNorm (u · T)` stays bounded below by `(3/4 - O(B² δ² e^{(2+4π²) T})) δ²`. -/
theorem l2SqNorm_sub_critLinSol_lower_bound (hT : 0 < T) (δ B : ℝ)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ B)
    (hu : IsClassicalCylThreeBCSol (fun _ ↦ 0) (fun _ ↦ 1) (2 * Real.sqrt 3 * Real.pi) 1 T
      (δ • critMode) u) :
    (3 / 4 - 6 * Real.exp 1 * B ^ 2 * δ ^ 2 / (2 + 4 * Real.pi ^ 2) *
        Real.exp ((2 + 4 * Real.pi ^ 2) * T)) * δ ^ 2 ≤ l2SqNorm (fun x ↦ u x T) := by
  obtain ⟨hru, hpdeu, hiu, hbcu⟩ := isClassicalCylThreeBCSol_iff.1 hu
  have hB_nn := (norm_nonneg (u 0 0)).trans
    (hB 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 hT.le))
  have hl2_init : l2SqNorm (δ • critMode) = (3 / 2) * δ ^ 2 := by
    have hsm : (δ • critMode) = fun x ↦ (δ : ℂ) * critMode x :=
      funext fun _ ↦ Complex.real_smul
    rw [hsm, l2SqNorm_real_smul, l2SqNorm_critMode]; ring
  have hl2_u : ∀ t ∈ Icc 0 T, l2SqNorm (fun x ↦ u x t) ≤ (3 / 2) * δ ^ 2 := fun t ht ↦
    hl2_init ▸ l2SqNorm_le_init_of_threeBC_const_bdry hT hu t ht
  let v : ℝ → ℝ → ℂ := fun x t ↦ (δ : ℂ) * critLinSol x t
  let z : ℝ → ℝ → ℂ := fun x t ↦ u x t - v x t
  have hrv := isClassicalReg_smul_critLinSol (δ : ℂ) T; have hz := hru.sub hrv
  have hbc_v : HasThreeBC v T := hasThreeBC_iff.2 fun t _ ↦ ⟨by simp [v], by simp [v],
    by rw [(critLinSol_smul_partials (δ : ℂ) 1 t).1.2, deriv_critMode_one, mul_zero]⟩
  have hbc_z : HasThreeBC z T := hasThreeBC_iff.2 fun t ht ↦ by
    have hbu := (hasThreeBC_iff.1 hbcu) t ht; have hbv := (hasThreeBC_iff.1 hbc_v) t ht
    exact ⟨by simp [z, hbu.1, hbv.1], by simp [z, hbu.2.1, hbv.2.1],
      by rw [hru.dx_sub hrv ht 1, hbu.2.2, hbv.2.2, sub_zero]⟩
  let E : ℝ → ℝ := fun τ ↦ weightedL2SqNorm Real.exp (fun x ↦ z x τ)
  have hEc := continuousOn_weightedL2SqNorm_stab hT.le
    Real.continuous_exp.continuousOn (isClassicalReg_iff.1 hz).1
  have hE0 : E 0 ≤ 0 := le_of_eq <| by
    have hz0 : ∀ x ∈ uIcc (0 : ℝ) 1, Real.exp x * ‖z x 0‖ ^ 2 = 0 := fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; simp [z, v, hiu x hx, critLinSol_apply]
    simp [E, weightedL2SqNorm_apply, intervalIntegral.integral_congr hz0]
  let A : ℝ := 2 + 4 * Real.pi ^ 2; let C₀ : ℝ := 6 * Real.exp 1 * B ^ 2 * δ ^ 4
  have hA : 0 < A := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hEd : ∀ t ∈ Ioo 0 T, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' ≤ A * E t + C₀ := by
    intro t ht; have ht' := Ioo_subset_Icc_self ht
    have huc := hru.continuousOn_u_x ht'; have hzc := hz.continuousOn_u_x ht'
    let R : ℝ → ℂ := fun x ↦ ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t
    have hR : ContinuousOn R (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (huc.norm.pow 2)).mul huc
    have hγ_bd : 2 * (2 * Real.sqrt 3 * Real.pi) * 1 *
        (∫ x in (0 : ℝ)..1, deriv Real.exp x * (star (z x t) * dx z x t).im) ≤
        3 * weightedL2SqNorm Real.exp (fun x ↦ dx z x t) + (4 * Real.pi ^ 2) * E t := by
      rw [show weightedL2SqNorm Real.exp (fun x ↦ dx z x t) =
        weightedL2SqNorm (deriv Real.exp) (fun x ↦ dx z x t) by simp [Real.deriv_exp]]
      refine integral_deriv_im_young_le (by norm_num : (0 : ℝ) < 3)
        (Real.continuous_exp.continuousOn.congr fun _ _ ↦ by rw [Real.deriv_exp])
        Real.continuous_exp.continuousOn hzc (hz.continuousOn_dx_x ht')
        (fun x _ ↦ by rw [Real.deriv_exp]; exact (Real.exp_pos x).le) fun x _ ↦ ?_
      rw [Real.deriv_exp, show Real.exp x * (2 * (2 * Real.sqrt 3 * Real.pi) * 1 / 2) ^ 2 / 3 =
        4 * Real.pi ^ 2 * Real.exp x by rw [mul_one, mul_div_cancel_left₀ _ two_ne_zero, mul_pow,
          mul_pow, Real.sq_sqrt (by norm_num)]; ring]
    have hR_bd : 2 * (∫ x in (0 : ℝ)..1, Real.exp x * (R x * star (z x t)).im) ≤ E t + C₀ := by
      have h1 : 2 * (∫ x in (0 : ℝ)..1, Real.exp x * (R x * star (z x t)).im) ≤ 1 * E t +
          (4 * Real.exp 1 * B ^ 2 * δ ^ 2) * weightedL2SqNorm (fun _ ↦ 1) (fun x ↦ u x t) := by
        refine integral_im_le_weightedL2_add Real.continuous_exp.continuousOn
          Real.continuous_exp.continuousOn continuousOn_const (hR.mul hzc.star) hzc huc
          fun x hx ↦ ?_
        have him : (R x * star (z x t)).im = ‖u x t‖ ^ 2 * (v x t * star (z x t)).im := by
          have heq : R x * star (z x t) = ((‖u x t‖ ^ 2 : ℝ) : ℂ) * (z x t * star (z x t)) +
              ((‖u x t‖ ^ 2 : ℝ) : ℂ) * (v x t * star (z x t)) := by
            dsimp [R]; rw [show u x t = z x t + v x t by dsimp only [z]; ring]; ring
          rw [heq, Complex.add_im, show (((‖u x t‖ ^ 2 : ℝ) : ℂ) * (z x t * star (z x t))).im = 0
            from by rw [← mul_assoc]; exact im_ofReal_mul_mul_star _ _, zero_add, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have him_bd : |(v x t * star (z x t)).im| ≤ 2 * |δ| * ‖z x t‖ := by
          refine (Complex.abs_im_le_norm _).trans ?_
          rw [norm_mul, norm_star]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, critLinSol_apply,
            norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          exact (mul_le_mul_of_nonneg_left (norm_critMode_le_two x) (abs_nonneg _)).trans_eq
            (mul_comm _ _)
        have hpt1 : 2 * (R x * star (z x t)).im ≤ 2 * ‖z x t‖ * (2 * B * |δ| * ‖u x t‖) := by
          have hu_bd : ‖u x t‖ ^ 2 ≤ B * ‖u x t‖ :=
            sq (‖u x t‖) ▸ mul_le_mul_of_nonneg_right (hB x hx t ht') (norm_nonneg _)
          rw [him]; linarith [(mul_le_mul_of_nonneg_left (le_abs_self _)
            (sq_nonneg ‖u x t‖)).trans (mul_le_mul hu_bd him_bd (abs_nonneg _)
              (mul_nonneg hB_nn (norm_nonneg _)))]
        have hpt2 : 2 * (R x * star (z x t)).im ≤ ‖z x t‖ ^ 2 + 4 * B ^ 2 * δ ^ 2 * ‖u x t‖ ^ 2 :=
          (hpt1.trans (quad_young_le zero_lt_one ‖z x t‖ (2 * B * |δ| * ‖u x t‖))).trans_eq
            (by rw [one_mul, div_one, mul_pow, mul_pow, mul_pow, sq_abs]; ring)
        have hexp_le : Real.exp x * (4 * B ^ 2 * δ ^ 2 * ‖u x t‖ ^ 2) ≤
            4 * Real.exp 1 * B ^ 2 * δ ^ 2 * ‖u x t‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx.2)
            (by positivity : 0 ≤ 4 * B ^ 2 * δ ^ 2 * ‖u x t‖ ^ 2)).trans_eq (by ring)
        linarith [mul_le_mul_of_nonneg_left hpt2 (Real.exp_pos x).le]
      rw [one_mul, weightedL2SqNorm_one] at h1
      have hl2_bd : 4 * Real.exp 1 * B ^ 2 * δ ^ 2 * l2SqNorm (fun x ↦ u x t) ≤ C₀ :=
        (mul_le_mul_of_nonneg_left (hl2_u t ht')
          (by positivity : 0 ≤ 4 * Real.exp 1 * B ^ 2 * δ ^ 2)).trans_eq (by dsimp [C₀]; ring)
      linarith
    have hq3 : weightedL2SqNorm (iteratedDeriv 3 Real.exp) (fun x ↦ z x t) = E t := by
      simp [E, iteratedDeriv_eq_iterate]
    have hq1 : weightedL2SqNorm (deriv Real.exp) (fun x ↦ dx z x t) =
        weightedL2SqNorm Real.exp (fun x ↦ dx z x t) := by simp [Real.deriv_exp]
    have hbdry : -1 * 1 * Real.exp 0 * ‖dx z 0 t‖ ^ 2 ≤ 0 := by
      linarith [mul_nonneg (Real.exp_pos 0).le (sq_nonneg ‖dx z 0 t‖)]
    have hI0 : (∫ x in (0 : ℝ)..1, Real.exp x * ((0 : ℂ) * star (z x t) * dx z x t).im) = 0 := by
      simp [Complex.zero_im]
    refine ⟨_, hasDerivAt_weightedL2SqNorm_of_pde_eq (χ := 1) (γ := 2 * Real.sqrt 3 * Real.pi)
      (B := 1) (C := 1) hz hbc_z (Real.contDiff_exp.of_le le_top)
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 1)) hR ht
      (fun x hx ↦ by
        have hpu := hpdeu x hx t ht; rw [hnlsOp_unit_eq] at hpu
        have h_lin := smul_critLinSol_linear_pde (δ : ℂ) x t
        rw [hru.dt_sub hrv (Ioo_subset_Icc_self hx) ht', hru.dxxx_sub hrv ht' x,
          hru.dxx_sub hrv ht' x]
        simp only [Complex.ofReal_one]; dsimp only [R]; linear_combination hpu - h_lin), ?_⟩
    rw [hq3, hq1, hI0, mul_zero, sub_zero]; simp only [weightedL2SqNorm_apply] at hγ_bd ⊢
    dsimp only [A]; linarith [hbdry, hγ_bd, hR_bd]
  have hET : E T ≤ (C₀ / A) * Real.exp (A * T) := by
    have hraw := gronwall_exp_affine_le hT.le (Or.inr hA.ne') hEc hEd T (right_mem_Icc.2 hT.le)
    linarith [mul_le_mul_of_nonneg_right (add_le_add_right hE0 (C₀ / A)) (Real.exp_pos (A * T)).le,
      div_nonneg hC₀ hA.le]
  have hzcT := hz.continuousOn_u_x (right_mem_Icc.2 hT.le)
  have hucT := hru.continuousOn_u_x (right_mem_Icc.2 hT.le)
  have hl2_z : l2SqNorm (fun x ↦ z x T) ≤ E T := l2SqNorm_le_weightedL2SqNorm
    ((hzcT.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((Real.continuous_exp.continuousOn.mul (hzcT.norm.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one) fun x hx ↦ Real.one_le_exp hx.1
  have hl2_v : l2SqNorm (fun x ↦ v x T) = (3 / 2) * δ ^ 2 := by
    rw [show (fun x ↦ v x T) = fun x ↦ (δ : ℂ) * critLinSol x T from rfl, l2SqNorm_real_smul,
      critLinSol_l2SqNorm_const, l2SqNorm_critMode]; ring
  have htri : l2SqNorm (fun x ↦ v x T) ≤
      2 * l2SqNorm (fun x ↦ u x T) + 2 * l2SqNorm (fun x ↦ z x T) := by
    have hiu : IntervalIntegrable (fun x ↦ ‖u x T‖ ^ 2) volume 0 1 :=
      (hucT.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hiz : IntervalIntegrable (fun x ↦ ‖z x T‖ ^ 2) volume 0 1 :=
      (hzcT.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hvc : ContinuousOn (fun x ↦ v x T) (Icc 0 1) :=
      (hucT.sub hzcT).congr fun x _ ↦ by dsimp only [v]; rw [Pi.sub_apply]; ring
    simp only [l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hiu.const_mul 2) (hiz.const_mul 2)]
    refine intervalIntegral.integral_mono_on zero_le_one ((hvc.norm.pow 2).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one) ((hiu.const_mul 2).add (hiz.const_mul 2)) fun x _ ↦ ?_
    have hnm : ‖v x T‖ ≤ ‖u x T‖ + ‖z x T‖ :=
      (show v x T = u x T - z x T by dsimp only [z]; ring) ▸ norm_sub_le (u x T) (z x T)
    nlinarith [sq_nonneg (‖u x T‖ - ‖z x T‖), norm_nonneg (v x T), norm_nonneg (u x T),
      norm_nonneg (z x T)]
  linarith [hl2_z.trans hET, show (3 / 4 - 6 * Real.exp 1 * B ^ 2 * δ ^ 2 / (2 + 4 * Real.pi ^ 2) *
      Real.exp ((2 + 4 * Real.pi ^ 2) * T)) * δ ^ 2 =
      (3 / 4) * δ ^ 2 - (C₀ / A) * Real.exp (A * T) by dsimp [A, C₀]; ring]
end CriticalModeCounterexamples
end Papers.arxiv_2406_18793
