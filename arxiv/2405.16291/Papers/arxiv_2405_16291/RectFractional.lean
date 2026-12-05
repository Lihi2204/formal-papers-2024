module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2405_16291.BoundaryConditions
public import Papers.arxiv_2405_16291.LobattoGalerkin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular Domain Mappings and Matrix Fractional Calculus

Formalizes the Section 3 rectangular affine reference-to-physical coordinate maps and the
fractional-operator inversion, differentiability, and linear-map / matrix commutation lemmas used
for the variational derivations in Sections 4.1 and 5 of Samardhi Yadav and Vishal Vaibhav,
*"Transparent boundary condition and its high frequency approximation for the Schrödinger equation
on a rectangular computational domain"* (`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `rectJac1`, `rectJac2`, `rectMid1`, `rectMid2`, `rectBeta1`, `rectBeta2`, `rectRefMapX1`,
  `rectRefMapX2`, `rectPhysToRefX1`, `rectPhysToRefX2`: rectangular affine coordinate maps
  wrapping `LobattoBasis.lean` primitives.
* `halfTimeIntegral_halfTimeDeriv_eq`, `hasDerivAt_halfTimeIntegral`,
  `halfTimeIntegral_finset_sum`, `halfTimeDeriv_finset_sum`, `halfTimeIntegral_linearMap`,
  `halfTimeIntegral_matrix_apply`, `halfTimeDeriv_matrix_apply`,
  `halfTimeDeriv_linearMap_matrix`: fractional calculus inversion, differentiability, and
  linear-map/matrix commutation theorems.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 3 (lines 833–850), Section 4.1
  (lines 973–1109), and Section 5 (lines 1898–1995).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Interval Matrix.Norms.Elementwise Nat Topology

namespace Papers.arxiv_2405_16291

/-! ### Section 3 Geometry: Rectangular Domain Reference Mappings -/

/-- Jacobian scale factor $J_1 = \frac{1}{2}(x_r - x_l)$ along $x_1$. -/
noncomputable def rectJac1 (d : RectDomain) : ℝ := refJacobian d.xL d.xR

theorem rectJac1_def (d : RectDomain) : rectJac1 d = (d.xR - d.xL) / 2 := by
  rw [rectJac1, refJacobian_def]; ring

/-- Jacobian scale factor $J_2 = \frac{1}{2}(x_t - x_b)$ along $x_2$. -/
noncomputable def rectJac2 (d : RectDomain) : ℝ := refJacobian d.xB d.xT

theorem rectJac2_def (d : RectDomain) : rectJac2 d = (d.xT - d.xB) / 2 := by
  rw [rectJac2, refJacobian_def]; ring

/-- Midpoint $\bar{x}_1 = \frac{1}{2}(x_l + x_r)$ along $x_1$. -/
noncomputable def rectMid1 (d : RectDomain) : ℝ := refCenter d.xL d.xR

theorem rectMid1_def (d : RectDomain) : rectMid1 d = (d.xL + d.xR) / 2 := by
  rw [rectMid1, refCenter_def]; ring

/-- Midpoint $\bar{x}_2 = \frac{1}{2}(x_b + x_t)$ along $x_2$. -/
noncomputable def rectMid2 (d : RectDomain) : ℝ := refCenter d.xB d.xT

theorem rectMid2_def (d : RectDomain) : rectMid2 d = (d.xB + d.xT) / 2 := by
  rw [rectMid2, refCenter_def]; ring

/-- Inverse squared Jacobian $\beta_1 = J_1^{-2}$ along $x_1$. -/
noncomputable def rectBeta1 (d : RectDomain) : ℝ := refBeta d.xL d.xR

theorem rectBeta1_def (d : RectDomain) : rectBeta1 d = (rectJac1 d)⁻¹ ^ 2 :=
  refBeta_eq_inv_sq d.xL d.xR

theorem rectBeta1_eq_zpow (d : RectDomain) : rectBeta1 d = (rectJac1 d) ^ (-2 : ℤ) := rfl

/-- Inverse squared Jacobian $\beta_2 = J_2^{-2}$ along $x_2$. -/
noncomputable def rectBeta2 (d : RectDomain) : ℝ := refBeta d.xB d.xT

theorem rectBeta2_def (d : RectDomain) : rectBeta2 d = (rectJac2 d)⁻¹ ^ 2 :=
  refBeta_eq_inv_sq d.xB d.xT

theorem rectBeta2_eq_zpow (d : RectDomain) : rectBeta2 d = (rectJac2 d) ^ (-2 : ℤ) := rfl

/-- Affine reference-to-physical map $x_1(y_1) = J_1 y_1 + \bar{x}_1$. -/
noncomputable def rectRefMapX1 (d : RectDomain) (y1 : ℝ) : ℝ := refToPhys d.xL d.xR y1

theorem rectRefMapX1_def (d : RectDomain) (y1 : ℝ) :
    rectRefMapX1 d y1 = refToPhys d.xL d.xR y1 := rfl

/-- Affine reference-to-physical map $x_2(y_2) = J_2 y_2 + \bar{x}_2$. -/
noncomputable def rectRefMapX2 (d : RectDomain) (y2 : ℝ) : ℝ := refToPhys d.xB d.xT y2

theorem rectRefMapX2_def (d : RectDomain) (y2 : ℝ) :
    rectRefMapX2 d y2 = refToPhys d.xB d.xT y2 := rfl

/-- Inverse affine physical-to-reference map $y_1(x_1) = J_1^{-1}(x_1 - \bar{x}_1)$. -/
noncomputable def rectPhysToRefX1 (d : RectDomain) (x1 : ℝ) : ℝ := physToRef d.xL d.xR x1

/-- Inverse affine physical-to-reference map $y_2(x_2) = J_2^{-1}(x_2 - \bar{x}_2)$. -/
noncomputable def rectPhysToRefX2 (d : RectDomain) (x2 : ℝ) : ℝ := physToRef d.xB d.xT x2

theorem rectRefMapX1_mem_Ioo {d : RectDomain} (hd : d.IsNonDegenerate) {y1 : ℝ}
    (hy1 : y1 ∈ Ioo (-1 : ℝ) 1) :
    d.xL < rectRefMapX1 d y1 ∧ rectRefMapX1 d y1 < d.xR := by
  rw [rectRefMapX1_def, refToPhys_def]
  constructor <;> nlinarith [hd.1, hy1.1, hy1.2]

theorem rectRefMapX2_mem_Ioo {d : RectDomain} (hd : d.IsNonDegenerate) {y2 : ℝ}
    (hy2 : y2 ∈ Ioo (-1 : ℝ) 1) :
    d.xB < rectRefMapX2 d y2 ∧ rectRefMapX2 d y2 < d.xT := by
  rw [rectRefMapX2_def, refToPhys_def]
  constructor <;> nlinarith [hd.2, hy2.1, hy2.2]

theorem rectMem_gammaR_diff_corners {d : RectDomain} (hd : d.IsNonDegenerate) {y2 : ℝ}
    (hy2 : y2 ∈ Ioo (-1 : ℝ) 1) :
    (d.xR, rectRefMapX2 d y2) ∈ d.gammaR \ d.cornerSet := by
  have hlt := rectRefMapX2_mem_Ioo hd hy2
  refine ⟨⟨rfl, hlt.1.le, hlt.2.le⟩, ?_⟩
  rintro (h | h | h | h)
  · exact hlt.2.ne (congrArg Prod.snd h)
  · exact hlt.1.ne' (congrArg Prod.snd h)
  · exact hd.1.ne' (congrArg Prod.fst h)
  · exact hd.1.ne' (congrArg Prod.fst h)

theorem rectMem_gammaL_diff_corners {d : RectDomain} (hd : d.IsNonDegenerate) {y2 : ℝ}
    (hy2 : y2 ∈ Ioo (-1 : ℝ) 1) :
    (d.xL, rectRefMapX2 d y2) ∈ d.gammaL \ d.cornerSet := by
  have hlt := rectRefMapX2_mem_Ioo hd hy2
  refine ⟨⟨rfl, hlt.1.le, hlt.2.le⟩, ?_⟩
  rintro (h | h | h | h)
  · exact hd.1.ne (congrArg Prod.fst h)
  · exact hd.1.ne (congrArg Prod.fst h)
  · exact hlt.2.ne (congrArg Prod.snd h)
  · exact hlt.1.ne' (congrArg Prod.snd h)

theorem rectMem_gammaT_diff_corners {d : RectDomain} (hd : d.IsNonDegenerate) {y1 : ℝ}
    (hy1 : y1 ∈ Ioo (-1 : ℝ) 1) :
    (rectRefMapX1 d y1, d.xT) ∈ d.gammaT \ d.cornerSet := by
  have hlt := rectRefMapX1_mem_Ioo hd hy1
  refine ⟨⟨⟨hlt.1.le, hlt.2.le⟩, rfl⟩, ?_⟩
  rintro (h | h | h | h)
  · exact hlt.2.ne (congrArg Prod.fst h)
  · exact hd.2.ne' (congrArg Prod.snd h)
  · exact hlt.1.ne' (congrArg Prod.fst h)
  · exact hd.2.ne' (congrArg Prod.snd h)

theorem rectMem_gammaB_diff_corners {d : RectDomain} (hd : d.IsNonDegenerate) {y1 : ℝ}
    (hy1 : y1 ∈ Ioo (-1 : ℝ) 1) :
    (rectRefMapX1 d y1, d.xB) ∈ d.gammaB \ d.cornerSet := by
  have hlt := rectRefMapX1_mem_Ioo hd hy1
  refine ⟨⟨⟨hlt.1.le, hlt.2.le⟩, rfl⟩, ?_⟩
  rintro (h | h | h | h)
  · exact hd.2.ne (congrArg Prod.snd h)
  · exact hlt.2.ne (congrArg Prod.fst h)
  · exact hd.2.ne (congrArg Prod.snd h)
  · exact hlt.1.ne' (congrArg Prod.fst h)

@[simp, grind =]
theorem rectRefMapX1_neg_one (d : RectDomain) : rectRefMapX1 d (-1) = d.xL :=
  refToPhys_neg_one d.xL d.xR

@[simp, grind =]
theorem rectRefMapX1_one (d : RectDomain) : rectRefMapX1 d 1 = d.xR :=
  refToPhys_one d.xL d.xR

@[simp, grind =]
theorem rectRefMapX2_neg_one (d : RectDomain) : rectRefMapX2 d (-1) = d.xB :=
  refToPhys_neg_one d.xB d.xT

@[simp, grind =]
theorem rectRefMapX2_one (d : RectDomain) : rectRefMapX2 d 1 = d.xT :=
  refToPhys_one d.xB d.xT

theorem rectJac1_pos {d : RectDomain} (hd : d.IsNonDegenerate) : 0 < rectJac1 d :=
  refJacobian_pos hd.1

theorem rectJac2_pos {d : RectDomain} (hd : d.IsNonDegenerate) : 0 < rectJac2 d :=
  refJacobian_pos hd.2

theorem rectBeta1_pos {d : RectDomain} (hd : d.IsNonDegenerate) : 0 < rectBeta1 d :=
  refBeta_pos hd.1

theorem rectBeta2_pos {d : RectDomain} (hd : d.IsNonDegenerate) : 0 < rectBeta2 d :=
  refBeta_pos hd.2

theorem sqrt_rectBeta1 {d : RectDomain} (hd : d.IsNonDegenerate) :
    Real.sqrt (rectBeta1 d) = (rectJac1 d)⁻¹ :=
  sqrt_refBeta hd.1

theorem sqrt_rectBeta2 {d : RectDomain} (hd : d.IsNonDegenerate) :
    Real.sqrt (rectBeta2 d) = (rectJac2 d)⁻¹ :=
  sqrt_refBeta hd.2

@[grind =]
theorem rectPhysToRefX1_refMap {d : RectDomain} (hd : d.IsNonDegenerate) (y1 : ℝ) :
    rectPhysToRefX1 d (rectRefMapX1 d y1) = y1 :=
  physToRef_refToPhys hd.1 y1

@[grind =]
theorem rectRefMapX1_physToRef {d : RectDomain} (hd : d.IsNonDegenerate) (x1 : ℝ) :
    rectRefMapX1 d (rectPhysToRefX1 d x1) = x1 :=
  refToPhys_physToRef hd.1 x1

@[grind =]
theorem rectPhysToRefX2_refMap {d : RectDomain} (hd : d.IsNonDegenerate) (y2 : ℝ) :
    rectPhysToRefX2 d (rectRefMapX2 d y2) = y2 :=
  physToRef_refToPhys hd.2 y2

@[grind =]
theorem rectRefMapX2_physToRef {d : RectDomain} (hd : d.IsNonDegenerate) (x2 : ℝ) :
    rectRefMapX2 d (rectPhysToRefX2 d x2) = x2 :=
  refToPhys_physToRef hd.2 x2

theorem rectPhysToRefX1_xL {d : RectDomain} (hd : d.IsNonDegenerate) :
    rectPhysToRefX1 d d.xL = -1 := by
  rw [← rectRefMapX1_neg_one d, rectPhysToRefX1_refMap hd]

theorem rectPhysToRefX1_xR {d : RectDomain} (hd : d.IsNonDegenerate) :
    rectPhysToRefX1 d d.xR = 1 := by
  rw [← rectRefMapX1_one d, rectPhysToRefX1_refMap hd]

theorem rectPhysToRefX2_xB {d : RectDomain} (hd : d.IsNonDegenerate) :
    rectPhysToRefX2 d d.xB = -1 := by
  rw [← rectRefMapX2_neg_one d, rectPhysToRefX2_refMap hd]

theorem rectPhysToRefX2_xT {d : RectDomain} (hd : d.IsNonDegenerate) :
    rectPhysToRefX2 d d.xT = 1 := by
  rw [← rectRefMapX2_one d, rectPhysToRefX2_refMap hd]

theorem hasDerivAt_rectPhysToRefX1 (d : RectDomain) (x1 : ℝ) :
    HasDerivAt (rectPhysToRefX1 d) (rectJac1 d)⁻¹ x1 := by
  have heq : rectPhysToRefX1 d = fun z ↦ (rectJac1 d)⁻¹ * (z - rectMid1 d) := by
    ext z; exact physToRef_def d.xL d.xR z
  rw [heq]
  simpa using ((hasDerivAt_id x1).sub_const (rectMid1 d)).const_mul (rectJac1 d)⁻¹

theorem hasDerivAt_rectPhysToRefX2 (d : RectDomain) (x2 : ℝ) :
    HasDerivAt (rectPhysToRefX2 d) (rectJac2 d)⁻¹ x2 := by
  have heq : rectPhysToRefX2 d = fun z ↦ (rectJac2 d)⁻¹ * (z - rectMid2 d) := by
    ext z; exact physToRef_def d.xB d.xT z
  rw [heq]
  simpa using ((hasDerivAt_id x2).sub_const (rectMid2 d)).const_mul (rectJac2 d)⁻¹

/-! ### Fractional Operator Calculus and Matrix Commutation Helpers -/

/-- Right-inversion $\partial_t^{-1/2}(\partial_t^{1/2} f)(t) = f(t)$ for $f \in C^1([0, b])$
vanishing at $t = 0$. -/
theorem halfTimeIntegral_halfTimeDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b t : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Ioc 0 b) (hf0 : f 0 = 0) :
    halfTimeIntegral (halfTimeDeriv f) t = f t := by
  have hcongr : halfTimeIntegral (halfTimeDeriv f) t =
      riemannLiouvilleIntegral (1 / 2) 0 (caputoDeriv (1 / 2) 0 f) t := by
    rw [halfTimeIntegral_def]
    refine riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Ioo 0 b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
    rw [← halfTimeIntegral_deriv_eq_halfTimeDeriv hf hτ' hf0, caputoDeriv_def,
      halfTimeIntegral_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [hcongr, riemannLiouvilleIntegral_caputoDeriv (by norm_num) (by norm_num) hf
    (Ioc_subset_Icc_self ht), hf0, sub_zero]

private lemma hasDerivAt_setIntegral_Ioo_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t) (f x) x := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  let fext : ℝ → E := fun y ↦ f (Set.projIcc a b hab y)
  have hfext : Continuous fext :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun y ↦
      (Set.projIcc a b hab y).2
  have hfext_eq : Set.EqOn fext f (Icc a b) := fun y hy ↦ by
    dsimp [fext]; rw [Set.projIcc_of_mem hab hy]
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, fext t) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    (hfext_eq ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm

/-- Differentiability and exact derivative formula for `halfTimeIntegral f` on $(0, b)$ when
$f \in C^1([0, b])$. -/
theorem hasDerivAt_halfTimeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b t : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    HasDerivAt (halfTimeIntegral f) (halfTimeDeriv f t) t := by
  have hab : 0 < b := ht.1.trans ht.2
  let g : ℝ → E := derivWithin f (Icc 0 b)
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hg_eq : ∀ s ∈ Ioo 0 b, g s = deriv f s := fun s hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hg_int : ∀ y ∈ Icc 0 b, ∫ s in Ioo 0 y, g s = f y - f 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    · have hcongr : ∫ s in Ioo 0 y, g s = ∫ s in Ioo 0 y, deriv f s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          hg_eq s ⟨hs.1, hs.2.trans_le hy.2⟩
      have hcont_f : ContinuousOn f [[0, y]] := by
        rw [uIcc_of_le hy0.le]; exact hf.continuousOn.mono (Icc_subset_Icc_right hy.2)
      have hdiff_f : ∀ x ∈ uIoo 0 y, DifferentiableAt ℝ f x := by
        intro x hx
        rw [uIoo_of_lt hy0] at hx
        exact (hf.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds hx.1 (hx.2.trans_le hy.2))
      have hint_g : IntervalIntegrable g volume 0 y :=
        (hg_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy0.le
      have hint_df : IntervalIntegrable (deriv f) volume 0 y := by
        refine hint_g.congr_ae ?_
        rw [uIoc_of_le hy0.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 y, self_mem_ae_restrict measurableSet_Ioo,
          fun s hs ↦ hg_eq s ⟨hs.1, hs.2.trans_le hy.2⟩⟩
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy0.le]
      exact intervalIntegral.integral_deriv_eq_sub_uIoo hcont_f hdiff_f hint_df
  have hev : halfTimeIntegral f =ᶠ[𝓝 t] fun y ↦
      (∫ s in Ioo 0 y, halfTimeIntegral g s) +
        ((y ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ)) • f 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [halfTimeIntegral_def]
    have hsplit : riemannLiouvilleIntegral (1 / 2) 0 f y =
        riemannLiouvilleIntegral (1 / 2) 0
          ((fun _ ↦ f 0) + riemannLiouvilleIntegral 1 0 g) y := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      dsimp only [Pi.add_apply]
      rw [riemannLiouvilleIntegral_one, hg_int s ⟨hs.1.le, hs.2.le.trans hy.2.le⟩, add_sub_cancel]
    have hint1 : RiemannLiouvilleIntegrable (1 / 2) 0 (fun _ : ℝ ↦ f 0) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const
    have hint2 : RiemannLiouvilleIntegrable (1 / 2) 0 (riemannLiouvilleIntegral 1 0 g) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
        ((continuousOn_riemannLiouvilleIntegral one_pos hab.le hg_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hsplit, riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_const (by norm_num) hy.1.le (f 0),
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (by norm_num) one_pos hg_cont
        (Ioo_subset_Icc_self hy),
      add_comm (1 / 2 : ℝ) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by norm_num) hg_cont
        (Ioo_subset_Icc_self hy),
      riemannLiouvilleIntegral_one]
    simp only [sub_zero]
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, add_comm]
    rfl
  have hd1 : HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, halfTimeIntegral g s) (halfTimeIntegral g t) t :=
    hasDerivAt_setIntegral_Ioo_continuousOn
      (continuousOn_riemannLiouvilleIntegral (by norm_num) hab.le hg_cont) ht
  have hd2 : HasDerivAt (fun y ↦ (y ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ)) • f 0)
      ((t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ)) • f 0) t := by
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) ((1 / 2) * t ^ ((1 / 2 : ℝ) - 1)) t := by
      simpa using (hasDerivAt_id' t).rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.1.ne')
    have hdiv : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ))
        (t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ)) t := by
      refine (hpow.div_const (Real.Gamma (3 / 2 : ℝ))).congr_deriv ?_
      have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      field_simp [hG.ne']
    exact hdiv.smul_const (f 0)
  have hsum := (hd1.add hd2).congr_of_eventuallyEq hev
  have hval : halfTimeDeriv f t =
      halfTimeIntegral g t + (t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ)) • f 0 := by
    rw [halfTimeDeriv_def, riemannLiouvilleDeriv_eq_caputoDeriv_add (by norm_num) hf ht,
      caputoDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero, halfTimeIntegral_def]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ (hg_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm
  rwa [← hval] at hsum

/-- Finite-sum additivity of `halfTimeIntegral`. -/
theorem halfTimeIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {t : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable (1 / 2) 0 (f i) t) :
    halfTimeIntegral (fun τ ↦ ∑ i ∈ s, f i τ) t = ∑ i ∈ s, halfTimeIntegral (f i) t := by
  classical
  induction s using Finset.induction with
  | empty => exact halfTimeIntegral_zero (E := E) t
  | @insert a s ha ih =>
    have hfa : RiemannLiouvilleIntegrable (1 / 2) 0 (f a) t :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, RiemannLiouvilleIntegrable (1 / 2) 0 (f i) t :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : RiemannLiouvilleIntegrable (1 / 2) 0 (fun τ ↦ ∑ i ∈ s, f i τ) t := by
      clear ih ha hfa hf
      induction s using Finset.induction with
      | empty => simp
      | @insert b s' hb ih' =>
        have hfb : RiemannLiouvilleIntegrable (1 / 2) 0 (f b) t :=
          hfs b (Finset.mem_insert_self b s')
        have hfs' : RiemannLiouvilleIntegrable (1 / 2) 0 (fun τ ↦ ∑ i ∈ s', f i τ) t :=
          ih' fun j hj ↦ hfs j (Finset.mem_insert_of_mem hj)
        have hfun : (fun τ ↦ ∑ i ∈ insert b s', f i τ) = f b + fun τ ↦ ∑ i ∈ s', f i τ := by
          ext τ; exact Finset.sum_insert hb
        rw [hfun]
        exact hfb.add hfs'
    have hfun : (fun τ ↦ ∑ i ∈ insert a s, f i τ) = f a + fun τ ↦ ∑ i ∈ s, f i τ := by
      ext τ; exact Finset.sum_insert ha
    rw [hfun, halfTimeIntegral_add hfa hsum_int, Finset.sum_insert ha, ih hfs]

/-- Finite-sum additivity of `halfTimeDeriv`. -/
theorem halfTimeDeriv_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {t : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ∀ᶠ y in 𝓝 t, RiemannLiouvilleIntegrable (1 / 2) 0 (f i) y)
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (halfTimeIntegral (f i)) t) :
    halfTimeDeriv (fun τ ↦ ∑ i ∈ s, f i τ) t = ∑ i ∈ s, halfTimeDeriv (f i) t := by
  rw [halfTimeDeriv_eq_deriv_halfTimeIntegral]
  have hev : halfTimeIntegral (fun τ ↦ ∑ i ∈ s, f i τ) =ᶠ[𝓝 t]
      fun y ↦ ∑ i ∈ s, halfTimeIntegral (f i) y := by
    have hall : ∀ᶠ y in 𝓝 t, ∀ i ∈ s, RiemannLiouvilleIntegrable (1 / 2) 0 (f i) y :=
      (Filter.eventually_all_finset s).mpr hf
    filter_upwards [hall] with y hy
    exact halfTimeIntegral_finset_sum hy
  rw [hev.deriv_eq, deriv_fun_sum fun i hi ↦ hdiff i hi]
  exact Finset.sum_congr rfl fun i _ ↦ (halfTimeDeriv_eq_deriv_halfTimeIntegral (f i) t).symm

/-- Commutation of `halfTimeIntegral` with a real-linear map from a finite-dimensional normed
space. -/
theorem halfTimeIntegral_linearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →ₗ[ℝ] F) {b t : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    halfTimeIntegral (fun τ ↦ L (f τ)) t = L (halfTimeIntegral f t) := by
  have hint : RiemannLiouvilleIntegrable (1 / 2) 0 f t :=
    ContinuousOn.riemannLiouvilleIntegrable (by norm_num) (hf.mono (Icc_subset_Icc_right ht.2))
  let Lc : E →L[ℝ] F := L.toContinuousLinearMap
  rw [halfTimeIntegral_def, riemannLiouvilleIntegral_def, halfTimeIntegral_def,
    riemannLiouvilleIntegral_def]
  change (∫ τ in Ioo 0 t, ((t - τ) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • Lc (f τ)) =
    Lc (∫ τ in Ioo 0 t, ((t - τ) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • f τ)
  rw [← Lc.integral_comp_comm ((riemannLiouvilleIntegrable_iff).mp hint)]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [Lc.map_smul]

/-- Entrywise commutation `(halfTimeIntegral F t) i j = halfTimeIntegral (fun τ ↦ F τ i j) t`
for matrix-valued functions continuous on $[0, b]$. -/
theorem halfTimeIntegral_matrix_apply {m n : ℕ} {b t : ℝ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ}
    (hF : ∀ i j, ContinuousOn (fun τ ↦ F τ i j) (Icc 0 b))
    (ht : t ∈ Icc 0 b) (i : Fin m) (j : Fin n) :
    halfTimeIntegral F t i j = halfTimeIntegral (fun τ ↦ F τ i j) t := by
  have hcont : ContinuousOn F (Icc 0 b) :=
    continuousOn_pi.mpr fun p ↦ continuousOn_pi.mpr fun q ↦ hF p q
  let evalLin : Matrix (Fin m) (Fin n) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (halfTimeIntegral_linearMap evalLin hcont ht).symm

/-- Entrywise commutation `(halfTimeDeriv F t) i j = halfTimeDeriv (fun τ ↦ F τ i j) t`
for matrix-valued functions $C^1$ on $[0, b]$. -/
theorem halfTimeDeriv_matrix_apply {m n : ℕ} {b t : ℝ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ}
    (hF : ∀ i j, ContDiffOn ℝ 1 (fun τ ↦ F τ i j) (Icc 0 b))
    (ht : t ∈ Ioo 0 b) (i : Fin m) (j : Fin n) :
    halfTimeDeriv F t i j = halfTimeDeriv (fun τ ↦ F τ i j) t := by
  have hcont : ∀ p q, ContinuousOn (fun τ ↦ F τ p q) (Icc 0 b) :=
    fun p q ↦ (hF p q).continuousOn
  have hev : ∀ p q, HasDerivAt (fun τ ↦ halfTimeIntegral F τ p q)
      (halfTimeDeriv (fun τ ↦ F τ p q) t) t := fun p q ↦ by
    have hd := hasDerivAt_halfTimeIntegral (hF p q) ht
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact halfTimeIntegral_matrix_apply hcont (Ioo_subset_Icc_self hτ) p q
  have hmat : HasDerivAt (halfTimeIntegral F)
      (Matrix.of fun p q ↦ halfTimeDeriv (fun τ ↦ F τ p q) t) t :=
    hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mpr fun q ↦ hev p q
  rw [halfTimeDeriv_eq_deriv_halfTimeIntegral, hmat.deriv]
  rfl

/-- Differentiability of `halfTimeIntegral` for a $C^1$ matrix-valued trajectory. -/
theorem hasDerivAt_halfTimeIntegral_matrix {m n : ℕ} {b t : ℝ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ}
    (hF : ∀ i j, ContDiffOn ℝ 1 (fun τ ↦ F τ i j) (Icc 0 b))
    (ht : t ∈ Ioo 0 b) :
    HasDerivAt (halfTimeIntegral F) (halfTimeDeriv F t) t := by
  have hcont : ∀ p q, ContinuousOn (fun τ ↦ F τ p q) (Icc 0 b) :=
    fun p q ↦ (hF p q).continuousOn
  have hev : ∀ p q, HasDerivAt (fun τ ↦ halfTimeIntegral F τ p q)
      (halfTimeDeriv F t p q) t := fun p q ↦ by
    rw [halfTimeDeriv_matrix_apply hF ht p q]
    have hd := hasDerivAt_halfTimeIntegral (hF p q) ht
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact halfTimeIntegral_matrix_apply hcont (Ioo_subset_Icc_self hτ) p q
  exact hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mpr fun q ↦ hev p q

/-- Commutation of `halfTimeDeriv` with a real-linear map on matrices. -/
theorem halfTimeDeriv_linearMap_matrix {m n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℝ] F) {b t : ℝ}
    {U : ℝ → Matrix (Fin m) (Fin n) ℂ}
    (hU : ∀ i j, ContDiffOn ℝ 1 (fun τ ↦ U τ i j) (Icc 0 b))
    (ht : t ∈ Ioo 0 b) :
    halfTimeDeriv (fun τ ↦ L (U τ)) t = L (halfTimeDeriv U t) := by
  have hcont : ContinuousOn U (Icc 0 b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hU i j).continuousOn
  have hd : HasDerivAt (halfTimeIntegral U) (halfTimeDeriv U t) t :=
    hasDerivAt_halfTimeIntegral_matrix hU ht
  let Lc : Matrix (Fin m) (Fin n) ℂ →L[ℝ] F := L.toContinuousLinearMap
  have hLd : HasDerivAt (fun τ ↦ Lc (halfTimeIntegral U τ)) (Lc (halfTimeDeriv U t)) t :=
    Lc.hasFDerivAt.comp_hasDerivAt t hd
  have hev : (fun τ ↦ halfTimeIntegral (fun s ↦ L (U s)) τ) =ᶠ[𝓝 t]
      fun τ ↦ Lc (halfTimeIntegral U τ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact halfTimeIntegral_linearMap L hcont (Ioo_subset_Icc_self hτ)
  rw [halfTimeDeriv_eq_deriv_halfTimeIntegral]
  exact (hLd.congr_of_eventuallyEq hev).deriv


end Papers.arxiv_2405_16291
