module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.TimeDependentLaplace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Full Laplace-Space BVP Solution: Matrix Invertibility and Unit-Forcing Minimum Principle

This module begins the Appendix B (`App:Sec:DensitySolutions`, `main.tex` lines 734–765)
boundary-value closure for `arXiv:2405.10698v2`:
1. Non-singularity of the $4 \times 4$ boundary-condition matrix $\mathsf{M}(s)$ for all $s \ge 0$
   via a Sturm–Liouville weighted energy identity (`laplaceMatrix_det_ne_zero`).
2. Unit-forcing solution `laplaceUnitCoeffs` and origin jump $\Phi_0(s) = \text{laplaceUnitJump}$,
   derivatives and continuity of $\hat{P}_R^{[i]}$, and compact-interval minimum-principle
   positivity and boundary-slope signs on $(0, L)$ (`laplaceUnitPR_positivity_and_flux`).

## Source correspondence

* Appendix B (`App:Sec:DensitySolutions`), Eqs. `(B22)`–`(B23)` (`eq:BCsMatrixEq_Appendix`,
  `eq:JumpConditionResettingOrigin_Appendix`) and text lines 734–765 of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Invertibility of `laplaceMatrix` via Sturm–Liouville weighted energy -/

private lemma eq_zero_on_Icc_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx; by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x hx) (Ne.symm hne)
  linarith [intervalIntegral.integral_pos hab hf_cont
    (fun y hy ↦ hf_nonneg y ⟨hy.1.le, hy.2⟩) ⟨x, hx, hpos⟩]

private lemma sl_energy_interval {w u u' : ℝ → ℝ} {D₀ s μ α β : ℝ} (hD : D₀ ≠ 0)
    (hw : ∀ x, HasDerivAt w (-(μ / D₀) * w x) x)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' ((s * u x + μ * u' x) / D₀) x) :
    ∫ x in α..β, w x * (D₀ * u' x ^ 2 + s * u x ^ 2) =
      D₀ * w β * u' β * u β - D₀ * w α * u' α * u α := by
  have hF : ∀ x, HasDerivAt (fun t ↦ D₀ * w t * u' t * u t)
      (w x * (D₀ * u' x ^ 2 + s * u x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ D₀ * w t * u' t) (s * w x * u x) x := by
      convert ((hw x).const_mul D₀).mul (hu' x) using 1; field_simp [hD]; ring
    convert h1.mul (hu x) using 1; ring
  have hint : IntervalIntegrable (fun x ↦ w x * (D₀ * u' x ^ 2 + s * u x ^ 2)) volume α β :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hw x).continuousAt.mul (((hu' x).continuousAt.pow 2).const_mul D₀ |>.add
        (((hu x).continuousAt.pow 2).const_mul s))).continuousOn.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) hint

/-- Componentwise characterization of `(laplaceMatrix h a L D₀ s).mulVec c = 0`. -/
theorem laplaceMatrix_mulVec_eq_zero_iff {h a L D₀ s : ℝ} (hD : D₀ ≠ 0) (c : Fin 4 → ℝ) :
    (laplaceMatrix h a L D₀ s).mulVec c = 0 ↔
      c 0 * laplaceHomA1 h a D₀ s 0 + c 1 * laplaceHomB1 h a D₀ s 0 = 0 ∧
        c 2 * laplaceHomA2 h a L D₀ s L + c 3 * laplaceHomB2 h a L D₀ s L = 0 ∧
        c 0 * laplaceHomA1 h a D₀ s a + c 1 * laplaceHomB1 h a D₀ s a =
          c 2 * laplaceHomA2 h a L D₀ s a + c 3 * laplaceHomB2 h a L D₀ s a ∧
        D₀ * ((c 2 * laplaceHomA2Deriv h a L D₀ s a + c 3 * laplaceHomB2Deriv h a L D₀ s a) -
          (c 0 * laplaceHomA1Deriv h a D₀ s a + c 1 * laplaceHomB1Deriv h a D₀ s a)) =
          (h / a + h / (L - a)) *
            (c 0 * laplaceHomA1 h a D₀ s a + c 1 * laplaceHomB1 h a D₀ s a) := by
  have hvec : (laplaceMatrix h a L D₀ s).mulVec c = 0 ↔
      (laplaceMatrix h a L D₀ s).mulVec c 0 = 0 ∧
        (laplaceMatrix h a L D₀ s).mulVec c 1 = 0 ∧
        (laplaceMatrix h a L D₀ s).mulVec c 2 = 0 ∧
        (laplaceMatrix h a L D₀ s).mulVec c 3 = 0 := by
    refine ⟨fun heq ↦ by rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption
  rw [hvec]
  simp only [laplaceMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  refine and_congr (by constructor <;> intro H <;> linarith)
    (and_congr (by constructor <;> intro H <;> linarith)
      (and_congr (by constructor <;> intro H <;> linarith) ?_))
  have hm : D₀ * ((h / a + h / (L - a)) / D₀) = h / a + h / (L - a) := mul_div_cancel₀ _ hD
  constructor
  · intro H
    linear_combination -congrArg (D₀ * ·) H +
      (c 0 * laplaceHomA1 h a D₀ s a + c 1 * laplaceHomB1 h a D₀ s a) * hm
  · intro H
    have hdiv := congrArg (· / D₀) H
    rw [mul_div_cancel_left₀ _ hD] at hdiv
    linear_combination -hdiv

private lemma laplaceMatrix_mulVec_eq_zero_imp {h a L D₀ s : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s) {c : Fin 4 → ℝ}
    (hc : (laplaceMatrix h a L D₀ s).mulVec c = 0) : c = 0 := by
  have hLa : L - a ≠ 0 := (sub_pos.mpr haL).ne'
  obtain ⟨hbc0, hbcL, hcont, hjump⟩ := (laplaceMatrix_mulVec_eq_zero_iff hD.ne' c).mp hc
  let u₁ : ℝ → ℝ := fun x ↦ c 0 * laplaceHomA1 h a D₀ s x + c 1 * laplaceHomB1 h a D₀ s x
  let u₁' : ℝ → ℝ :=
    fun x ↦ c 0 * laplaceHomA1Deriv h a D₀ s x + c 1 * laplaceHomB1Deriv h a D₀ s x
  let u₂ : ℝ → ℝ :=
    fun x ↦ c 2 * laplaceHomA2 h a L D₀ s x + c 3 * laplaceHomB2 h a L D₀ s x
  let u₂' : ℝ → ℝ :=
    fun x ↦ c 2 * laplaceHomA2Deriv h a L D₀ s x + c 3 * laplaceHomB2Deriv h a L D₀ s x
  let w₁ : ℝ → ℝ := fun x ↦ Real.exp (h * x / (D₀ * a))
  let w₂ : ℝ → ℝ := fun x ↦ Real.exp (h * (L - x) / (D₀ * (L - a)))
  let f₁ : ℝ → ℝ := fun x ↦ w₁ x * (D₀ * u₁' x ^ 2 + s * u₁ x ^ 2)
  let f₂ : ℝ → ℝ := fun x ↦ w₂ x * (D₀ * u₂' x ^ 2 + s * u₂ x ^ 2)
  have hu₁ : ∀ x, HasDerivAt u₁ (u₁' x) x := fun x ↦
    ((hasDerivAt_laplaceHomA1 h a D₀ s x).const_mul (c 0)).fun_add
      ((hasDerivAt_laplaceHomB1 h a D₀ s x).const_mul (c 1))
  have hu₂ : ∀ x, HasDerivAt u₂ (u₂' x) x := fun x ↦
    ((hasDerivAt_laplaceHomA2 h a L D₀ s x).const_mul (c 2)).fun_add
      ((hasDerivAt_laplaceHomB2 h a L D₀ s x).const_mul (c 3))
  have hu₁' : ∀ x, HasDerivAt u₁' ((s * u₁ x + (-(h / a)) * u₁' x) / D₀) x := fun x ↦
    (((hasDerivAt_laplaceHomA1_ode (h := h) x ha0.ne' hD hs).const_mul (c 0)).fun_add
      ((hasDerivAt_laplaceHomB1_ode (h := h) x ha0.ne' hD hs).const_mul (c 1))).congr_deriv
      (by dsimp only [u₁, u₁']; ring)
  have hu₂' : ∀ x, HasDerivAt u₂' ((s * u₂ x + (h / (L - a)) * u₂' x) / D₀) x := fun x ↦
    (((hasDerivAt_laplaceHomA2_ode (h := h) x hLa hD hs).const_mul (c 2)).fun_add
      ((hasDerivAt_laplaceHomB2_ode (h := h) x hLa hD hs).const_mul (c 3))).congr_deriv
      (by dsimp only [u₂, u₂']; ring)
  have hw₁ : ∀ x, HasDerivAt w₁ (-(-(h / a) / D₀) * w₁ x) x := fun x ↦
    (((hasDerivAt_id' x).const_mul (h / (D₀ * a))).exp.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [w₁]; congr 1; ring)).congr_deriv
      (by dsimp only [w₁]; rw [show h / (D₀ * a) * x = h * x / (D₀ * a) by ring]; ring)
  have hw₂ : ∀ x, HasDerivAt w₂ (-((h / (L - a)) / D₀) * w₂ x) x := fun x ↦
    ((((hasDerivAt_id' x).const_sub L).const_mul (h / (D₀ * (L - a)))).exp.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [w₂]; congr 1; ring)).congr_deriv
      (by
        dsimp only [w₂]
        rw [show h / (D₀ * (L - a)) * (L - x) = h * (L - x) / (D₀ * (L - a)) by ring]
        field_simp [hD.ne', hLa])
  have hwa₁ : w₁ a = Real.exp (h / D₀) := by dsimp only [w₁]; congr 1; field_simp [ha0.ne']
  have hwa₂ : w₂ a = Real.exp (h / D₀) := by dsimp only [w₂]; congr 1; field_simp [hLa]
  have hu10 : u₁ 0 = 0 := hbc0
  have hu2L : u₂ L = 0 := hbcL
  have hu2a : u₂ a = u₁ a := hcont.symm
  have hI₁ : ∫ x in (0 : ℝ)..a, f₁ x = Real.exp (h / D₀) * (D₀ * u₁' a) * u₁ a := by
    rw [sl_energy_interval hD.ne' hw₁ hu₁ hu₁', hwa₁, hu10]; ring
  have hI₂ : ∫ x in a..L, f₂ x = -(Real.exp (h / D₀) * (D₀ * u₂' a) * u₁ a) := by
    rw [sl_energy_interval hD.ne' hw₂ hu₂ hu₂', hwa₂, hu2L, hu2a]; ring
  have henergy : (∫ x in (0 : ℝ)..a, f₁ x) + (∫ x in a..L, f₂ x) +
      Real.exp (h / D₀) * (h / a + h / (L - a)) * u₁ a ^ 2 = 0 := by
    rw [hI₁, hI₂]
    have hj : D₀ * (u₂' a - u₁' a) = (h / a + h / (L - a)) * u₁ a := hjump
    calc Real.exp (h / D₀) * (D₀ * u₁' a) * u₁ a +
          -(Real.exp (h / D₀) * (D₀ * u₂' a) * u₁ a) +
          Real.exp (h / D₀) * (h / a + h / (L - a)) * u₁ a ^ 2
        = Real.exp (h / D₀) * u₁ a * ((h / a + h / (L - a)) * u₁ a - D₀ * (u₂' a - u₁' a)) := by
          ring
      _ = 0 := by rw [hj, sub_self, mul_zero]
  have hf₁_nn : ∀ x ∈ Set.Icc 0 a, 0 ≤ f₁ x := fun x _ ↦ by dsimp only [f₁]; positivity
  have hf₂_nn : ∀ x ∈ Set.Icc a L, 0 ≤ f₂ x := fun x _ ↦ by dsimp only [f₂]; positivity
  have hI₁_nn : 0 ≤ ∫ x in (0 : ℝ)..a, f₁ x := intervalIntegral.integral_nonneg ha0.le hf₁_nn
  have hI₂_nn : 0 ≤ ∫ x in a..L, f₂ x := intervalIntegral.integral_nonneg haL.le hf₂_nn
  have hK_pos : 0 < Real.exp (h / D₀) * (h / a + h / (L - a)) :=
    mul_pos (Real.exp_pos _) (add_pos (div_pos hh ha0) (div_pos hh (sub_pos.mpr haL)))
  have hapex_nn : 0 ≤ Real.exp (h / D₀) * (h / a + h / (L - a)) * u₁ a ^ 2 := by positivity
  have hu₁a : u₁ a = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by linarith : Real.exp (h / D₀) * (h / a + h / (L - a)) * u₁ a ^ 2 = 0)).resolve_left
    hK_pos.ne')
  have hu₂a_zero : u₂ a = 0 := by rw [hu2a, hu₁a]
  have hf₁_cont : Continuous f₁ :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hw₁ x).continuousAt).mul
      (((continuous_iff_continuousAt.mpr fun x ↦ (hu₁' x).continuousAt).pow 2).const_mul D₀ |>.add
        (((continuous_iff_continuousAt.mpr fun x ↦ (hu₁ x).continuousAt).pow 2).const_mul s))
  have hf₂_cont : Continuous f₂ :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hw₂ x).continuousAt).mul
      (((continuous_iff_continuousAt.mpr fun x ↦ (hu₂' x).continuousAt).pow 2).const_mul D₀ |>.add
        (((continuous_iff_continuousAt.mpr fun x ↦ (hu₂ x).continuousAt).pow 2).const_mul s))
  have hf₁_0 := eq_zero_on_Icc_of_integral_eq_zero ha0 hf₁_cont.continuousOn hf₁_nn
    (by linarith) 0 ⟨le_rfl, ha0.le⟩
  have hf₂_a := eq_zero_on_Icc_of_integral_eq_zero haL hf₂_cont.continuousOn hf₂_nn
    (by linarith) a ⟨le_rfl, haL.le⟩
  have hu₁'0 : u₁' 0 = 0 := by
    dsimp only [f₁] at hf₁_0
    have hcomb := (mul_eq_zero.mp hf₁_0).resolve_left (Real.exp_pos _).ne'
    have h1 : 0 ≤ s * u₁ 0 ^ 2 := by positivity
    have h2 : 0 ≤ D₀ * u₁' 0 ^ 2 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hD.ne')
  have hu₂'a : u₂' a = 0 := by
    dsimp only [f₂] at hf₂_a
    have hcomb := (mul_eq_zero.mp hf₂_a).resolve_left (Real.exp_pos _).ne'
    have h1 : 0 ≤ s * u₂ a ^ 2 := by positivity
    have h2 : 0 ≤ D₀ * u₂' a ^ 2 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hD.ne')
  have hc01 : c 0 = 0 ∧ c 1 = 0 := by
    have ha10 : laplaceHomA1 h a D₀ s 0 = 1 := by simp [laplaceHomA1_def]
    have hb10 : laplaceHomB1 h a D₀ s 0 = 1 := by simp [laplaceHomB1_def]
    have hsum : c 0 + c 1 = 0 := by rw [ha10, hb10] at hbc0; linarith
    set R₁ := Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)
    have hR₁ : 0 < R₁ := Real.sqrt_pos.mpr (by positivity)
    have hu' : u₁' 0 = (-(h + R₁) * c 0 - (h - R₁) * c 1) / (2 * D₀ * a) := by
      dsimp only [u₁']; rw [laplaceHomA1Deriv_def, laplaceHomB1Deriv_def, ha10, hb10]; ring
    rw [hu₁'0] at hu'
    have hmul := congrArg (· * (2 * D₀ * a)) hu'
    rw [zero_mul, div_mul_cancel₀ _ (by positivity)] at hmul
    have hc0 : c 0 = 0 := (mul_eq_zero.mp
      (by linear_combination hmul.symm + (h - R₁) * hsum : (-2 * R₁) * c 0 = 0)).resolve_left
      (by linarith)
    exact ⟨hc0, by linarith⟩
  have hc23 : c 2 = 0 ∧ c 3 = 0 := by
    let A₂ := c 2 * laplaceHomA2 h a L D₀ s a
    let B₂ := c 3 * laplaceHomB2 h a L D₀ s a
    have hsum : A₂ + B₂ = 0 := hu₂a_zero
    set R₂ := Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)
    have hR₂ : 0 < R₂ := Real.sqrt_pos.mpr (by positivity)
    have hu' : u₂' a = ((h + R₂) * A₂ + (h - R₂) * B₂) / (2 * D₀ * (L - a)) := by
      dsimp only [u₂', A₂, B₂]; rw [laplaceHomA2Deriv_def, laplaceHomB2Deriv_def]; ring
    rw [hu₂'a] at hu'
    have hden2 : 2 * D₀ * (L - a) ≠ 0 := by positivity
    have hmul := congrArg (· * (2 * D₀ * (L - a))) hu'
    rw [zero_mul, div_mul_cancel₀ _ hden2] at hmul
    have hA₂ : A₂ = 0 := (mul_eq_zero.mp
      (by linear_combination hmul.symm - (h - R₂) * hsum : (2 * R₂) * A₂ = 0)).resolve_left
      (by linarith)
    have hB₂ : B₂ = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hA₂).resolve_right (by rw [laplaceHomA2_def]; exact Real.exp_ne_zero _),
      (mul_eq_zero.mp hB₂).resolve_right (by rw [laplaceHomB2_def]; exact Real.exp_ne_zero _)⟩
  ext i; fin_cases i <;> [exact hc01.1; exact hc01.2; exact hc23.1; exact hc23.2]

/-- Non-singularity of the $4 \times 4$ boundary-condition matrix $\mathsf{M}(s)$ for all
$s \ge 0$ (`main.tex:760`). -/
theorem laplaceMatrix_det_ne_zero {h a L D₀ s : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s) :
    (laplaceMatrix h a L D₀ s).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hc_ne (laplaceMatrix_mulVec_eq_zero_imp hh ha0 haL hD hs hc_mul)

theorem laplaceMatrix_isUnit {h a L D₀ s : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s) :
    IsUnit (laplaceMatrix h a L D₀ s).det :=
  isUnit_iff_ne_zero.mpr (laplaceMatrix_det_ne_zero hh ha0 haL hD hs)

/-! ### Unit-forcing solution `laplaceUnitCoeffs`, `laplaceUnitJump`, and minimum principle -/

/-- Unit-forcing coefficient vector $\mathbf{c}_0(s) = \mathsf{M}(s)^{-1}\mathbf{u}_0(s)$
solving `(B22)` with $1 + \hat{J}_R^{[2]}(L^-, s) - \hat{J}_R^{[1]}(0^+, s)$ replaced by $1$. -/
noncomputable def laplaceUnitCoeffs (h a L D₀ s r : ℝ) : Fin 4 → ℝ :=
  (laplaceMatrix h a L D₀ s)⁻¹.mulVec (laplaceRHS h a L D₀ s r 0)

theorem laplaceUnitCoeffs_def (h a L D₀ s r : ℝ) :
    laplaceUnitCoeffs h a L D₀ s r =
      (laplaceMatrix h a L D₀ s)⁻¹.mulVec (laplaceRHS h a L D₀ s r 0) := by rfl

/-- Unit-forcing resetting origin jump
$\Phi_0(s) = \hat{J}_{R,0}^{[2]}(L^-, s) - \hat{J}_{R,0}^{[1]}(0^+, s)$. -/
noncomputable def laplaceUnitJump (h a L D₀ s r : ℝ) : ℝ :=
  let c := laplaceUnitCoeffs h a L D₀ s r
  laplaceResetCurrent2 h a L D₀
      (laplacePR2 h a L D₀ s r 0 c) (laplacePR2Deriv h a L D₀ s r 0 c) L -
    laplaceResetCurrent1 h a D₀
      (laplacePR1 h a L D₀ s r 0 c) (laplacePR1Deriv h a L D₀ s r 0 c) 0

theorem laplaceUnitJump_def (h a L D₀ s r : ℝ) :
    laplaceUnitJump h a L D₀ s r =
      let c := laplaceUnitCoeffs h a L D₀ s r
      laplaceResetCurrent2 h a L D₀
          (laplacePR2 h a L D₀ s r 0 c) (laplacePR2Deriv h a L D₀ s r 0 c) L -
        laplaceResetCurrent1 h a D₀
          (laplacePR1 h a L D₀ s r 0 c) (laplacePR1Deriv h a L D₀ s r 0 c) 0 := by rfl

theorem laplaceMatrix_mulVec_unitCoeffs {h a L D₀ s : ℝ} (r : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s) :
    (laplaceMatrix h a L D₀ s).mulVec (laplaceUnitCoeffs h a L D₀ s r) =
      laplaceRHS h a L D₀ s r 0 := by
  rw [laplaceUnitCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (laplaceMatrix_isUnit hh ha0 haL hD hs), Matrix.one_mulVec]

theorem laplaceUnitCoeffs_unique {h a L D₀ s r : ℝ} {c : Fin 4 → ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s)
    (hc : (laplaceMatrix h a L D₀ s).mulVec c = laplaceRHS h a L D₀ s r 0) :
    c = laplaceUnitCoeffs h a L D₀ s r := by
  rw [laplaceUnitCoeffs_def, ← hc, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (laplaceMatrix_isUnit hh ha0 haL hD hs), Matrix.one_mulVec]

theorem laplaceUnitJump_eq_deriv_jump {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s) :
    let c := laplaceUnitCoeffs h a L D₀ s r
    laplaceUnitJump h a L D₀ s r =
      D₀ * (laplacePR1Deriv h a L D₀ s r 0 c 0 - laplacePR2Deriv h a L D₀ s r 0 c L) := by
  intro c
  obtain ⟨hbc0, hbcL, _, _⟩ :=
    (laplaceMatrix_mulVec_iff hD.ne' c).mp (laplaceMatrix_mulVec_unitCoeffs r hh ha0 haL hD hs)
  rw [laplaceUnitJump_def]; exact (laplace_resetting_origin_jump hbc0 hbcL).symm

theorem hasDerivAt_laplacePR1 (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (laplacePR1 h a L D₀ s r jDiff c)
      (laplacePR1Deriv h a L D₀ s r jDiff c x) x :=
  ((((hasDerivAt_laplacePart1 h a L D₀ s r jDiff x).fun_add
    ((hasDerivAt_laplaceHomA1 h a D₀ s x).const_mul (c 0))).fun_add
    ((hasDerivAt_laplaceHomB1 h a D₀ s x).const_mul (c 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ laplacePR1_def h a L D₀ s r jDiff c y)).congr_deriv
    (laplacePR1Deriv_def h a L D₀ s r jDiff c x).symm

theorem hasDerivAt_laplacePR2 (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (laplacePR2 h a L D₀ s r jDiff c)
      (laplacePR2Deriv h a L D₀ s r jDiff c x) x :=
  ((((hasDerivAt_laplacePart2 h a L D₀ s r jDiff x).fun_add
    ((hasDerivAt_laplaceHomA2 h a L D₀ s x).const_mul (c 2))).fun_add
    ((hasDerivAt_laplaceHomB2 h a L D₀ s x).const_mul (c 3))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ laplacePR2_def h a L D₀ s r jDiff c y)).congr_deriv
    (laplacePR2Deriv_def h a L D₀ s r jDiff c x).symm

theorem hasDerivAt_laplacePR1_ode {h a L D₀ s r : ℝ} (jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ)
    (ha : a ≠ 0) (hD : 0 < D₀) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hden : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0) :
    HasDerivAt (laplacePR1Deriv h a L D₀ s r jDiff c)
      (((s * laplacePR1 h a L D₀ s r jDiff c x - r * laplaceDiffDensity L s r D₀ jDiff x) -
        (h / a) * laplacePR1Deriv h a L D₀ s r jDiff c x) / D₀) x := by
  have hd := ((hasDerivAt_laplacePart1_ode (L := L) jDiff x ha hD (add_nonneg hr hs) hden).fun_add
    ((hasDerivAt_laplaceHomA1_ode (h := h) x ha hD hs).const_mul (c 0))).fun_add
    ((hasDerivAt_laplaceHomB1_ode (h := h) x ha hD hs).const_mul (c 1))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ laplacePR1Deriv_def h a L D₀ s r jDiff c y)).congr_deriv ?_
  rw [laplacePR1_def, laplacePR1Deriv_def]; ring

theorem hasDerivAt_laplacePR2_ode {h a L D₀ s r : ℝ} (jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ)
    (haL : L - a ≠ 0) (hD : 0 < D₀) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hden : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    HasDerivAt (laplacePR2Deriv h a L D₀ s r jDiff c)
      (((s * laplacePR2 h a L D₀ s r jDiff c x - r * laplaceDiffDensity L s r D₀ jDiff x) +
        (h / (L - a)) * laplacePR2Deriv h a L D₀ s r jDiff c x) / D₀) x := by
  have hd := ((hasDerivAt_laplacePart2_ode (L := L) jDiff x haL hD (add_nonneg hr hs)
    hden).fun_add ((hasDerivAt_laplaceHomA2_ode (h := h) x haL hD hs).const_mul (c 2))).fun_add
    ((hasDerivAt_laplaceHomB2_ode (h := h) x haL hD hs).const_mul (c 3))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ laplacePR2Deriv_def h a L D₀ s r jDiff c y)).congr_deriv ?_
  rw [laplacePR2_def, laplacePR2Deriv_def]; ring

theorem continuous_laplacePR1 (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) :
    Continuous (laplacePR1 h a L D₀ s r jDiff c) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_laplacePR1 h a L D₀ s r jDiff c x).continuousAt

theorem continuous_laplacePR2 (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) :
    Continuous (laplacePR2 h a L D₀ s r jDiff c) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_laplacePR2 h a L D₀ s r jDiff c x).continuousAt

theorem continuous_laplacePR1Deriv (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) :
    Continuous (laplacePR1Deriv h a L D₀ s r jDiff c) := by
  have h1 : laplacePR1Deriv h a L D₀ s r jDiff c =
      fun x ↦ laplacePart1Deriv h a L D₀ s r jDiff x +
        c 0 * laplaceHomA1Deriv h a D₀ s x + c 1 * laplaceHomB1Deriv h a D₀ s x :=
    funext (laplacePR1Deriv_def h a L D₀ s r jDiff c)
  have hp : laplacePart1Deriv h a L D₀ s r jDiff = fun x ↦
      laplaceDiffNormConst s r D₀ jDiff *
        (D₀ * r * a ^ 2 / ((r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2)) *
        ((r * laplaceRate s r D₀ * Real.sinh (laplaceRate s r D₀ * (x - L / 2)) -
          laplaceRate s r D₀ ^ 2 * (h / a) * Real.cosh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) :=
    funext (laplacePart1Deriv_def h a L D₀ s r jDiff)
  have hA : laplaceHomA1Deriv h a D₀ s = fun x ↦
      (-(h + Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) *
        laplaceHomA1 h a D₀ s x := funext (laplaceHomA1Deriv_def h a D₀ s)
  have hB : laplaceHomB1Deriv h a D₀ s = fun x ↦
      (-(h - Real.sqrt (h ^ 2 + 4 * D₀ * a ^ 2 * s)) / (2 * D₀ * a)) *
        laplaceHomB1 h a D₀ s x := funext (laplaceHomB1Deriv_def h a D₀ s)
  have hA0 : Continuous (laplaceHomA1 h a D₀ s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_laplaceHomA1 h a D₀ s x).continuousAt
  have hB0 : Continuous (laplaceHomB1 h a D₀ s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_laplaceHomB1 h a D₀ s x).continuousAt
  have harg : Continuous (fun x : ℝ ↦ laplaceRate s r D₀ * (x - L / 2)) :=
    (continuous_id.sub continuous_const).const_mul _
  rw [h1, hp, hA, hB]
  exact (((((Real.continuous_sinh.comp harg).const_mul _).sub
    ((Real.continuous_cosh.comp harg).const_mul _)).div_const _).const_mul _).add
    (hA0.const_mul _ |>.const_mul _) |>.add (hB0.const_mul _ |>.const_mul _)

theorem continuous_laplacePR2Deriv (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) :
    Continuous (laplacePR2Deriv h a L D₀ s r jDiff c) := by
  have h2 : laplacePR2Deriv h a L D₀ s r jDiff c =
      fun x ↦ laplacePart2Deriv h a L D₀ s r jDiff x +
        c 2 * laplaceHomA2Deriv h a L D₀ s x + c 3 * laplaceHomB2Deriv h a L D₀ s x :=
    funext (laplacePR2Deriv_def h a L D₀ s r jDiff c)
  have hp : laplacePart2Deriv h a L D₀ s r jDiff = fun x ↦
      laplaceDiffNormConst s r D₀ jDiff *
        (D₀ * r * (L - a) ^ 2 / ((r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2)) *
        ((r * laplaceRate s r D₀ * Real.sinh (laplaceRate s r D₀ * (x - L / 2)) +
          laplaceRate s r D₀ ^ 2 * (h / (L - a)) *
            Real.cosh (laplaceRate s r D₀ * (x - L / 2))) /
          Real.sinh (laplaceRate s r D₀ * (L / 2))) :=
    funext (laplacePart2Deriv_def h a L D₀ s r jDiff)
  have hA : laplaceHomA2Deriv h a L D₀ s = fun x ↦
      ((h + Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) *
        laplaceHomA2 h a L D₀ s x := funext (laplaceHomA2Deriv_def h a L D₀ s)
  have hB : laplaceHomB2Deriv h a L D₀ s = fun x ↦
      ((h - Real.sqrt (h ^ 2 + 4 * D₀ * (L - a) ^ 2 * s)) / (2 * D₀ * (L - a))) *
        laplaceHomB2 h a L D₀ s x := funext (laplaceHomB2Deriv_def h a L D₀ s)
  have hA0 : Continuous (laplaceHomA2 h a L D₀ s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_laplaceHomA2 h a L D₀ s x).continuousAt
  have hB0 : Continuous (laplaceHomB2 h a L D₀ s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_laplaceHomB2 h a L D₀ s x).continuousAt
  have harg : Continuous (fun x : ℝ ↦ laplaceRate s r D₀ * (x - L / 2)) :=
    (continuous_id.sub continuous_const).const_mul _
  rw [h2, hp, hA, hB]
  exact (((((Real.continuous_sinh.comp harg).const_mul _).add
    ((Real.continuous_cosh.comp harg).const_mul _)).div_const _).const_mul _).add
    (hA0.const_mul _ |>.const_mul _) |>.add (hB0.const_mul _ |>.const_mul _)

private lemma laplaceDiffDensity_zero_pos {L s r D₀ : ℝ} (x : ℝ)
    (hL : 0 < L) (hD : 0 < D₀) (hrs : 0 < r + s) :
    0 < laplaceDiffDensity L s r D₀ 0 x := by
  rw [laplaceDiffDensity_def, laplaceDiffNormConst_def]
  exact mul_pos (by positivity) (div_pos (Real.cosh_pos _)
    (Real.sinh_pos_iff.mpr (mul_pos (laplaceRate_pos hD hrs) (half_pos hL))))

private lemma deriv_nonneg_at_left_min {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f (f' a) a) (hmin : ∀ x ∈ Set.Icc a b, f a ≤ f x) : 0 ≤ f' a := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2 ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin x ⟨hx.1.le, hx.2.le⟩)) (sub_pos.mpr hx.1).le

private lemma deriv_nonpos_at_right_min {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f (f' b) b) (hmin : ∀ x ∈ Set.Icc a b, f b ≤ f x) : f' b ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin x ⟨hx.1.le, hx.2.le⟩))
    (sub_neg.mpr hx.2).le

private lemma exists_lt_right_of_deriv_eq_zero {f f' : ℝ → ℝ} {x₀ b f'' : ℝ}
    (hb : x₀ < b) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'0 : f' x₀ = 0)
    (hf' : HasDerivAt f' f'' x₀) (hf'' : f'' < 0) :
    ∃ x ∈ Set.Ioo x₀ b, f x < f x₀ := by
  have hneg : ∀ᶠ t in 𝓝[>] x₀, f' t < 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hf').2 (Iio_mem_nhds hf''),
      self_mem_nhdsWithin] with t ht (hxt : x₀ < t)
    rw [Set.mem_preimage, Set.mem_Iio, slope_def_field, hf'0, sub_zero] at ht
    by_contra hge; push Not at hge; linarith [div_nonneg hge (sub_pos.mpr hxt).le]
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hneg
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let x := x₀ + min δ (b - x₀) / 2
  have hd_pos : 0 < min δ (b - x₀) := lt_min hδ_pos (sub_pos.mpr hb)
  have hx_mem : x ∈ Set.Ioo x₀ b := by
    dsimp only [x]; exact ⟨by linarith, by linarith [min_le_right δ (b - x₀)]⟩
  have hcont : ContinuousOn f (Set.Icc x₀ x) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope f f' hx_mem.1 hcont (fun t _ ↦ hf t)
  have hξ_neg : f' ξ < 0 := hU_sub ⟨hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    dsimp only [x] at hξ
    constructor <;> linarith [hξ.1, hξ.2, min_le_left δ (b - x₀)]), hξ.1⟩
  have hsub : f x - f x₀ = f' ξ * (x - x₀) :=
    (div_eq_iff (sub_pos.mpr hx_mem.1).ne').mp hmvt.symm
  exact ⟨x, hx_mem, by linarith [mul_neg_of_neg_of_pos hξ_neg (sub_pos.mpr hx_mem.1)]⟩

private lemma exists_lt_left_of_deriv_eq_zero {f f' : ℝ → ℝ} {a x₀ f'' : ℝ}
    (ha : a < x₀) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'0 : f' x₀ = 0)
    (hf' : HasDerivAt f' f'' x₀) (hf'' : f'' < 0) :
    ∃ x ∈ Set.Ioo a x₀, f x < f x₀ := by
  have hpos : ∀ᶠ t in 𝓝[<] x₀, 0 < f' t := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hf').1 (Iio_mem_nhds hf''),
      self_mem_nhdsWithin] with t ht (htx : t < x₀)
    rw [Set.mem_preimage, Set.mem_Iio, slope_def_field, hf'0, sub_zero] at ht
    by_contra hle; push Not at hle
    have hnn : 0 ≤ f' t / (t - x₀) := div_nonneg_of_nonpos hle (sub_neg.mpr htx).le
    linarith
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let x := x₀ - min δ (x₀ - a) / 2
  have hd_pos : 0 < min δ (x₀ - a) := lt_min hδ_pos (sub_pos.mpr ha)
  have hx_mem : x ∈ Set.Ioo a x₀ := by
    dsimp only [x]; exact ⟨by linarith [min_le_right δ (x₀ - a)], by linarith⟩
  have hcont : ContinuousOn f (Set.Icc x x₀) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt).continuousOn
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope f f' hx_mem.2 hcont (fun t _ ↦ hf t)
  have hξ_pos : 0 < f' ξ := hU_sub ⟨hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    dsimp only [x] at hξ
    constructor <;> linarith [hξ.1, hξ.2, min_le_left δ (x₀ - a)]), hξ.2⟩
  have hsub : f x₀ - f x = f' ξ * (x₀ - x) :=
    (div_eq_iff (sub_pos.mpr hx_mem.2).ne').mp hmvt.symm
  exact ⟨x, hx_mem, by linarith [mul_pos hξ_pos (sub_pos.mpr hx_mem.2)]⟩

private lemma not_isMinOn_Ioo_of_ode_neg {f f' : ℝ → ℝ} {α β x f'' : ℝ}
    (hx : x ∈ Set.Ioo α β) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' f'' x) (hf'' : f'' < 0) (hmin : IsMinOn f (Set.Ioo α β) x) :
    False := by
  have hd0 : f' x = 0 := (hf x).deriv ▸ (hmin.isLocalMin (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero
  obtain ⟨y, hy, hlt⟩ := exists_lt_right_of_deriv_eq_zero hx.2 hf hd0 hf' hf''
  exact hlt.not_ge (hmin ⟨hx.1.trans hy.1, hy.2⟩)

private lemma ode_second_deriv_neg {u u' : ℝ → ℝ} {D₀ s μ r pDx x : ℝ}
    (hD : 0 < D₀) (hs : 0 ≤ s) (hr : 0 < r) (hpD : 0 < pDx)
    (hu_le : u x ≤ 0) (hu'_eq : u' x = 0)
    (hu'' : HasDerivAt u' (((s * u x - r * pDx) + μ * u' x) / D₀) x) :
    ∃ f'', HasDerivAt u' f'' x ∧ f'' < 0 := by
  refine ⟨_, hu'', div_neg_of_neg_of_pos ?_ hD⟩
  rw [hu'_eq, mul_zero, add_zero]; nlinarith

/-- Compact-interval minimum-principle positivity and boundary-flux theorem for the unit-forcing
resetting-phase solution $\hat{P}_{R,0}(x, s)$ (`main.tex:760`). -/
theorem laplaceUnitPR_positivity_and_flux {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    let c := laplaceUnitCoeffs h a L D₀ s r
    (∀ x ∈ Set.Icc 0 a, 0 ≤ laplacePR1 h a L D₀ s r 0 c x) ∧
      (∀ x ∈ Set.Icc a L, 0 ≤ laplacePR2 h a L D₀ s r 0 c x) ∧
      (∀ x ∈ Set.Ioo 0 a, 0 < laplacePR1 h a L D₀ s r 0 c x) ∧
      0 < laplacePR1 h a L D₀ s r 0 c a ∧
      (∀ x ∈ Set.Ioo a L, 0 < laplacePR2 h a L D₀ s r 0 c x) ∧
      0 < laplacePR1Deriv h a L D₀ s r 0 c 0 ∧
      laplacePR2Deriv h a L D₀ s r 0 c L < 0 := by
  intro c
  have hL : 0 < L := ha0.trans haL
  have hLa : L - a ≠ 0 := (sub_pos.mpr haL).ne'
  have hrs : 0 < r + s := by linarith
  obtain ⟨hbc0, hbcL, hcont_a, hjump_a⟩ :=
    (laplaceMatrix_mulVec_iff hD.ne' c).mp (laplaceMatrix_mulVec_unitCoeffs r hh ha0 haL hD hs)
  let u₁ := laplacePR1 h a L D₀ s r 0 c
  let u₁' := laplacePR1Deriv h a L D₀ s r 0 c
  let u₂ := laplacePR2 h a L D₀ s r 0 c
  let u₂' := laplacePR2Deriv h a L D₀ s r 0 c
  let u : ℝ → ℝ := fun x ↦ if x < a then u₁ x else u₂ x
  have hu₁_d : ∀ x, HasDerivAt u₁ (u₁' x) x := hasDerivAt_laplacePR1 h a L D₀ s r 0 c
  have hu₂_d : ∀ x, HasDerivAt u₂ (u₂' x) x := hasDerivAt_laplacePR2 h a L D₀ s r 0 c
  have hu₁''_d : ∀ x, HasDerivAt u₁'
      (((s * u₁ x - r * laplaceDiffDensity L s r D₀ 0 x) + (-(h / a)) * u₁' x) / D₀) x :=
    fun x ↦ (@hasDerivAt_laplacePR1_ode h a L D₀ s r 0 c x ha0.ne' hD hr.le hs hden1).congr_deriv
      (by ring)
  have hu₂''_d : ∀ x, HasDerivAt u₂'
      (((s * u₂ x - r * laplaceDiffDensity L s r D₀ 0 x) + (h / (L - a)) * u₂' x) / D₀) x :=
    fun x ↦ (@hasDerivAt_laplacePR2_ode h a L D₀ s r 0 c x hLa hD hr.le hs hden2).congr_deriv
      (by ring)
  have hu_eq1 : ∀ x ∈ Set.Icc 0 a, u x = u₁ x := fun x hx ↦ by
    dsimp only [u]; split_ifs with hlt
    · rfl
    · rw [le_antisymm hx.2 (not_lt.mp hlt)]; exact hcont_a.symm
  have hu_eq2 : ∀ x ∈ Set.Icc a L, u x = u₂ x := fun x hx ↦ by
    dsimp only [u]; split_ifs with hlt
    · exfalso; exact (not_lt.mpr hx.1) hlt
    · rfl
  have hu_cont : ContinuousOn u (Set.Icc 0 L) := by
    refine ((continuous_laplacePR1 h a L D₀ s r 0 c).continuousOn.congr hu_eq1 |>.union_of_isClosed
      ((continuous_laplacePR2 h a L D₀ s r 0 c).continuousOn.congr hu_eq2)
      isClosed_Icc isClosed_Icc).mono fun x hx ↦ ?_
    rcases le_or_gt x a with hxa | hax
    · exact Or.inl ⟨hx.1, hxa⟩
    · exact Or.inr ⟨hax.le, hx.2⟩
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, hL.le⟩ hu_cont
  have hu1_min : ∀ x ∈ Set.Icc 0 a, u xstar ≤ u₁ x := fun x hx ↦ by
    rw [← hu_eq1 x hx]; exact hxstar_min ⟨hx.1, hx.2.trans haL.le⟩
  have hu2_min : ∀ x ∈ Set.Icc a L, u xstar ≤ u₂ x := fun x hx ↦ by
    rw [← hu_eq2 x hx]; exact hxstar_min ⟨ha0.le.trans hx.1, hx.2⟩
  have hu_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ u x := by
    have hxstar_nn : 0 ≤ u xstar := by
      by_contra hxstar_neg; push Not at hxstar_neg
      rcases eq_or_lt_of_le hxstar_mem.1 with hx0_eq | hx0
      · rw [← hx0_eq, hu_eq1 0 ⟨le_rfl, ha0.le⟩] at hxstar_neg
        have hbc0' : u₁ 0 = 0 := hbc0
        linarith
      rcases eq_or_lt_of_le hxstar_mem.2 with hxL_eq | hxL
      · rw [hxL_eq, hu_eq2 L ⟨haL.le, le_rfl⟩] at hxstar_neg
        have hbcL' : u₂ L = 0 := hbcL
        linarith
      rcases lt_trichotomy xstar a with hxa | hxa_eq | hax
      · have hmin1 : IsMinOn u₁ (Set.Ioo 0 a) xstar := fun t ht ↦ by
          change u₁ xstar ≤ u₁ t
          rw [← hu_eq1 xstar ⟨hx0.le, hxa.le⟩]; exact hu1_min t ⟨ht.1.le, ht.2.le⟩
        have hd0 : u₁' xstar = 0 := (hu₁_d xstar).deriv.symm.trans
          (hmin1.isLocalMin (isOpen_Ioo.mem_nhds ⟨hx0, hxa⟩)).deriv_eq_zero
        have hu1_neg : u₁ xstar < 0 := by rwa [← hu_eq1 xstar ⟨hx0.le, hxa.le⟩]
        obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
          (laplaceDiffDensity_zero_pos xstar hL hD hrs) hu1_neg.le hd0 (hu₁''_d xstar)
        exact not_isMinOn_Ioo_of_ode_neg ⟨hx0, hxa⟩ hu₁_d hf'' hf''_neg hmin1
      · have hd1 := deriv_nonpos_at_right_min ha0 (hu₁_d a) fun x hx ↦ by
          rw [← hu_eq1 a ⟨ha0.le, le_rfl⟩, ← hxa_eq]; exact hu1_min x hx
        have hd2 := deriv_nonneg_at_left_min haL (hu₂_d a) fun x hx ↦ by
          rw [← hu_eq2 a ⟨le_rfl, haL.le⟩, ← hxa_eq]; exact hu2_min x hx
        have hu1a_neg : u₁ a < 0 := by
          rw [← hu_eq1 a ⟨ha0.le, le_rfl⟩, ← hxa_eq]; exact hxstar_neg
        have hK_pos : 0 < h / a + h / (L - a) :=
          add_pos (div_pos hh ha0) (div_pos hh (sub_pos.mpr haL))
        have h1 : 0 ≤ D₀ * (u₂' a - u₁' a) := mul_nonneg hD.le (by linarith)
        have h2 : (h / a + h / (L - a)) * u₁ a < 0 := mul_neg_of_pos_of_neg hK_pos hu1a_neg
        have hj : D₀ * (u₂' a - u₁' a) = (h / a + h / (L - a)) * u₁ a := hjump_a
        linarith
      · have hmin2 : IsMinOn u₂ (Set.Ioo a L) xstar := fun t ht ↦ by
          change u₂ xstar ≤ u₂ t
          rw [← hu_eq2 xstar ⟨hax.le, hxL.le⟩]; exact hu2_min t ⟨ht.1.le, ht.2.le⟩
        have hd0 : u₂' xstar = 0 := (hu₂_d xstar).deriv.symm.trans
          (hmin2.isLocalMin (isOpen_Ioo.mem_nhds ⟨hax, hxL⟩)).deriv_eq_zero
        have hu2_neg : u₂ xstar < 0 := by rwa [← hu_eq2 xstar ⟨hax.le, hxL.le⟩]
        obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
          (laplaceDiffDensity_zero_pos xstar hL hD hrs) hu2_neg.le hd0 (hu₂''_d xstar)
        exact not_isMinOn_Ioo_of_ode_neg ⟨hax, hxL⟩ hu₂_d hf'' hf''_neg hmin2
    exact fun x hx ↦ hxstar_nn.trans (hxstar_min hx)
  have hu₁_nn : ∀ x ∈ Set.Icc 0 a, 0 ≤ u₁ x := fun x hx ↦ by
    rw [← hu_eq1 x hx]; exact hu_nonneg x ⟨hx.1, hx.2.trans haL.le⟩
  have hu₂_nn : ∀ x ∈ Set.Icc a L, 0 ≤ u₂ x := fun x hx ↦ by
    rw [← hu_eq2 x hx]; exact hu_nonneg x ⟨ha0.le.trans hx.1, hx.2⟩
  have hu₁_pos : ∀ x ∈ Set.Ioo 0 a, 0 < u₁ x := by
    intro x hx; by_contra hle; push Not at hle
    have hx0 : u₁ x = 0 := le_antisymm hle (hu₁_nn x ⟨hx.1.le, hx.2.le⟩)
    have hmin1 : IsMinOn u₁ (Set.Ioo 0 a) x := fun t ht ↦ by
      change u₁ x ≤ u₁ t
      rw [hx0]; exact hu₁_nn t ⟨ht.1.le, ht.2.le⟩
    have hd0 : u₁' x = 0 :=
      (hu₁_d x).deriv.symm.trans (hmin1.isLocalMin (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero
    obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
      (laplaceDiffDensity_zero_pos x hL hD hrs) hle hd0 (hu₁''_d x)
    exact not_isMinOn_Ioo_of_ode_neg hx hu₁_d hf'' hf''_neg hmin1
  have hu₂_pos : ∀ x ∈ Set.Ioo a L, 0 < u₂ x := by
    intro x hx; by_contra hle; push Not at hle
    have hx0 : u₂ x = 0 := le_antisymm hle (hu₂_nn x ⟨hx.1.le, hx.2.le⟩)
    have hmin2 : IsMinOn u₂ (Set.Ioo a L) x := fun t ht ↦ by
      change u₂ x ≤ u₂ t
      rw [hx0]; exact hu₂_nn t ⟨ht.1.le, ht.2.le⟩
    have hd0 : u₂' x = 0 :=
      (hu₂_d x).deriv.symm.trans (hmin2.isLocalMin (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero
    obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
      (laplaceDiffDensity_zero_pos x hL hD hrs) hle hd0 (hu₂''_d x)
    exact not_isMinOn_Ioo_of_ode_neg hx hu₂_d hf'' hf''_neg hmin2
  have hua_pos : 0 < u₁ a := by
    by_contra hle; push Not at hle
    have hua0 : u₁ a = 0 := le_antisymm hle (hu₁_nn a ⟨ha0.le, le_rfl⟩)
    have hd1 := deriv_nonpos_at_right_min ha0 (hu₁_d a) fun x hx ↦ by
      rw [hua0]; exact hu₁_nn x hx
    have hd2 := deriv_nonneg_at_left_min haL (hu₂_d a) fun x hx ↦ by
      change laplacePR2 h a L D₀ s r 0 c a ≤ u₂ x
      rw [← hcont_a, show laplacePR1 h a L D₀ s r 0 c a = u₁ a from rfl, hua0]
      exact hu₂_nn x hx
    have hj0 : D₀ * (u₂' a - u₁' a) = 0 := by
      have hj : D₀ * (u₂' a - u₁' a) = (h / a + h / (L - a)) * u₁ a := hjump_a
      rw [hj, hua0, mul_zero]
    have hd1_eq0 : u₁' a = 0 := by linarith [(mul_eq_zero.mp hj0).resolve_left hD.ne']
    obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
      (laplaceDiffDensity_zero_pos a hL hD hrs) hle hd1_eq0 (hu₁''_d a)
    obtain ⟨y, hy, _⟩ := exists_lt_left_of_deriv_eq_zero ha0 hu₁_d hd1_eq0 hf'' hf''_neg
    linarith [hu₁_nn y ⟨hy.1.le, hy.2.le⟩]
  have hd0_pos : 0 < u₁' 0 := by
    have hd0_nn := deriv_nonneg_at_left_min ha0 (hu₁_d 0) fun x hx ↦ by
      have hbc0' : u₁ 0 = 0 := hbc0
      rw [hbc0']; exact hu₁_nn x hx
    by_contra hle; push Not at hle
    have hd0_eq0 : u₁' 0 = 0 := le_antisymm hle hd0_nn
    obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
      (laplaceDiffDensity_zero_pos 0 hL hD hrs) (by change u₁ 0 = 0 at hbc0; exact hbc0.le)
      hd0_eq0 (hu₁''_d 0)
    obtain ⟨y, hy, _⟩ := exists_lt_right_of_deriv_eq_zero ha0 hu₁_d hd0_eq0 hf'' hf''_neg
    linarith [hu₁_nn y ⟨hy.1.le, hy.2.le⟩]
  have hdL_neg : u₂' L < 0 := by
    have hdL_np := deriv_nonpos_at_right_min haL (hu₂_d L) fun x hx ↦ by
      have hbcL' : u₂ L = 0 := hbcL
      rw [hbcL']; exact hu₂_nn x hx
    by_contra hge; push Not at hge
    have hdL_eq0 : u₂' L = 0 := le_antisymm hdL_np hge
    obtain ⟨f'', hf'', hf''_neg⟩ := ode_second_deriv_neg hD hs hr
      (laplaceDiffDensity_zero_pos L hL hD hrs) (by change u₂ L = 0 at hbcL; exact hbcL.le)
      hdL_eq0 (hu₂''_d L)
    obtain ⟨y, hy, _⟩ := exists_lt_left_of_deriv_eq_zero haL hu₂_d hdL_eq0 hf'' hf''_neg
    linarith [hu₂_nn y ⟨hy.1.le, hy.2.le⟩]
  exact ⟨hu₁_nn, hu₂_nn, hu₁_pos, hua_pos, hu₂_pos, hd0_pos, hdL_neg⟩

theorem laplaceUnitPR1_nonneg {h a L D₀ s r x : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) (hx : x ∈ Set.Icc 0 a) :
    0 ≤ laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).1 x hx

theorem laplaceUnitPR2_nonneg {h a L D₀ s r x : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) (hx : x ∈ Set.Icc a L) :
    0 ≤ laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).2.1 x hx

theorem laplaceUnitPR1_pos {h a L D₀ s r x : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) (hx : x ∈ Set.Ioo 0 a) :
    0 < laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).2.2.1 x hx

theorem laplaceUnitPR1_apex_pos {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    0 < laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) a :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).2.2.2.1

theorem laplaceUnitPR2_pos {h a L D₀ s r x : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) (hx : x ∈ Set.Ioo a L) :
    0 < laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).2.2.2.2.1 x hx

theorem laplaceUnitPR1Deriv_zero_pos {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    0 < laplacePR1Deriv h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) 0 :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).2.2.2.2.2.1

theorem laplaceUnitPR2Deriv_length_neg {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    laplacePR2Deriv h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) L < 0 :=
  (laplaceUnitPR_positivity_and_flux hh ha0 haL hD hr hs hden1 hden2).2.2.2.2.2.2

theorem laplaceUnitJump_pos {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    0 < laplaceUnitJump h a L D₀ s r := by
  rw [laplaceUnitJump_eq_deriv_jump hh ha0 haL hD hs]
  exact mul_pos hD (sub_pos.mpr
    ((laplaceUnitPR2Deriv_length_neg hh ha0 haL hD hr hs hden1 hden2).trans
      (laplaceUnitPR1Deriv_zero_pos hh ha0 haL hD hr hs hden1 hden2)))

end

end Papers.arxiv_2405_10698
