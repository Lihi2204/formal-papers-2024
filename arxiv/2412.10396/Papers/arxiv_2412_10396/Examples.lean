/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "3-Heisenberg-Robertson-Schrodinger Uncertainty Principle", arXiv:2412.10396 (v1),
   https://arxiv.org/abs/2412.10396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Papers.arxiv_2412_10396.MainTheorem

/-!
# Concrete 3-Product Spaces and 3-Self-Adjoint Operators

This module formalizes all four concrete examples of 3-product spaces and 3-self-adjoint
operators in Section 2 of `HEISENBERG.tex`:
* Example 2.2 (`\label{SE}`): real Lebesgue space `MeasureTheory.Lp ℝ 3 μ` with
  `⟪f, g, h⟫₃ = ∫ ω, f ω * g ω * h ω ∂μ`.
* Example 2.4: finite-dimensional `ℝⁿ` (`PiLp 3 (fun _ : Fin n ↦ ℝ)` and
  `EuclideanSpace ℝ (Fin n)`) with `⟪x, y, z⟫₃ = ∑ j, x j * y j * z j` and diagonal
  multiplication operators.
* Example 2.5: sequence space `ℓ³(ℕ)` (`MeasureTheory.lp (fun _ : ℕ ↦ ℝ) 3`) with
  `⟪x, y, z⟫₃ = ∑' n, x n * y n * z n` and bounded diagonal multiplication operators.
* Example 2.6: multiplication operators `f ↦ ϕ • f` on `MeasureTheory.Lp ℝ 3 μ` for
  `ϕ : MeasureTheory.Lp ℝ ⊤ μ`.

## Main declarations

* `Papers.«arxiv-2412.10396».lpThreeProductSpace`: `ThreeProductSpace` on `MeasureTheory.Lp ℝ 3 μ`
  (Example 2.2).
* `Papers.«arxiv-2412.10396».lpThreeMulOperator`: Bounded multiplication operator on
  `MeasureTheory.Lp ℝ 3 μ` by `ϕ : MeasureTheory.Lp ℝ ⊤ μ` and proof of 3-self-adjointness
  (Example 2.6).
* `Papers.«arxiv-2412.10396».piLpThreeProductSpace`: `ThreeProductSpace` on
  `PiLp 3 (fun _ : Fin n ↦ ℝ)` (Example 2.4).
* `Papers.«arxiv-2412.10396».finThreeDiagOperator`: Diagonal operator on
  `PiLp 3 (fun _ : Fin n ↦ ℝ)` and proof of 3-self-adjointness (Example 2.4).
* `Papers.«arxiv-2412.10396».seqLpThreeProductSpace`: `ThreeProductSpace` on
  `MeasureTheory.lp (fun _ : ℕ ↦ ℝ) 3` (Example 2.5).
* `Papers.«arxiv-2412.10396».seqLpThreeDiagOperator`: Bounded diagonal operator on
  `MeasureTheory.lp (fun _ : ℕ ↦ ℝ) 3` and proof of 3-self-adjointness (Example 2.5).
* `Papers.«arxiv-2412.10396».three_hrs_nonvacuous_witness`: Concrete non-degenerate witness showing
  all hypotheses of Theorem 2.7 hold jointly with strictly positive uncertainty product.

## Source correspondence

* `lpThreeProductSpace`: Example 2.2 (`\label{SE}`) in
  `HEISENBERG.tex` (arXiv:2412.10396v1).
* `piLpThreeProductSpace`, `finThreeDiagOperator`: Example 2.4 in
  `HEISENBERG.tex`.
* `seqLpThreeProductSpace`, `seqLpThreeDiagOperator`: Example 2.5 in
  `HEISENBERG.tex`.
* `lpThreeMulOperator`: Example 2.6 in `HEISENBERG.tex`.
-/

public section

namespace Papers.arxiv_2412_10396

open MeasureTheory ENNReal

local instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

section LebesgueL3

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma holderTriple_three_three : ENNReal.HolderTriple (3 : ℝ≥0∞) 3 (3 / 2) where
  inv_add_inv_eq_inv := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by norm_num) (by norm_num), inv_inv, ← two_mul]

private lemma holderTriple_threeHalves_three : ENNReal.HolderTriple ((3 : ℝ≥0∞) / 2) 3 1 where
  inv_add_inv_eq_inv := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by norm_num) (by norm_num), inv_inv, inv_one,
      ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private noncomputable def lpThreeProdL1 (f g h : Lp ℝ 3 μ) : Lp ℝ 1 μ :=
  let _ := holderTriple_three_three
  let _ := holderTriple_threeHalves_three
  (f • g) • h

private lemma coeFn_lpThreeProdL1 (f g h : Lp ℝ 3 μ) :
    (lpThreeProdL1 f g h : α → ℝ) =ᵐ[μ] fun ω ↦ f ω * g ω * h ω := by
  let _ := holderTriple_three_three
  let _ := holderTriple_threeHalves_three
  have h1 : ((f • g : Lp ℝ (3 / 2) μ) : α → ℝ) =ᵐ[μ] fun ω ↦ f ω * g ω :=
    Lp.coeFn_lpSMul f g
  have h2 : (((f • g) • h : Lp ℝ 1 μ) : α → ℝ) =ᵐ[μ]
      fun ω ↦ ((f • g : Lp ℝ (3 / 2) μ) ω) * h ω :=
    Lp.coeFn_lpSMul (f • g) h
  filter_upwards [h1, h2] with ω hω1 hω2
  simpa [lpThreeProdL1, hω1] using hω2

/-- Integrability of the pointwise product `ω ↦ f ω * g ω * h ω` for `f, g, h ∈ L³(μ)`. -/
theorem integrable_mul_three_of_mem_Lp (f g h : Lp ℝ 3 μ) :
    Integrable (fun ω ↦ f ω * g ω * h ω) μ :=
  memLp_one_iff_integrable.mp
    ((Lp.memLp (lpThreeProdL1 f g h)).ae_eq (coeFn_lpThreeProdL1 f g h))

/-- Generalized Hölder bound `|∫ ω, f ω * g ω * h ω ∂μ| ≤ ‖f‖ * ‖g‖ * ‖h‖` on `L³(μ)`. -/
theorem abs_integral_mul_three_le (f g h : Lp ℝ 3 μ) :
    |∫ ω, f ω * g ω * h ω ∂μ| ≤ ‖f‖ * ‖g‖ * ‖h‖ := by
  let _ := holderTriple_three_three
  let _ := holderTriple_threeHalves_three
  have heq : ∫ ω, f ω * g ω * h ω ∂μ = ∫ ω, (lpThreeProdL1 f g h) ω ∂μ :=
    integral_congr_ae (coeFn_lpThreeProdL1 f g h).symm
  have h1 : ‖∫ ω, (lpThreeProdL1 f g h) ω ∂μ‖ ≤ ‖lpThreeProdL1 f g h‖ := by
    calc
      ‖∫ ω, (lpThreeProdL1 f g h) ω ∂μ‖ ≤ ∫ ω, ‖(lpThreeProdL1 f g h) ω‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ = ‖lpThreeProdL1 f g h‖ := (L1.norm_eq_integral_norm _).symm
  have h2 : ‖lpThreeProdL1 f g h‖ ≤ ‖f‖ * ‖g‖ * ‖h‖ := by
    calc
      ‖(f • g) • h‖ ≤ ‖f • g‖ * ‖h‖ := Lp.norm_smul_le (f • g) h
      _ ≤ (‖f‖ * ‖g‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (Lp.norm_smul_le f g) (norm_nonneg h)
  rw [heq, ← Real.norm_eq_abs]
  exact h1.trans h2

/-- Example 2.2 (`\label{SE}`): The real Lebesgue space `MeasureTheory.Lp ℝ 3 μ` equipped with the
3-product `⟪f, g, h⟫₃ = ∫ ω, f ω * g ω * h ω ∂μ` is a `ThreeProductSpace`. -/
@[instance_reducible]
noncomputable def lpThreeProductSpace (μ : Measure α) : ThreeProductSpace (Lp ℝ 3 μ) where
  threeInner f g h := ∫ ω, f ω * g ω * h ω ∂μ
  threeInner_swap_left f g h := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    ring
  threeInner_swap_right f g h := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    ring
  threeInner_smul_left c f g h := by
    have hsmul : ∫ ω, ((c • f : Lp ℝ 3 μ) ω) * g ω * h ω ∂μ =
        ∫ ω, c * (f ω * g ω * h ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with ω hω
      simp [hω, mul_assoc]
    rw [hsmul, integral_const_mul]
  threeInner_add_left f₁ f₂ g h := by
    have hadd : ∫ ω, ((f₁ + f₂ : Lp ℝ 3 μ) ω) * g ω * h ω ∂μ =
        ∫ ω, (f₁ ω * g ω * h ω + f₂ ω * g ω * h ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f₁ f₂] with ω hω
      rw [hω, Pi.add_apply, add_mul, add_mul]
    rw [hadd, integral_add (integrable_mul_three_of_mem_Lp f₁ g h)
      (integrable_mul_three_of_mem_Lp f₂ g h)]
  abs_threeInner_le := abs_integral_mul_three_le

/-- Example 2.6: Pointwise multiplication by `ϕ : MeasureTheory.Lp ℝ ⊤ μ` as a bounded linear
operator on `MeasureTheory.Lp ℝ 3 μ`. -/
noncomputable def lpThreeMulOperator (ϕ : Lp ℝ ⊤ μ) : Lp ℝ 3 μ →L[ℝ] Lp ℝ 3 μ :=
  let _ : ENNReal.HolderTriple ⊤ 3 3 := ⟨by simp⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ (ϕ • f : Lp ℝ 3 μ)
      map_add' := fun f₁ f₂ ↦ Lp.add_smul (r := 3) ϕ f₁ f₂
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 3) ϕ (c • f), Lp.coeFn_smul c f,
          Lp.coeFn_smul c (ϕ • f : Lp ℝ 3 μ),
          Lp.coeFn_lpSMul (r := 3) ϕ f] with ω h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3]
        simp only [Pi.smul_apply', Pi.smul_apply, h2, h4, smul_eq_mul]
        ring }
    ‖ϕ‖
    fun f ↦ Lp.norm_smul_le (r := 3) ϕ f

/-- Example 2.6: For every `ϕ : MeasureTheory.Lp ℝ ⊤ μ`, the multiplication operator
`lpThreeMulOperator ϕ` is 3-self-adjoint on `lpThreeProductSpace μ`. -/
theorem isThreeSelfAdjoint_lpThreeMulOperator (ϕ : Lp ℝ ⊤ μ) :
    @IsThreeSelfAdjoint _ _ _ (lpThreeProductSpace μ)
      ((lpThreeMulOperator ϕ).toLinearMap.toPMap ⊤) := by
  let _ := lpThreeProductSpace μ
  let _ : ENNReal.HolderTriple ⊤ 3 3 := ⟨by simp⟩
  refine isThreeSelfAdjoint_toPMap_top fun f g h ↦ ?_
  change ∫ ω, ((ϕ • f : Lp ℝ 3 μ) ω) * g ω * h ω ∂μ =
    ∫ ω, f ω * ((ϕ • g : Lp ℝ 3 μ) ω) * h ω ∂μ
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 3) ϕ f, Lp.coeFn_lpSMul (r := 3) ϕ g] with ω hf hg
  simp only [Pi.smul_apply', smul_eq_mul] at hf hg
  rw [hf, hg]
  ring

end LebesgueL3

section FiniteDimRn

private lemma fin_three_prod_le_piLp3 {n : ℕ} (x y z : PiLp 3 (fun _ : Fin n ↦ ℝ)) :
    |∑ j : Fin n, x j * y j * z j| ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
  have hp : (3 : ℝ) ≠ 0 := by norm_num
  have hp3 : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  have hnorm_x : ‖x‖ ^ (3 : ℝ) = ∑ j : Fin n, |x j| ^ (3 : ℝ) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    simp only [hp3, Real.norm_eq_abs, one_div]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), inv_mul_cancel₀ hp,
      Real.rpow_one]
  have hnorm_y : ‖y‖ ^ (3 : ℝ) = ∑ j : Fin n, |y j| ^ (3 : ℝ) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    simp only [hp3, Real.norm_eq_abs, one_div]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), inv_mul_cancel₀ hp,
      Real.rpow_one]
  have hnorm_z : ‖z‖ ^ (3 : ℝ) = ∑ j : Fin n, |z j| ^ (3 : ℝ) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    simp only [hp3, Real.norm_eq_abs, one_div]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), inv_mul_cancel₀ hp,
      Real.rpow_one]
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0, Real.zero_rpow hp] at hnorm_x
    have hxj : ∀ j, x j = 0 := fun j ↦ by
      have h0 : |x j| ^ (3 : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hnorm_x.symm j
          (Finset.mem_univ j)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp).mp h0)
    simp only [hxj, zero_mul, Finset.sum_const_zero, abs_zero, hx0, le_rfl]
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0, Real.zero_rpow hp] at hnorm_y
    have hyj : ∀ j, y j = 0 := fun j ↦ by
      have h0 : |y j| ^ (3 : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hnorm_y.symm j
          (Finset.mem_univ j)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp).mp h0)
    simp only [hyj, mul_zero, zero_mul, Finset.sum_const_zero, abs_zero, hy0, le_rfl]
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0, Real.zero_rpow hp] at hnorm_z
    have hzj : ∀ j, z j = 0 := fun j ↦ by
      have h0 : |z j| ^ (3 : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hnorm_z.symm j
          (Finset.mem_univ j)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp).mp h0)
    simp only [hzj, mul_zero, Finset.sum_const_zero, abs_zero, hz0, le_rfl]
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
  have hterm : ∀ j : Fin n,
      |x j * y j * z j| / (‖x‖ * ‖y‖ * ‖z‖) ≤
        ((|x j| / ‖x‖) ^ 3 + (|y j| / ‖y‖) ^ 3 + (|z j| / ‖z‖) ^ 3) / 3 := by
    intro j
    set u := |x j| / ‖x‖
    set v := |y j| / ‖y‖
    set w := |z j| / ‖z‖
    have hu : 0 ≤ u := by positivity
    have hv : 0 ≤ v := by positivity
    have hw : 0 ≤ w := by positivity
    have huvw : |x j * y j * z j| / (‖x‖ * ‖y‖ * ‖z‖) = u * v * w := by
      simp only [u, v, w, abs_mul]
      ring
    rw [huvw]
    have h1 : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by positivity
    have h2 : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
    linarith
  have hsum_le : (∑ j : Fin n, |x j * y j * z j|) / (‖x‖ * ‖y‖ * ‖z‖) ≤ 1 := by
    rw [Finset.sum_div]
    calc
      ∑ j : Fin n, |x j * y j * z j| / (‖x‖ * ‖y‖ * ‖z‖)
        ≤ ∑ j : Fin n, ((|x j| / ‖x‖) ^ 3 + (|y j| / ‖y‖) ^ 3 + (|z j| / ‖z‖) ^ 3) / 3 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((∑ j : Fin n, |x j| ^ 3) / ‖x‖ ^ 3 +
            (∑ j : Fin n, |y j| ^ 3) / ‖y‖ ^ 3 +
            (∑ j : Fin n, |z j| ^ 3) / ‖z‖ ^ 3) / 3 := by
          simp only [Finset.sum_div, div_pow]
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 1 := by
          have hr3 : ∀ t : ℝ, t ^ (3 : ℝ) = t ^ (3 : ℕ) := fun _ ↦ Real.rpow_natCast _ 3
          have hrx : ∑ j : Fin n, |x j| ^ 3 = ‖x‖ ^ 3 := by
            have := hnorm_x.symm
            simp only [hr3] at this
            exact this
          have hry : ∑ j : Fin n, |y j| ^ 3 = ‖y‖ ^ 3 := by
            have := hnorm_y.symm
            simp only [hr3] at this
            exact this
          have hrz : ∑ j : Fin n, |z j| ^ 3 = ‖z‖ ^ 3 := by
            have := hnorm_z.symm
            simp only [hr3] at this
            exact this
          rw [hrx, hry, hrz, div_self (pow_ne_zero 3 hx0), div_self (pow_ne_zero 3 hy0),
            div_self (pow_ne_zero 3 hz0)]
          norm_num
  have hnorm_prod_pos : 0 < ‖x‖ * ‖y‖ * ‖z‖ := by positivity
  calc
    |∑ j : Fin n, x j * y j * z j| ≤ ∑ j : Fin n, |x j * y j * z j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ‖x‖ * ‖y‖ * ‖z‖ := (div_le_one hnorm_prod_pos).mp hsum_le

/-- Example 2.4: Finite-dimensional `ℝⁿ` modeled as `PiLp 3 (fun _ : Fin n ↦ ℝ)` equipped with
the 3-product `⟪x, y, z⟫₃ = ∑ j : Fin n, x j * y j * z j` is a `ThreeProductSpace`. -/
@[instance_reducible]
def piLpThreeProductSpace (n : ℕ) : ThreeProductSpace (PiLp 3 (fun _ : Fin n ↦ ℝ)) where
  threeInner x y z := ∑ j : Fin n, x j * y j * z j
  threeInner_swap_left x y z := Finset.sum_congr rfl fun j _ ↦ by ring
  threeInner_swap_right x y z := Finset.sum_congr rfl fun j _ ↦ by ring
  threeInner_smul_left c x y z := by
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  threeInner_add_left x w y z := by
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  abs_threeInner_le := fin_three_prod_le_piLp3

/-- Example 2.4: Diagonal multiplication operator `(x_j)_{j=1}^n ↦ (a_j x_j)_{j=1}^n` on
`PiLp 3 (fun _ : Fin n ↦ ℝ)`. -/
def finThreeDiagOperator {n : ℕ} (a : Fin n → ℝ) :
    PiLp 3 (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] PiLp 3 (fun _ : Fin n ↦ ℝ) where
  toFun x := WithLp.toLp 3 fun j ↦ a j * x j
  map_add' x y := by
    ext j
    change a j * (x j + y j) = a j * x j + a j * y j
    ring
  map_smul' c x := by
    ext j
    change a j * (c * x j) = c * (a j * x j)
    ring

/-- Example 2.4: Every diagonal multiplication operator `finThreeDiagOperator a` is
3-self-adjoint on `piLpThreeProductSpace n`. -/
theorem isThreeSelfAdjoint_finThreeDiagOperator {n : ℕ} (a : Fin n → ℝ) :
    @IsThreeSelfAdjoint _ _ _ (piLpThreeProductSpace n)
      ((finThreeDiagOperator a).toPMap ⊤) := by
  let _ := piLpThreeProductSpace n
  refine isThreeSelfAdjoint_toPMap_top fun x y z ↦ ?_
  change ∑ j : Fin n, (a j * x j) * y j * z j = ∑ j : Fin n, x j * (a j * y j) * z j
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end FiniteDimRn

section SequenceSpaceL3

private lemma seq_three_prod_summable_and_bound (x y z : lp (fun _ : ℕ ↦ ℝ) 3) :
    Summable (fun n : ℕ ↦ x n * y n * z n) ∧
      |∑' n : ℕ, x n * y n * z n| ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
  have hp : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  have hp_pos : 0 < (3 : ℝ≥0∞).toReal := by norm_num
  have hsum_x : Summable (fun n : ℕ ↦ |x n| ^ (3 : ℝ)) := by
    simpa [hp, Real.norm_eq_abs] using (lp.memℓp x).summable hp_pos
  have hsum_y : Summable (fun n : ℕ ↦ |y n| ^ (3 : ℝ)) := by
    simpa [hp, Real.norm_eq_abs] using (lp.memℓp y).summable hp_pos
  have hsum_z : Summable (fun n : ℕ ↦ |z n| ^ (3 : ℝ)) := by
    simpa [hp, Real.norm_eq_abs] using (lp.memℓp z).summable hp_pos
  have hpoint : ∀ n : ℕ,
      ‖x n * y n * z n‖ ≤ (|x n| ^ (3 : ℝ) + |y n| ^ (3 : ℝ) + |z n| ^ (3 : ℝ)) / 3 := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    set u := |x n|
    set v := |y n|
    set w := |z n|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    have hw : 0 ≤ w := abs_nonneg _
    have hr3 : ∀ t : ℝ, t ^ (3 : ℝ) = t ^ (3 : ℕ) := fun _ ↦ Real.rpow_natCast _ 3
    rw [hr3 u, hr3 v, hr3 w]
    have h1 : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by positivity
    have h2 : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
    linarith
  have hdom : Summable (fun n : ℕ ↦ (|x n| ^ (3 : ℝ) + |y n| ^ (3 : ℝ) + |z n| ^ (3 : ℝ)) / 3) :=
    ((hsum_x.add hsum_y).add hsum_z).div_const 3
  have hsummable : Summable (fun n : ℕ ↦ x n * y n * z n) :=
    Summable.of_norm_bounded hdom hpoint
  refine ⟨hsummable, ?_⟩
  by_cases hx0 : ‖x‖ = 0
  · simp [norm_eq_zero.mp hx0]
  by_cases hy0 : ‖y‖ = 0
  · simp [norm_eq_zero.mp hy0]
  by_cases hz0 : ‖z‖ = 0
  · simp [norm_eq_zero.mp hz0]
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
  have hscaled_point : ∀ n : ℕ,
      ‖(‖x‖⁻¹ • x) n * (‖y‖⁻¹ • y) n * (‖z‖⁻¹ • z) n‖ ≤
        (|(‖x‖⁻¹ • x) n| ^ (3 : ℝ) + |(‖y‖⁻¹ • y) n| ^ (3 : ℝ) +
          |(‖z‖⁻¹ • z) n| ^ (3 : ℝ)) / 3 := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    set u := |(‖x‖⁻¹ • x) n|
    set v := |(‖y‖⁻¹ • y) n|
    set w := |(‖z‖⁻¹ • z) n|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    have hw : 0 ≤ w := abs_nonneg _
    have hr3 : ∀ t : ℝ, t ^ (3 : ℝ) = t ^ (3 : ℕ) := fun _ ↦ Real.rpow_natCast _ 3
    rw [hr3 u, hr3 v, hr3 w]
    have h1 : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by positivity
    have h2 : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
    linarith
  have sx : Summable (fun n : ℕ ↦ |(‖x‖⁻¹ • x) n| ^ (3 : ℝ)) := by
    simpa [hp, Real.norm_eq_abs] using (lp.memℓp (‖x‖⁻¹ • x)).summable hp_pos
  have sy : Summable (fun n : ℕ ↦ |(‖y‖⁻¹ • y) n| ^ (3 : ℝ)) := by
    simpa [hp, Real.norm_eq_abs] using (lp.memℓp (‖y‖⁻¹ • y)).summable hp_pos
  have sz : Summable (fun n : ℕ ↦ |(‖z‖⁻¹ • z) n| ^ (3 : ℝ)) := by
    simpa [hp, Real.norm_eq_abs] using (lp.memℓp (‖z‖⁻¹ • z)).summable hp_pos
  have hscaled_dom : Summable (fun n : ℕ ↦
      (|(‖x‖⁻¹ • x) n| ^ (3 : ℝ) + |(‖y‖⁻¹ • y) n| ^ (3 : ℝ) +
        |(‖z‖⁻¹ • z) n| ^ (3 : ℝ)) / 3) :=
    ((sx.add sy).add sz).div_const 3
  have hscaled_le :
      ‖∑' n : ℕ, (‖x‖⁻¹ • x) n * (‖y‖⁻¹ • y) n * (‖z‖⁻¹ • z) n‖ ≤ 1 := by
    calc
      ‖∑' n : ℕ, (‖x‖⁻¹ • x) n * (‖y‖⁻¹ • y) n * (‖z‖⁻¹ • z) n‖
        ≤ ∑' n : ℕ, ‖(‖x‖⁻¹ • x) n * (‖y‖⁻¹ • y) n * (‖z‖⁻¹ • z) n‖ :=
          norm_tsum_le_tsum_norm (Summable.of_norm_bounded hscaled_dom hscaled_point).norm
      _ ≤ ∑' n : ℕ, (|(‖x‖⁻¹ • x) n| ^ (3 : ℝ) + |(‖y‖⁻¹ • y) n| ^ (3 : ℝ) +
            |(‖z‖⁻¹ • z) n| ^ (3 : ℝ)) / 3 :=
          Summable.tsum_le_tsum hscaled_point
            (Summable.of_norm_bounded hscaled_dom hscaled_point).norm hscaled_dom
      _ = ((∑' n : ℕ, |(‖x‖⁻¹ • x) n| ^ (3 : ℝ)) +
            (∑' n : ℕ, |(‖y‖⁻¹ • y) n| ^ (3 : ℝ)) +
            (∑' n : ℕ, |(‖z‖⁻¹ • z) n| ^ (3 : ℝ))) / 3 := by
          rw [tsum_div_const, (sx.add sy).tsum_add sz, sx.tsum_add sy]
      _ = 1 := by
          have nx : ∑' n : ℕ, |(‖x‖⁻¹ • x) n| ^ (3 : ℝ) = 1 := by
            have := lp.norm_rpow_eq_tsum hp_pos (‖x‖⁻¹ • x)
            simp only [hp, Real.norm_eq_abs, norm_smul, abs_inv, abs_of_pos hx_pos,
              inv_mul_cancel₀ hx0, Real.one_rpow] at this
            exact this.symm
          have ny : ∑' n : ℕ, |(‖y‖⁻¹ • y) n| ^ (3 : ℝ) = 1 := by
            have := lp.norm_rpow_eq_tsum hp_pos (‖y‖⁻¹ • y)
            simp only [hp, Real.norm_eq_abs, norm_smul, abs_inv, abs_of_pos hy_pos,
              inv_mul_cancel₀ hy0, Real.one_rpow] at this
            exact this.symm
          have nz : ∑' n : ℕ, |(‖z‖⁻¹ • z) n| ^ (3 : ℝ) = 1 := by
            have := lp.norm_rpow_eq_tsum hp_pos (‖z‖⁻¹ • z)
            simp only [hp, Real.norm_eq_abs, norm_smul, abs_inv, abs_of_pos hz_pos,
              inv_mul_cancel₀ hz0, Real.one_rpow] at this
            exact this.symm
          rw [nx, ny, nz]
          norm_num
  have hfactor :
      ∑' n : ℕ, (‖x‖⁻¹ • x) n * (‖y‖⁻¹ • y) n * (‖z‖⁻¹ • z) n =
        (‖x‖ * ‖y‖ * ‖z‖)⁻¹ * ∑' n : ℕ, x n * y n * z n := by
    have hpt : (fun n : ℕ ↦ (‖x‖⁻¹ • x) n * (‖y‖⁻¹ • y) n * (‖z‖⁻¹ • z) n) =
        fun n : ℕ ↦ (‖x‖ * ‖y‖ * ‖z‖)⁻¹ * (x n * y n * z n) := by
      ext n
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev]
      ring
    rw [hpt, tsum_mul_left]
  rw [hfactor, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity)] at hscaled_le
  exact (inv_mul_le_one₀ (by positivity)).mp hscaled_le

/-- Example 2.5: The real sequence space `ℓ³(ℕ)` (`MeasureTheory.lp (fun _ : ℕ ↦ ℝ) 3`) equipped
with the 3-product `⟪x, y, z⟫₃ = ∑' n : ℕ, x n * y n * z n` is a `ThreeProductSpace`. -/
@[instance_reducible]
noncomputable def seqLpThreeProductSpace :
    ThreeProductSpace (lp (fun _ : ℕ ↦ ℝ) 3) where
  threeInner x y z := ∑' n : ℕ, x n * y n * z n
  threeInner_swap_left x y z := tsum_congr fun n ↦ by ring
  threeInner_swap_right x y z := tsum_congr fun n ↦ by ring
  threeInner_smul_left c x y z := by
    have hpt : (fun n : ℕ ↦ (c • x) n * y n * z n) = fun n : ℕ ↦ c * (x n * y n * z n) := by
      ext n
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpt, tsum_mul_left]
  threeInner_add_left x w y z := by
    have hpt : (fun n : ℕ ↦ (x + w) n * y n * z n) =
        fun n : ℕ ↦ x n * y n * z n + w n * y n * z n := by
      ext n
      simp only [lp.coeFn_add, Pi.add_apply, add_mul]
    rw [hpt, (seq_three_prod_summable_and_bound x y z).1.tsum_add
      (seq_three_prod_summable_and_bound w y z).1]
  abs_threeInner_le x y z := (seq_three_prod_summable_and_bound x y z).2

/-- Example 2.5: Bounded diagonal multiplication operator `{x_n}_{n=1}^∞ ↦ {a_n x_n}_{n=1}^∞` on
`MeasureTheory.lp (fun _ : ℕ ↦ ℝ) 3` for a bounded real sequence `a : ℕ → ℝ`. -/
noncomputable def seqLpThreeDiagOperator (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, |a n| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 3 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 3 :=
  have hmem : ∀ x : lp (fun _ : ℕ ↦ ℝ) 3, Memℓp (fun n : ℕ ↦ a n * x n) 3 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    have hdom : Summable (fun n : ℕ ↦ C ^ (3 : ℝ) * ‖x n‖ ^ (3 : ℝ)) :=
      ((lp.memℓp x).summable (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    rw [norm_mul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (ha n) (by norm_num))
      (by positivity)
  LinearMap.mkContinuous
    { toFun := fun x ↦ (⟨fun n ↦ a n * x n, hmem x⟩ : lp (fun _ : ℕ ↦ ℝ) 3)
      map_add' := fun x y ↦ by
        ext n
        change a n * (x n + y n) = a n * x n + a n * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change a n * (c * x n) = c * (a n * x n)
        ring }
    C
    fun x ↦ by
      have hp : 0 < (3 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg x)) hp,
        Real.mul_rpow hC (norm_nonneg x), lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp,
        ← tsum_mul_left]
      have hdom : Summable (fun n : ℕ ↦ C ^ (3 : ℝ≥0∞).toReal * ‖x n‖ ^ (3 : ℝ≥0∞).toReal) :=
        ((lp.memℓp x).summable hp).mul_left _
      refine Summable.tsum_le_tsum (fun n ↦ ?_) ((hmem x).summable hp) hdom
      change ‖a n * x n‖ ^ (3 : ℝ≥0∞).toReal ≤ C ^ (3 : ℝ≥0∞).toReal * ‖x n‖ ^ (3 : ℝ≥0∞).toReal
      rw [norm_mul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (ha n) hp.le)
        (by positivity)

/-- Example 2.5: Every bounded diagonal multiplication operator `seqLpThreeDiagOperator` is
3-self-adjoint on `seqLpThreeProductSpace`. -/
theorem isThreeSelfAdjoint_seqLpThreeDiagOperator (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, |a n| ≤ C) :
    @IsThreeSelfAdjoint _ _ _ seqLpThreeProductSpace
      ((seqLpThreeDiagOperator a hC ha).toLinearMap.toPMap ⊤) := by
  let _ := seqLpThreeProductSpace
  refine isThreeSelfAdjoint_toPMap_top fun x y z ↦ ?_
  change ∑' n : ℕ, (a n * x n) * y n * z n = ∑' n : ℕ, x n * (a n * y n) * z n
  exact tsum_congr fun n ↦ by ring

end SequenceSpaceL3

section NonVacuityWitness

/-- Concrete non-vacuous witness on `ℝ³` (`PiLp 3 (fun _ : Fin 3 ↦ ℝ)`) satisfying all hypotheses
of Theorem 2.7 (`three_heisenberg_robertson_schrodinger`) with strictly positive uncertainty
product and strictly positive lower bound. -/
theorem three_hrs_nonvacuous_witness :
    let inst := piLpThreeProductSpace 3
    let A := (finThreeDiagOperator ![1, 0, -1]).toPMap ⊤
    let B := (finThreeDiagOperator ![0, 1, -1]).toPMap ⊤
    let C := (finThreeDiagOperator ![1, 2, 0]).toPMap ⊤
    let x : PiLp 3 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 3 ![(2 : ℝ) ^ (-(1 / 3 : ℝ)),
      (2 : ℝ) ^ (-(1 / 3 : ℝ)), 0]
    @IsThreeSelfAdjoint _ _ _ inst A ∧
      @IsThreeSelfAdjoint _ _ _ inst B ∧
      @IsThreeSelfAdjoint _ _ _ inst C ∧
      TripleOperatorDomain A B C x ∧
      @threeInner _ _ _ inst x x x = 1 ∧
      0 < @threeUncertainty _ _ _ inst A x trivial *
        @threeUncertainty _ _ _ inst B x trivial *
        @threeUncertainty _ _ _ inst C x trivial := by
  let _ := piLpThreeProductSpace 3
  set A := (finThreeDiagOperator ![1, 0, -1]).toPMap ⊤
  set B := (finThreeDiagOperator ![0, 1, -1]).toPMap ⊤
  set C := (finThreeDiagOperator ![1, 2, 0]).toPMap ⊤
  set r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  set x : PiLp 3 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 3 ![r, r, 0]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr3 : r ^ 3 = 1 / 2 := by
    have : r ^ (3 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hnat : r ^ (3 : ℕ) = r ^ (3 : ℝ) := (Real.rpow_natCast r 3).symm
    rw [hnat, this]
    norm_num
  have hx1 : threeInner x x x = 1 := by
    change ∑ j : Fin 3, x j * x j * x j = 1
    simp only [Fin.sum_univ_three]
    change r * r * r + r * r * r + 0 * 0 * 0 = 1
    have : r * r * r + r * r * r + 0 * 0 * 0 = 2 * r ^ 3 := by ring
    rw [this, hr3]
    norm_num
  refine ⟨isThreeSelfAdjoint_finThreeDiagOperator _, isThreeSelfAdjoint_finThreeDiagOperator _,
    isThreeSelfAdjoint_finThreeDiagOperator _, tripleOperatorDomain_toPMap_top _ _ _ x, hx1, ?_⟩
  have hdA : threeUncertainty A x trivial ≠ 0 := by
    intro h0
    have h0_norm : ‖A ⟨x, trivial⟩ - threeInner (A ⟨x, trivial⟩) x x • x‖ = 0 := h0
    have h0_vec : A ⟨x, trivial⟩ - threeInner (A ⟨x, trivial⟩) x x • x = 0 :=
      (norm_eq_zero (a := A ⟨x, trivial⟩ - threeInner (A ⟨x, trivial⟩) x x • x)).mp h0_norm
    have h0' := congr_fun (congr_arg WithLp.ofLp h0_vec) 0
    have h1' := congr_fun (congr_arg WithLp.ofLp h0_vec) 1
    dsimp only [A, x] at h0' h1'
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h0' h1'
    set cA := threeInner ((finThreeDiagOperator ![1, 0, -1]).toPMap ⊤ ⟨WithLp.toLp 3 ![r, r, 0],
      trivial⟩) (WithLp.toLp 3 ![r, r, 0]) (WithLp.toLp 3 ![r, r, 0])
    have h0'' : 1 * r - cA * r = 0 := h0'
    have h1'' : 0 * r - cA * r = 0 := h1'
    have hdiff : r = 0 := by linarith
    exact hr_pos.ne' hdiff
  have hdB : threeUncertainty B x trivial ≠ 0 := by
    intro h0
    have h0_norm : ‖B ⟨x, trivial⟩ - threeInner (B ⟨x, trivial⟩) x x • x‖ = 0 := h0
    have h0_vec : B ⟨x, trivial⟩ - threeInner (B ⟨x, trivial⟩) x x • x = 0 :=
      (norm_eq_zero (a := B ⟨x, trivial⟩ - threeInner (B ⟨x, trivial⟩) x x • x)).mp h0_norm
    have h0' := congr_fun (congr_arg WithLp.ofLp h0_vec) 0
    have h1' := congr_fun (congr_arg WithLp.ofLp h0_vec) 1
    dsimp only [B, x] at h0' h1'
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h0' h1'
    set cB := threeInner ((finThreeDiagOperator ![0, 1, -1]).toPMap ⊤ ⟨WithLp.toLp 3 ![r, r, 0],
      trivial⟩) (WithLp.toLp 3 ![r, r, 0]) (WithLp.toLp 3 ![r, r, 0])
    have h0'' : 0 * r - cB * r = 0 := h0'
    have h1'' : 1 * r - cB * r = 0 := h1'
    have hdiff : r = 0 := by linarith
    exact hr_pos.ne' hdiff
  have hdC : threeUncertainty C x trivial ≠ 0 := by
    intro h0
    have h0_norm : ‖C ⟨x, trivial⟩ - threeInner (C ⟨x, trivial⟩) x x • x‖ = 0 := h0
    have h0_vec : C ⟨x, trivial⟩ - threeInner (C ⟨x, trivial⟩) x x • x = 0 :=
      (norm_eq_zero (a := C ⟨x, trivial⟩ - threeInner (C ⟨x, trivial⟩) x x • x)).mp h0_norm
    have h0' := congr_fun (congr_arg WithLp.ofLp h0_vec) 0
    have h1' := congr_fun (congr_arg WithLp.ofLp h0_vec) 1
    dsimp only [C, x] at h0' h1'
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h0' h1'
    set cC := threeInner ((finThreeDiagOperator ![1, 2, 0]).toPMap ⊤ ⟨WithLp.toLp 3 ![r, r, 0],
      trivial⟩) (WithLp.toLp 3 ![r, r, 0]) (WithLp.toLp 3 ![r, r, 0])
    have h0'' : 1 * r - cC * r = 0 := h0'
    have h1'' : 2 * r - cC * r = 0 := h1'
    have hdiff : r = 0 := by linarith
    exact hr_pos.ne' hdiff
  have hpA := lt_of_le_of_ne (threeUncertainty_nonneg A x trivial) (Ne.symm hdA)
  have hpB := lt_of_le_of_ne (threeUncertainty_nonneg B x trivial) (Ne.symm hdB)
  have hpC := lt_of_le_of_ne (threeUncertainty_nonneg C x trivial) (Ne.symm hdC)
  exact mul_pos (mul_pos hpA hpB) hpC

end NonVacuityWitness

end Papers.arxiv_2412_10396
