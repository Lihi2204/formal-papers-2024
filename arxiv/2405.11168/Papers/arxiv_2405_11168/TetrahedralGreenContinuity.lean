module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2405_11168.StrainAlgorithms

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity and Regularity of the Collapsed Tetrahedral Strain Green Operator

Formalization of the Appendix B (`sec:appendixB`, lines 1492–1494) regularity and continuity
properties of the collapsed tetrahedral strain Green tensor from Finel (`arXiv:2405.11168`):

1. **Collapsed tetrahedral strain Green operator (`tetCollapsedStrainGreen`)**:
   $\Re(G^d + G^{nd})$, symmetries, `(2πℤ)³`-periodicity (`tetSymbol_add_two_pi_int`,
   `tetInvGreen_add_two_pi_int`, `tetGreen_add_two_pi_int`,
   `tetCollapsedStrainGreen_add_two_pi_int`), closed-form imaginary-part formula
   (`tetCollapsedStrainGreen_eq_im`), and collapsed polarization step
   (`collapsed_strainPolStep_eq`, `collapsed_strainPolStep_ofReal_eq`).
2. **Uniform acoustic coercivity and `tetGreen` bound**:
   compactness of `Metric.sphere 0 1 ×ˢ Metric.sphere 0 1` yields a uniform coercivity constant
   `α > 0` (`exists_pos_acousticTensor_coercive`) and the entrywise bound
   `|tetGreen lam0 q j k| ≤ (2 * α * ∑ i, (tetSymbol q i).re ^ 2)⁻¹`
   (`abs_tetGreen_le_of_coercive`).
3. **Continuity away from `(2πℤ)³` and at `(π, π, π)`**:
   continuity of `tetSymbol`, `tetInvGreen`, and away from `{tetSymbol = 0}` of `tetGreen`,
   `tetStrainGreenD`, `tetStrainGreenND`, and `tetCollapsedStrainGreen`; quadratic
   $O(\|\underline{q} - (\pi, \pi, \pi)\|^2)$ decay and continuity at $(\pi, \pi, \pi)$
   (`abs_tetCollapsedStrainGreen_le_sq_near_pi`, `continuousAt_tetCollapsedStrainGreen_pi`);
   continuity everywhere off `(2πℤ)³` (`continuousAt_tetCollapsedStrainGreen_of_not_sin_eq_zero`)
   and on `(0, 2π)³` (`continuousOn_tetCollapsedStrainGreen_openCube`), instantiated on isotropic
   elasticity (`Elasticity.isotropicElasticity K G` for `0 < K`, `0 < G`).

## Source correspondence

* `main.tex` (`arXiv:2405.11168`), Section `\ref{sec:appendixB}`,
  lines 1492–1494.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_11168

open Matrix
open scoped BigOperators

/-! ### 1. Collapsed Strain Green Tensor, Symmetries, and `(2πℤ)³`-Periodicity -/

section CollapsedStrainGreen

theorem tetSymbol_pi : tetSymbol (fun _ : Fin 3 ↦ Real.pi) = 0 := by
  rw [tetSymbol_eq_zero_iff]
  right
  intro i
  rw [Real.cos_pi_div_two]

theorem tetInvGreen_pi (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetInvGreen lam0 (fun _ ↦ Real.pi) = 0 := by
  simp [tetInvGreen_def, tetSymbol_pi, show (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 from rfl]

theorem tetGreen_pi (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetGreen lam0 (fun _ ↦ Real.pi) = 0 := by
  simp [tetGreen_def, tetSymbol_pi]

theorem tetStrainGreenD_pi (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetStrainGreenD lam0 (fun _ ↦ Real.pi) = 0 := by
  funext i j k l
  simp [tetSymbol_pi]

theorem tetStrainGreenND_pi (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetStrainGreenND lam0 (fun _ ↦ Real.pi) = 0 := by
  funext i j k l
  simp [tetSymbol_pi]

/-- Collapsed tetrahedral strain Green operator
$\Re(G^d_{ijkl}(\underline{q}) + G^{nd}_{ijkl}(\underline{q}))$ (`main.tex` lines 1492–1494). -/
noncomputable def tetCollapsedStrainGreen (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (i j k l : Fin 3) : ℝ :=
  (tetStrainGreenD lam0 q i j k l + tetStrainGreenND lam0 q i j k l).re

theorem tetCollapsedStrainGreen_def (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) :
    tetCollapsedStrainGreen lam0 q = fun i j k l ↦
      (tetStrainGreenD lam0 q i j k l + tetStrainGreenND lam0 q i j k l).re := by
  rfl

@[simp, grind =]
theorem tetCollapsedStrainGreen_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetCollapsedStrainGreen lam0 q i j k l =
      (tetStrainGreenD lam0 q i j k l + tetStrainGreenND lam0 q i j k l).re := by
  rfl

@[simp]
theorem tetCollapsedStrainGreen_zero (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetCollapsedStrainGreen lam0 0 = 0 := by
  funext i j k l
  simp

theorem tetCollapsedStrainGreen_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetCollapsedStrainGreen lam0 (qVec N (piMode N)) = 0 := by
  funext i j k l
  rw [tetCollapsedStrainGreen_apply, tetStrainGreenD_piMode lam0 hN,
    tetStrainGreenND_piMode lam0 hN]
  simp

theorem tetCollapsedStrainGreen_pi (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    tetCollapsedStrainGreen lam0 (fun _ ↦ Real.pi) = 0 := by
  funext i j k l
  rw [tetCollapsedStrainGreen_apply, tetStrainGreenD_pi, tetStrainGreenND_pi]
  simp

theorem tetCollapsedStrainGreen_symm_12 (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetCollapsedStrainGreen lam0 q i j k l = tetCollapsedStrainGreen lam0 q j i k l := by
  simp only [tetCollapsedStrainGreen_apply, tetStrainGreenD_symm_12, tetStrainGreenND_symm_12]

theorem tetCollapsedStrainGreen_symm_34 (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetCollapsedStrainGreen lam0 q i j k l = tetCollapsedStrainGreen lam0 q i j l k := by
  simp only [tetCollapsedStrainGreen_apply, tetStrainGreenD_symm_34, tetStrainGreenND_symm_34]

theorem tetCollapsedStrainGreen_symm_major {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam0 : Elasticity.HasMajorSymm lam0) (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    tetCollapsedStrainGreen lam0 q i j k l = tetCollapsedStrainGreen lam0 q k l i j := by
  simp only [tetCollapsedStrainGreen_apply, Complex.add_re]
  rw [tetStrainGreenD_herm hlam0 q i j k l, Complex.star_def, Complex.conj_re,
    tetStrainGreenND_symm_major hlam0 q i j k l]

theorem tetCollapsedStrainGreen_qVec_neg {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (h : Cell N) :
    tetCollapsedStrainGreen lam0 (qVec N (-h)) = tetCollapsedStrainGreen lam0 (qVec N h) := by
  funext i j k l
  simp only [tetCollapsedStrainGreen_apply, tetStrainGreenD_qVec_neg, tetStrainGreenND_qVec_neg,
    conjComplexTensor_apply, Complex.add_re, Complex.star_def, Complex.conj_re]

private lemma cornerHalfCoord_eq_offset (a : Fin 4) (j : Fin 3) :
    cornerHalfCoord a j = (cornerOffset a j : ℝ) + 1 / 2 := by
  rfl

private lemma neg_one_zpow_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← zpow_ofNat, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
  norm_num

/-- Shifting $\underline{q}$ by $(2\pi\mathbb{Z})^3$ multiplies `tetSymbol` by
$(-1)^{\sum_i k_i}$. -/
theorem tetSymbol_add_two_pi_int (q : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    tetSymbol (q + fun i ↦ 2 * Real.pi * (k i : ℝ)) =
      ((-1 : ℂ) ^ (∑ i : Fin 3, k i)) • tetSymbol q := by
  ext i
  simp only [tetSymbol_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (a : Fin 4) :
      Complex.exp (Complex.I * ∑ j : Fin 3,
          ((q j + 2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * (cornerHalfCoord a j : ℂ)) =
        (-1 : ℂ) ^ (∑ j : Fin 3, k j) * Complex.exp (Complex.I * ∑ j : Fin 3,
          (q j : ℂ) * (cornerHalfCoord a j : ℂ)) := by
    have harg : Complex.I * ∑ j : Fin 3,
          ((q j + 2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * (cornerHalfCoord a j : ℂ) =
        ((∑ j : Fin 3, k j * cornerOffset a j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (((∑ j : Fin 3, k j : ℤ) : ℂ) * (Real.pi * Complex.I) +
            Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord a j : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cornerHalfCoord_eq_offset]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hterm a]
  ring

theorem tetInvGreen_add_two_pi_int (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    tetInvGreen lam0 (q + fun i ↦ 2 * Real.pi * (k i : ℝ)) = tetInvGreen lam0 q := by
  let s : ℝ := (-1 : ℝ) ^ (∑ i : Fin 3, k i)
  have hsC : (s : ℂ) = (-1 : ℂ) ^ (∑ i : Fin 3, k i) := by
    dsimp only [s]
    push_cast
    rfl
  have hre : (fun i ↦ (tetSymbol (q + fun m ↦ 2 * Real.pi * (k m : ℝ)) i).re) =
      s • (fun i ↦ (tetSymbol q i).re) := funext fun i ↦ by
    rw [tetSymbol_add_two_pi_int, Pi.smul_apply, smul_eq_mul, ← hsC, Complex.re_ofReal_mul]
    rfl
  have him : (fun i ↦ (tetSymbol (q + fun m ↦ 2 * Real.pi * (k m : ℝ)) i).im) =
      s • (fun i ↦ (tetSymbol q i).im) := funext fun i ↦ by
    rw [tetSymbol_add_two_pi_int, Pi.smul_apply, smul_eq_mul, ← hsC, Complex.im_ofReal_mul]
    rfl
  rw [tetInvGreen_def, tetInvGreen_def, hre, him, Elasticity.acousticTensor_smul_right,
    Elasticity.acousticTensor_smul_right, neg_one_zpow_sq, one_smul, one_smul]

theorem tetGreen_add_two_pi_int (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    tetGreen lam0 (q + fun i ↦ 2 * Real.pi * (k i : ℝ)) = tetGreen lam0 q := by
  have hs : (-1 : ℂ) ^ (∑ i : Fin 3, k i) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hz : tetSymbol (q + fun i ↦ 2 * Real.pi * (k i : ℝ)) = 0 ↔ tetSymbol q = 0 := by
    rw [tetSymbol_add_two_pi_int]
    exact ⟨fun h ↦ funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left hs,
      fun h ↦ by rw [h, smul_zero]⟩
  rw [tetGreen_def, tetGreen_def, tetInvGreen_add_two_pi_int]
  by_cases hq : tetSymbol q = 0 <;> simp [hz, hq]

theorem tetCollapsedStrainGreen_add_two_pi_int (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    tetCollapsedStrainGreen lam0 (q + fun i ↦ 2 * Real.pi * (k i : ℝ)) =
      tetCollapsedStrainGreen lam0 q := by
  let s : ℝ := (-1 : ℝ) ^ (∑ i : Fin 3, k i)
  have hsC : (s : ℂ) = (-1 : ℂ) ^ (∑ i : Fin 3, k i) := by
    dsimp only [s]
    push_cast
    rfl
  have hs_star : star (s : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs2 : (s : ℂ) * (s : ℂ) = 1 := by
    rw [← sq, ← Complex.ofReal_pow, neg_one_zpow_sq, Complex.ofReal_one]
  funext i j k' l
  simp only [tetCollapsedStrainGreen_apply, tetStrainGreenD_apply, tetStrainGreenND_apply,
    tetSymbol_add_two_pi_int, tetGreen_add_two_pi_int, Pi.smul_apply, smul_eq_mul, ← hsC,
    star_mul', hs_star]
  have hprod (a b c : ℂ) : ((s : ℂ) * a) * b * ((s : ℂ) * c) = a * b * c := by
    rw [show ((s : ℂ) * a) * b * ((s : ℂ) * c) = ((s : ℂ) * (s : ℂ)) * (a * b * c) by ring,
      hs2, one_mul]
  simp_rw [hprod]

theorem tetCollapsedStrainGreen_period_two_pi (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (m : Fin 3) :
    tetCollapsedStrainGreen lam0 (q + Pi.single m (2 * Real.pi)) =
      tetCollapsedStrainGreen lam0 q := by
  let k : Fin 3 → ℤ := Pi.single m 1
  have hpi : (fun i : Fin 3 ↦ 2 * Real.pi * (k i : ℝ)) = Pi.single m (2 * Real.pi) := by
    ext i
    by_cases hi : i = m
    · subst hi; simp [k]
    · simp [k, Pi.single_eq_of_ne hi]
  simpa only [hpi] using tetCollapsedStrainGreen_add_two_pi_int lam0 q k

end CollapsedStrainGreen

/-! ### 2. Closed Form and Collapsed Polarization Response (`main.tex` Line 1492) -/

section ClosedFormAndResponse

private lemma re_sub_star_mul (z w : ℂ) (r : ℝ) :
    (z * (r : ℂ) * star w - z * (r : ℂ) * w).re = 2 * (z.im * r * w.im) := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Closed form of the collapsed tetrahedral strain Green tensor in terms of the imaginary parts
of `tetSymbol` and `tetGreen` (`main.tex` lines 1492–1494). -/
theorem tetCollapsedStrainGreen_eq_im (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (i j k l : Fin 3) :
    let I : Fin 3 → ℝ := fun a ↦ (tetSymbol q a).im
    let Ω := tetGreen lam0 q
    tetCollapsedStrainGreen lam0 q i j k l = (1 / 2 : ℝ) *
      (I i * Ω j k * I l + I j * Ω i k * I l + I i * Ω j l * I k + I j * Ω i l * I k) := by
  dsimp only
  rw [tetCollapsedStrainGreen_apply, tetStrainGreenD_apply, tetStrainGreenND_apply]
  have hcomb : (1 / 4 : ℂ) *
        (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * star (tetSymbol q l) +
         tetSymbol q j * (tetGreen lam0 q i k : ℂ) * star (tetSymbol q l) +
         tetSymbol q i * (tetGreen lam0 q j l : ℂ) * star (tetSymbol q k) +
         tetSymbol q j * (tetGreen lam0 q i l : ℂ) * star (tetSymbol q k)) +
      -(1 / 4 : ℂ) *
        (tetSymbol q i * (tetGreen lam0 q j k : ℂ) * tetSymbol q l +
         tetSymbol q j * (tetGreen lam0 q i k : ℂ) * tetSymbol q l +
         tetSymbol q i * (tetGreen lam0 q j l : ℂ) * tetSymbol q k +
         tetSymbol q j * (tetGreen lam0 q i l : ℂ) * tetSymbol q k) =
      ((1 / 4 : ℝ) : ℂ) *
        ((tetSymbol q i * (tetGreen lam0 q j k : ℂ) * star (tetSymbol q l) -
            tetSymbol q i * (tetGreen lam0 q j k : ℂ) * tetSymbol q l) +
         (tetSymbol q j * (tetGreen lam0 q i k : ℂ) * star (tetSymbol q l) -
            tetSymbol q j * (tetGreen lam0 q i k : ℂ) * tetSymbol q l) +
         (tetSymbol q i * (tetGreen lam0 q j l : ℂ) * star (tetSymbol q k) -
            tetSymbol q i * (tetGreen lam0 q j l : ℂ) * tetSymbol q k) +
         (tetSymbol q j * (tetGreen lam0 q i l : ℂ) * star (tetSymbol q k) -
            tetSymbol q j * (tetGreen lam0 q i l : ℂ) * tetSymbol q k)) := by
    push_cast
    ring
  rw [hcomb, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.add_re,
    re_sub_star_mul, re_sub_star_mul, re_sub_star_mul, re_sub_star_mul]
  ring

private lemma add_add_star_eq_two_re (z₁ z₂ : ℂ) :
    z₁ + z₂ + (star z₂ + star z₁) = (2 : ℂ) * ((z₁ + z₂).re : ℂ) := by
  apply Complex.ext <;> simp
  ring

/-- Collapsing the two polarization-based strain Lippmann–Schwinger steps with a common
polarization `τ` yields the action of `-tetCollapsedStrainGreen` (`main.tex` line 1492). -/
theorem collapsed_strainPolStep_eq (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (τ : Matrix (Fin 3) (Fin 3) ℂ) :
    (1 / 2 : ℂ) • (strainPolStepT1 lam0 q τ τ + strainPolStepT2 lam0 q τ τ) =
      -applyComplexTensor (fun i j k l ↦ (tetCollapsedStrainGreen lam0 q i j k l : ℂ)) τ := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
    strainPolStepT1_apply, strainPolStepT2_apply, applyComplexTensor_apply,
    conjComplexTensor_apply, tetCollapsedStrainGreen_apply]
  have hsum : (-∑ k, ∑ l, tetStrainGreenD lam0 q i j k l * τ k l -
        ∑ k, ∑ l, tetStrainGreenND lam0 q i j k l * τ k l) +
      (-∑ k, ∑ l, star (tetStrainGreenND lam0 q i j k l) * τ k l -
        ∑ k, ∑ l, star (tetStrainGreenD lam0 q i j k l) * τ k l) =
      -∑ k, ∑ l, (tetStrainGreenD lam0 q i j k l + tetStrainGreenND lam0 q i j k l +
        (star (tetStrainGreenND lam0 q i j k l) + star (tetStrainGreenD lam0 q i j k l))) *
          τ k l := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [hsum]
  simp_rw [add_add_star_eq_two_re, mul_assoc, ← Finset.mul_sum]
  ring

/-- Real-polarization specialization of `collapsed_strainPolStep_eq` (`main.tex` line 1492). -/
theorem collapsed_strainPolStep_ofReal_eq (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (τ : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℂ) • (strainPolStepT1 lam0 q (τ.map Complex.ofReal) (τ.map Complex.ofReal) +
        strainPolStepT2 lam0 q (τ.map Complex.ofReal) (τ.map Complex.ofReal)) =
      -(Elasticity.applyMatrix (tetCollapsedStrainGreen lam0 q) τ).map Complex.ofReal := by
  rw [collapsed_strainPolStep_eq, applyComplexTensor_ofReal]
  ext i j
  simp [Elasticity.applyMatrixComplex_apply, Elasticity.applyMatrix_apply]

end ClosedFormAndResponse

/-! ### 3. Uniform Acoustic Coercivity and `tetGreen` Entrywise Bound -/

section AcousticCoercivityAndGreenBound

private lemma continuous_sum_finset {α M ι : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma euclideanSpace_norm_sq_eq_sum (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma euclideanSpace_single_zero_norm :
    ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [euclideanSpace_norm_sq_eq_sum]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))]

/-- Uniform coercivity of a strongly elliptic acoustic tensor on `Fin 3` via compactness of
`Metric.sphere 0 1 ×ˢ Metric.sphere 0 1`. -/
theorem exists_pos_acousticTensor_coercive {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ n v : Fin 3 → ℝ,
      α * (∑ i : Fin 3, n i ^ 2) * (∑ i : Fin 3, v i ^ 2) ≤
        dotProduct v (Elasticity.acousticTensor lam0 n *ᵥ v) := by
  let S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
    dotProduct p.2.ofLp (Elasticity.acousticTensor lam0 p.1.ofLp *ᵥ p.2.ofLp)
  have hS_comp : IsCompact S :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hS_ne : S.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact euclideanSpace_single_zero_norm
    exact ⟨(e0, e0), he0, he0⟩
  have hf_cont : Continuous f := by
    have h1 (i : Fin 3) :
        Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1.ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_fst
    have h2 (i : Fin 3) :
        Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2.ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_snd
    simp only [f, dotProduct, Matrix.mulVec, Elasticity.acousticTensor_apply]
    refine continuous_sum_finset _ _ fun i _ ↦ (h2 i).mul (continuous_sum_finset _ _ fun k _ ↦ ?_)
    refine (continuous_sum_finset _ _ fun j _ ↦ continuous_sum_finset _ _ fun l _ ↦ ?_).mul
      (h2 k)
    exact ((h1 j).mul continuous_const).mul (h1 l)
  rcases hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn with ⟨p0, hp0S, hp0min⟩
  refine ⟨f p0, ?_, fun n v ↦ ?_⟩
  · have hn1 : p0.1.ofLp ≠ 0 := fun h0 ↦ by
      have hnorm : ‖p0.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp0S.1
      have hz : ‖p0.1‖ ^ 2 = 0 := by
        rw [euclideanSpace_norm_sq_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          change (p0.1.ofLp i) ^ 2 = 0
          rw [h0]; simp
      nlinarith
    have hv1 : p0.2.ofLp ≠ 0 := fun h0 ↦ by
      have hnorm : ‖p0.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp0S.2
      have hz : ‖p0.2‖ ^ 2 = 0 := by
        rw [euclideanSpace_norm_sq_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          change (p0.2.ofLp i) ^ 2 = 0
          rw [h0]; simp
      nlinarith
    have hpos := (hellip p0.1.ofLp hn1).dotProduct_mulVec_pos hv1
    simpa [f] using hpos
  · by_cases hn : n = 0
    · subst hn; simp
    by_cases hv : v = 0
    · subst hv; simp
    let nE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 n
    let vE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
    have hnE_ne : nE ≠ 0 := fun h0 ↦ hn (congrArg WithLp.ofLp h0)
    have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hrn_pos : 0 < ‖nE‖ := norm_pos_iff.mpr hnE_ne
    have hrv_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
    let nU : EuclideanSpace ℝ (Fin 3) := ‖nE‖⁻¹ • nE
    let vU : EuclideanSpace ℝ (Fin 3) := ‖vE‖⁻¹ • vE
    have hnU_mem : nU ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrn_pos.ne']
    have hvU_mem : vU ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrv_pos.ne']
    have hmin : f p0 ≤ f (nU, vU) := hp0min ⟨hnU_mem, hvU_mem⟩
    have hfU : f (nU, vU) = (‖nE‖⁻¹ ^ 2 * ‖vE‖⁻¹ ^ 2) *
        dotProduct v (Elasticity.acousticTensor lam0 n *ᵥ v) := by
      have hnU_lp : nU.ofLp = ‖nE‖⁻¹ • n := rfl
      have hvU_lp : vU.ofLp = ‖vE‖⁻¹ • v := rfl
      simp only [f, hnU_lp, hvU_lp, Elasticity.acousticTensor_smul_right, Matrix.smul_mulVec,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hrn_sq : ‖nE‖ ^ 2 = ∑ i : Fin 3, n i ^ 2 := by
      simpa [nE] using euclideanSpace_norm_sq_eq_sum nE
    have hrv_sq : ‖vE‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
      simpa [vE] using euclideanSpace_norm_sq_eq_sum vE
    rw [hfU] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (mul_nonneg (sq_nonneg ‖nE‖) (sq_nonneg ‖vE‖))
    have hcancel : (‖nE‖ ^ 2 * ‖vE‖ ^ 2) *
        ((‖nE‖⁻¹ ^ 2 * ‖vE‖⁻¹ ^ 2) * dotProduct v (Elasticity.acousticTensor lam0 n *ᵥ v)) =
        dotProduct v (Elasticity.acousticTensor lam0 n *ᵥ v) := by
      field_simp [hrn_pos.ne', hrv_pos.ne']
    rw [hcancel, hrn_sq, hrv_sq] at hmul
    nlinarith

/-- Entrywise bound on `tetGreen lam0 q` under uniform coercivity of `acousticTensor lam0`. -/
theorem abs_tetGreen_le_of_coercive {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ n v : Fin 3 → ℝ,
      α * (∑ i : Fin 3, n i ^ 2) * (∑ i : Fin 3, v i ^ 2) ≤
        dotProduct v (Elasticity.acousticTensor lam0 n *ᵥ v))
    {q : Fin 3 → ℝ} (hre : ∑ i : Fin 3, (tetSymbol q i).re ^ 2 ≠ 0) (j k : Fin 3) :
    |tetGreen lam0 q j k| ≤ (2 * α * ∑ i : Fin 3, (tetSymbol q i).re ^ 2)⁻¹ := by
  have hre_pos : 0 < ∑ i : Fin 3, (tetSymbol q i).re ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hre.symm
  have hq : tetSymbol q ≠ 0 := fun hz ↦ hre <| Finset.sum_eq_zero fun i _ ↦ by
    rw [hz, Pi.zero_apply, Complex.zero_re, zero_pow two_ne_zero]
  have hmul : tetInvGreen lam0 q * tetGreen lam0 q = 1 := by
    rw [tetGreen_eq_inv lam0 hq,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_tetInvGreen_ne_zero hellip hq))]
  let v : Fin 3 → ℝ := fun i ↦ tetGreen lam0 q i k
  have hinv_v (i : Fin 3) : (tetInvGreen lam0 q *ᵥ v) i = if i = k then 1 else 0 := by
    change ∑ m : Fin 3, tetInvGreen lam0 q i m * tetGreen lam0 q m k = if i = k then 1 else 0
    rw [← Matrix.mul_apply, hmul, Matrix.one_apply]
  have hdot_eq : dotProduct v (tetInvGreen lam0 q *ᵥ v) = v k := by
    simp only [dotProduct, hinv_v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  let x : Fin 3 → ℝ := fun i ↦ (tetSymbol q i).re
  let y : Fin 3 → ℝ := fun i ↦ (tetSymbol q i).im
  have hy_nn : 0 ≤ dotProduct v (Elasticity.acousticTensor lam0 y *ᵥ v) :=
    le_trans (by positivity) (hcoerc y v)
  have hlower : 2 * α * (∑ i : Fin 3, x i ^ 2) * (∑ i : Fin 3, v i ^ 2) ≤ v k := by
    rw [← hdot_eq, tetInvGreen_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul]
    nlinarith [hcoerc x v, hy_nn]
  let c : ℝ := 2 * α * ∑ i : Fin 3, x i ^ 2
  let S : ℝ := ∑ i : Fin 3, v i ^ 2
  have hc_pos : 0 < c := by dsimp only [c, x]; positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hvk_sq : v k ^ 2 ≤ S :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ k)
  have hvj_sq : v j ^ 2 ≤ S :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j)
  have hcS_le : c * S ≤ v k := hlower
  have hcS_sq : (c * S) ^ 2 ≤ S := by
    have hsq := mul_self_le_mul_self (mul_nonneg hc_pos.le hS_nn) hcS_le
    rw [← sq, ← sq] at hsq
    exact hsq.trans hvk_sq
  have hS_le : S ≤ (c⁻¹) ^ 2 := by
    by_cases hS0 : S = 0
    · rw [hS0]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hc2S : c ^ 2 * S ≤ 1 := by nlinarith [hcS_sq]
      rw [inv_pow, inv_eq_one_div, le_div_iff₀ (pow_pos hc_pos 2), mul_comm]
      exact hc2S
  exact abs_le.mpr (abs_le_of_sq_le_sq' (le_trans hvj_sq hS_le) (inv_nonneg.mpr hc_pos.le))

end AcousticCoercivityAndGreenBound

/-! ### 4. Continuity Away from `(2πℤ)³` and at `(π, π, π)` (`main.tex` L1492–1494) -/

section Continuity

theorem continuous_tetSymbol : Continuous (tetSymbol : (Fin 3 → ℝ) → Fin 3 → ℂ) := by
  rw [continuous_pi_iff]
  intro i
  simp only [tetSymbol_def]
  refine continuous_const.mul (continuous_sum_finset _ _ fun a _ ↦ continuous_const.mul ?_)
  refine Complex.continuous_exp.comp
    (continuous_const.mul (continuous_sum_finset _ _ fun j _ ↦ ?_))
  exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

theorem continuous_tetInvGreen (lam0 : Elasticity.FourthOrderTensor (Fin 3)) :
    Continuous (tetInvGreen lam0) := by
  refine continuous_matrix fun i m ↦ ?_
  have hre (j : Fin 3) : Continuous (fun q : Fin 3 → ℝ ↦ (tetSymbol q j).re) :=
    Complex.continuous_re.comp ((continuous_apply j).comp continuous_tetSymbol)
  have him (j : Fin 3) : Continuous (fun q : Fin 3 → ℝ ↦ (tetSymbol q j).im) :=
    Complex.continuous_im.comp ((continuous_apply j).comp continuous_tetSymbol)
  simp only [tetInvGreen_apply, Elasticity.acousticTensor_apply]
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact continuous_sum_finset _ _ fun j _ ↦ continuous_sum_finset _ _ fun l _ ↦
      ((hre j).mul continuous_const).mul (hre l)
  · exact continuous_sum_finset _ _ fun j _ ↦ continuous_sum_finset _ _ fun l _ ↦
      ((him j).mul continuous_const).mul (him l)

/-- Continuity of `tetGreen` at any wavevector `q₀` where `tetSymbol q₀ ≠ 0`. -/
theorem continuousAt_tetGreen_of_tetSymbol_ne_zero
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q₀ : Fin 3 → ℝ} (hq₀ : tetSymbol q₀ ≠ 0) :
    ContinuousAt (tetGreen lam0) q₀ := by
  have hne : ∀ᶠ q in nhds q₀, tetSymbol q ≠ 0 :=
    (isOpen_ne.preimage continuous_tetSymbol).mem_nhds hq₀
  have hinv : ContinuousAt (fun q ↦ (tetInvGreen lam0 q)⁻¹) q₀ :=
    (continuous_tetInvGreen lam0).continuousAt.matrix_inv (det_tetInvGreen_ne_zero hellip hq₀)
  refine hinv.congr ?_
  filter_upwards [hne] with q hq
  exact (tetGreen_eq_inv lam0 hq).symm

theorem continuousAt_tetStrainGreenD_of_tetSymbol_ne_zero
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q₀ : Fin 3 → ℝ} (hq₀ : tetSymbol q₀ ≠ 0) (i j k l : Fin 3) :
    ContinuousAt (fun q ↦ tetStrainGreenD lam0 q i j k l) q₀ := by
  have hsym (a : Fin 3) : ContinuousAt (fun q ↦ tetSymbol q a) q₀ :=
    ((continuous_apply a).comp continuous_tetSymbol).continuousAt
  have hstar (a : Fin 3) : ContinuousAt (fun q ↦ star (tetSymbol q a)) q₀ :=
    continuous_star.continuousAt.comp (hsym a)
  have hG (a b : Fin 3) : ContinuousAt (fun q ↦ (tetGreen lam0 q a b : ℂ)) q₀ :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuous_id.matrix_elem a b).continuousAt.comp
        (continuousAt_tetGreen_of_tetSymbol_ne_zero hellip hq₀))
  simp only [tetStrainGreenD_apply]
  exact continuousAt_const.mul ((((((hsym i).mul (hG j k)).mul (hstar l)).add
    (((hsym j).mul (hG i k)).mul (hstar l))).add
      (((hsym i).mul (hG j l)).mul (hstar k))).add
        (((hsym j).mul (hG i l)).mul (hstar k)))

theorem continuousAt_tetStrainGreenND_of_tetSymbol_ne_zero
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q₀ : Fin 3 → ℝ} (hq₀ : tetSymbol q₀ ≠ 0) (i j k l : Fin 3) :
    ContinuousAt (fun q ↦ tetStrainGreenND lam0 q i j k l) q₀ := by
  have hsym (a : Fin 3) : ContinuousAt (fun q ↦ tetSymbol q a) q₀ :=
    ((continuous_apply a).comp continuous_tetSymbol).continuousAt
  have hG (a b : Fin 3) : ContinuousAt (fun q ↦ (tetGreen lam0 q a b : ℂ)) q₀ :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuous_id.matrix_elem a b).continuousAt.comp
        (continuousAt_tetGreen_of_tetSymbol_ne_zero hellip hq₀))
  simp only [tetStrainGreenND_apply]
  exact continuousAt_const.mul ((((((hsym i).mul (hG j k)).mul (hsym l)).add
    (((hsym j).mul (hG i k)).mul (hsym l))).add
      (((hsym i).mul (hG j l)).mul (hsym k))).add
        (((hsym j).mul (hG i l)).mul (hsym k)))

theorem continuousAt_tetCollapsedStrainGreen_of_tetSymbol_ne_zero
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q₀ : Fin 3 → ℝ} (hq₀ : tetSymbol q₀ ≠ 0) (i j k l : Fin 3) :
    ContinuousAt (fun q ↦ tetCollapsedStrainGreen lam0 q i j k l) q₀ := by
  simp only [tetCollapsedStrainGreen_apply]
  exact Complex.continuous_re.continuousAt.comp
    ((continuousAt_tetStrainGreenD_of_tetSymbol_ne_zero hellip hq₀ i j k l).add
      (continuousAt_tetStrainGreenND_of_tetSymbol_ne_zero hellip hq₀ i j k l))

private lemma sin_half_shift_pi (x : ℝ) :
    Real.sin (x / 2) = Real.cos ((x - Real.pi) / 2) := by
  rw [show x / 2 = (x - Real.pi) / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

private lemma cos_half_shift_pi (x : ℝ) :
    Real.cos (x / 2) = -Real.sin ((x - Real.pi) / 2) := by
  rw [show x / 2 = (x - Real.pi) / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]

private lemma tetSymbol_re_shift_pi (q : Fin 3 → ℝ) :
    (tetSymbol q 0).re = 2 * Real.sin ((q 0 - Real.pi) / 2) *
        Real.cos ((q 1 - Real.pi) / 2) * Real.cos ((q 2 - Real.pi) / 2) ∧
      (tetSymbol q 1).re = 2 * Real.cos ((q 0 - Real.pi) / 2) *
        Real.sin ((q 1 - Real.pi) / 2) * Real.cos ((q 2 - Real.pi) / 2) ∧
      (tetSymbol q 2).re = 2 * Real.cos ((q 0 - Real.pi) / 2) *
        Real.cos ((q 1 - Real.pi) / 2) * Real.sin ((q 2 - Real.pi) / 2) :=
  ⟨by rw [tetSymbol_re_zero, cos_half_shift_pi (q 0), sin_half_shift_pi (q 1),
        sin_half_shift_pi (q 2)]
      ring,
   by rw [tetSymbol_re_one, sin_half_shift_pi (q 0), cos_half_shift_pi (q 1),
        sin_half_shift_pi (q 2)]
      ring,
   by rw [tetSymbol_re_two, sin_half_shift_pi (q 0), sin_half_shift_pi (q 1),
        cos_half_shift_pi (q 2)]
      ring⟩

private lemma tetSymbol_im_shift_pi (q : Fin 3 → ℝ) :
    (tetSymbol q 0).im = 2 * Real.cos ((q 0 - Real.pi) / 2) *
        Real.sin ((q 1 - Real.pi) / 2) * Real.sin ((q 2 - Real.pi) / 2) ∧
      (tetSymbol q 1).im = 2 * Real.sin ((q 0 - Real.pi) / 2) *
        Real.cos ((q 1 - Real.pi) / 2) * Real.sin ((q 2 - Real.pi) / 2) ∧
      (tetSymbol q 2).im = 2 * Real.sin ((q 0 - Real.pi) / 2) *
        Real.sin ((q 1 - Real.pi) / 2) * Real.cos ((q 2 - Real.pi) / 2) :=
  ⟨by rw [tetSymbol_im_zero, sin_half_shift_pi (q 0), cos_half_shift_pi (q 1),
        cos_half_shift_pi (q 2)]
      ring,
   by rw [tetSymbol_im_one, cos_half_shift_pi (q 0), sin_half_shift_pi (q 1),
        cos_half_shift_pi (q 2)]
      ring,
   by rw [tetSymbol_im_two, cos_half_shift_pi (q 0), cos_half_shift_pi (q 1),
        sin_half_shift_pi (q 2)]
      ring⟩

private lemma abs_two_cos_sin_sin_le (x y z : ℝ) :
    |2 * Real.cos (x / 2) * Real.sin (y / 2) * Real.sin (z / 2)| ≤
      (1 / 4 : ℝ) * (y ^ 2 + z ^ 2) := by
  rw [abs_mul, abs_mul, abs_mul, abs_two]
  have hc : |Real.cos (x / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hy : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
  have hz : |Real.sin (z / 2)| ≤ |z / 2| := Real.abs_sin_le_abs
  have h1 : 2 * |Real.cos (x / 2)| * |Real.sin (y / 2)| * |Real.sin (z / 2)| ≤
      2 * 1 * |y / 2| * |z / 2| :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hy
      (by positivity) (by positivity)) hz (by positivity) (by positivity)
  have h2 : 2 * 1 * |y / 2| * |z / 2| = (1 / 4 : ℝ) * (2 * |y| * |z|) := by
    simp only [abs_div, abs_two]
    ring
  have h3 : (1 / 4 : ℝ) * (2 * |y| * |z|) ≤ (1 / 4 : ℝ) * (y ^ 2 + z ^ 2) := by
    have hsq := two_mul_le_add_sq |y| |z|
    rw [sq_abs, sq_abs] at hsq
    linarith
  exact h1.trans (h2.le.trans h3)

private lemma fin3_eq (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

private lemma abs_tetSymbol_im_le_near_pi (q : Fin 3 → ℝ) (a : Fin 3) :
    |(tetSymbol q a).im| ≤ (1 / 4 : ℝ) * ∑ m : Fin 3, (q m - Real.pi) ^ 2 := by
  rcases tetSymbol_im_shift_pi q with ⟨h0, h1, h2⟩
  rw [Fin.sum_univ_three]
  rcases fin3_eq a with rfl | rfl | rfl
  · rw [h0]
    exact (abs_two_cos_sin_sin_le _ _ _).trans (by nlinarith [sq_nonneg (q 0 - Real.pi)])
  · rw [h1, show 2 * Real.sin ((q 0 - Real.pi) / 2) * Real.cos ((q 1 - Real.pi) / 2) *
        Real.sin ((q 2 - Real.pi) / 2) =
      2 * Real.cos ((q 1 - Real.pi) / 2) * Real.sin ((q 0 - Real.pi) / 2) *
        Real.sin ((q 2 - Real.pi) / 2) by ring]
    exact (abs_two_cos_sin_sin_le _ _ _).trans (by nlinarith [sq_nonneg (q 1 - Real.pi)])
  · rw [h2, show 2 * Real.sin ((q 0 - Real.pi) / 2) * Real.sin ((q 1 - Real.pi) / 2) *
        Real.cos ((q 2 - Real.pi) / 2) =
      2 * Real.cos ((q 2 - Real.pi) / 2) * Real.sin ((q 0 - Real.pi) / 2) *
        Real.sin ((q 1 - Real.pi) / 2) by ring]
    exact (abs_two_cos_sin_sin_le _ _ _).trans (by nlinarith [sq_nonneg (q 2 - Real.pi)])

private lemma cos_half_ge_near_zero {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.sqrt 2 / 2 ≤ Real.cos (x / 2) := by
  rw [← Real.cos_pi_div_four, ← Real.cos_abs (x / 2)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  simp only [abs_div, abs_two]
  linarith

private lemma abs_sin_half_ge_near_zero {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |x| / Real.pi ≤ |Real.sin (x / 2)| := by
  have h := Real.mul_abs_le_abs_sin (x := x / 2) (by
    simp only [abs_div, abs_two]; linarith [Real.pi_pos])
  simp only [abs_div, abs_two] at h
  have heq : 2 / Real.pi * (|x| / 2) = |x| / Real.pi := by ring
  rwa [heq] at h

private lemma sq_div_pi_sq_le_two_sin_cos_cos_sq {a b c : ℝ}
    (ha : |a| ≤ Real.pi / 2) (hb : |b| ≤ Real.pi / 2) (hc : |c| ≤ Real.pi / 2) :
    a ^ 2 / Real.pi ^ 2 ≤ (2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.cos (c / 2)) ^ 2 := by
  have hcb := cos_half_ge_near_zero hb
  have hcc := cos_half_ge_near_zero hc
  have hsin := abs_sin_half_ge_near_zero ha
  have hs2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs2_nn : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  have hprod : |a| / Real.pi ≤ |2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.cos (c / 2)| := by
    have h1 : |a| / Real.pi = 2 * (|a| / Real.pi) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := by
      rw [mul_assoc (2 * (|a| / Real.pi)), hs2]
      ring
    have h2 : 2 * (|a| / Real.pi) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ≤
        2 * |Real.sin (a / 2)| * Real.cos (b / 2) * Real.cos (c / 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsin (by positivity)) hcb hs2_nn
        (by positivity)) hcc hs2_nn (mul_nonneg (by positivity) (le_trans hs2_nn hcb))
    have h3 : 2 * |Real.sin (a / 2)| * Real.cos (b / 2) * Real.cos (c / 2) =
        |2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.cos (c / 2)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two,
        abs_of_nonneg (le_trans hs2_nn hcb), abs_of_nonneg (le_trans hs2_nn hcc)]
    linarith
  have hsq := mul_self_le_mul_self (div_nonneg (abs_nonneg a) Real.pi_pos.le) hprod
  rw [← sq, ← sq, div_pow, sq_abs, sq_abs] at hsq
  exact hsq

private lemma sum_tetSymbol_re_sq_ge_near_pi {q : Fin 3 → ℝ}
    (hq : ∀ m : Fin 3, |q m - Real.pi| ≤ Real.pi / 2) :
    (∑ m : Fin 3, (q m - Real.pi) ^ 2) / Real.pi ^ 2 ≤
      ∑ i : Fin 3, (tetSymbol q i).re ^ 2 := by
  rcases tetSymbol_re_shift_pi q with ⟨h0, h1, h2⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
  have s0 := sq_div_pi_sq_le_two_sin_cos_cos_sq (hq 0) (hq 1) (hq 2)
  have s1 := sq_div_pi_sq_le_two_sin_cos_cos_sq (hq 1) (hq 0) (hq 2)
  have s2 := sq_div_pi_sq_le_two_sin_cos_cos_sq (hq 2) (hq 0) (hq 1)
  rw [show 2 * Real.cos ((q 0 - Real.pi) / 2) * Real.sin ((q 1 - Real.pi) / 2) *
      Real.cos ((q 2 - Real.pi) / 2) =
    2 * Real.sin ((q 1 - Real.pi) / 2) * Real.cos ((q 0 - Real.pi) / 2) *
      Real.cos ((q 2 - Real.pi) / 2) by ring]
  rw [show 2 * Real.cos ((q 0 - Real.pi) / 2) * Real.cos ((q 1 - Real.pi) / 2) *
      Real.sin ((q 2 - Real.pi) / 2) =
    2 * Real.sin ((q 2 - Real.pi) / 2) * Real.cos ((q 0 - Real.pi) / 2) *
      Real.cos ((q 1 - Real.pi) / 2) by ring]
  simp only [add_div]
  linarith

/-- Quadratic $O(\|\underline{q} - (\pi, \pi, \pi)\|^2)$ bound on `tetCollapsedStrainGreen`
in the $\ell^\infty$-ball of radius $\pi/2$ around $(\pi, \pi, \pi)$. -/
theorem abs_tetCollapsedStrainGreen_le_sq_near_pi
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ n v : Fin 3 → ℝ,
      α * (∑ i : Fin 3, n i ^ 2) * (∑ i : Fin 3, v i ^ 2) ≤
        dotProduct v (Elasticity.acousticTensor lam0 n *ᵥ v))
    {q : Fin 3 → ℝ} (hq : ∀ m : Fin 3, |q m - Real.pi| ≤ Real.pi / 2) (i j k l : Fin 3) :
    |tetCollapsedStrainGreen lam0 q i j k l| ≤
      (Real.pi ^ 2 / (16 * α)) * ∑ m : Fin 3, (q m - Real.pi) ^ 2 := by
  let S : ℝ := ∑ m : Fin 3, (q m - Real.pi) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · have hq_pi : q = fun _ ↦ Real.pi := funext fun m ↦ by
      have hm : (q m - Real.pi) ^ 2 ≤ S :=
        Finset.single_le_sum (fun r _ ↦ sq_nonneg (q r - Real.pi)) (Finset.mem_univ m)
      have hsq0 : (q m - Real.pi) ^ 2 = 0 := le_antisymm (hm.trans hS0.le) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    subst hq_pi
    rw [tetCollapsedStrainGreen_pi]
    simp only [Pi.zero_apply, abs_zero]
    positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hre_ge : S / Real.pi ^ 2 ≤ ∑ a : Fin 3, (tetSymbol q a).re ^ 2 :=
      sum_tetSymbol_re_sq_ge_near_pi hq
    have hre_pos : 0 < ∑ a : Fin 3, (tetSymbol q a).re ^ 2 :=
      lt_of_lt_of_le (div_pos hS_pos (pow_pos Real.pi_pos 2)) hre_ge
    have hG (b c : Fin 3) : |tetGreen lam0 q b c| ≤ Real.pi ^ 2 / (2 * α * S) := by
      have h1 := abs_tetGreen_le_of_coercive hellip hα hcoerc hre_pos.ne' b c
      have h2 : (2 * α * ∑ a : Fin 3, (tetSymbol q a).re ^ 2)⁻¹ ≤
          (2 * α * (S / Real.pi ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) (by gcongr)
      have h3 : (2 * α * (S / Real.pi ^ 2))⁻¹ = Real.pi ^ 2 / (2 * α * S) := by
        field_simp [hα.ne', hS0, Real.pi_ne_zero]
      exact h1.trans (h2.trans h3.le)
    have hterm (a b c d : Fin 3) :
        |(tetSymbol q a).im * tetGreen lam0 q b c * (tetSymbol q d).im| ≤
          (Real.pi ^ 2 / (32 * α)) * S := by
      rw [abs_mul, abs_mul]
      have h1 : |(tetSymbol q a).im| * |tetGreen lam0 q b c| * |(tetSymbol q d).im| ≤
          ((1 / 4 : ℝ) * S) * (Real.pi ^ 2 / (2 * α * S)) * ((1 / 4 : ℝ) * S) := by
        gcongr
        · exact abs_tetSymbol_im_le_near_pi q a
        · exact hG b c
        · exact abs_tetSymbol_im_le_near_pi q d
      have h2 : ((1 / 4 : ℝ) * S) * (Real.pi ^ 2 / (2 * α * S)) * ((1 / 4 : ℝ) * S) =
          (Real.pi ^ 2 / (32 * α)) * S := by
        field_simp [hα.ne', hS0]
        ring
      exact h1.trans h2.le
    rw [tetCollapsedStrainGreen_eq_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    dsimp only
    have htri := abs_add_le
      ((tetSymbol q i).im * tetGreen lam0 q j k * (tetSymbol q l).im +
        (tetSymbol q j).im * tetGreen lam0 q i k * (tetSymbol q l).im +
        (tetSymbol q i).im * tetGreen lam0 q j l * (tetSymbol q k).im)
      ((tetSymbol q j).im * tetGreen lam0 q i l * (tetSymbol q k).im)
    have htri2 := abs_add_le
      ((tetSymbol q i).im * tetGreen lam0 q j k * (tetSymbol q l).im +
        (tetSymbol q j).im * tetGreen lam0 q i k * (tetSymbol q l).im)
      ((tetSymbol q i).im * tetGreen lam0 q j l * (tetSymbol q k).im)
    have htri3 := abs_add_le
      ((tetSymbol q i).im * tetGreen lam0 q j k * (tetSymbol q l).im)
      ((tetSymbol q j).im * tetGreen lam0 q i k * (tetSymbol q l).im)
    have hsum_terms : (Real.pi ^ 2 / (32 * α)) * S + (Real.pi ^ 2 / (32 * α)) * S +
        (Real.pi ^ 2 / (32 * α)) * S + (Real.pi ^ 2 / (32 * α)) * S =
        2 * ((Real.pi ^ 2 / (16 * α)) * S) := by
      ring
    change 1 / 2 * |_ + _ + _ + _| ≤ (Real.pi ^ 2 / (16 * α)) * S
    linarith [hterm i j k l, hterm j i k l, hterm i j l k, hterm j i l k]

/-- Continuity of `tetCollapsedStrainGreen` at $(\pi, \pi, \pi)$ under strong ellipticity
(`main.tex` lines 1492–1494). -/
theorem continuousAt_tetCollapsedStrainGreen_pi
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (i j k l : Fin 3) :
    ContinuousAt (fun q ↦ tetCollapsedStrainGreen lam0 q i j k l) (fun _ ↦ Real.pi) := by
  rcases exists_pos_acousticTensor_coercive hellip with ⟨α, hα, hcoerc⟩
  let qPi : Fin 3 → ℝ := fun _ ↦ Real.pi
  let g : (Fin 3 → ℝ) → ℝ := fun q ↦ (Real.pi ^ 2 / (16 * α)) * ∑ m : Fin 3, (q m - Real.pi) ^ 2
  have hnbhd : ∀ᶠ q in nhds qPi, ∀ m : Fin 3, |q m - Real.pi| ≤ Real.pi / 2 := by
    refine Filter.eventually_all.mpr fun m ↦ ?_
    have ht : Filter.Tendsto (fun q : Fin 3 → ℝ ↦ q m) (nhds qPi) (nhds Real.pi) :=
      (continuous_apply m).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp ht (Real.pi / 2) (by positivity)] with q hq
    rw [Real.dist_eq] at hq
    exact hq.le
  have hbound : ∀ᶠ q in nhds qPi, |tetCollapsedStrainGreen lam0 q i j k l| ≤ g q := by
    filter_upwards [hnbhd] with q hq
    exact abs_tetCollapsedStrainGreen_le_sq_near_pi hellip hα hcoerc hq i j k l
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_sum_finset _ _ fun m _ ↦
      ((continuous_apply m).sub continuous_const).pow 2)
  have hg0 : g qPi = 0 := by simp [g, qPi]
  have hg_tendsto : Filter.Tendsto g (nhds qPi) (nhds 0) := by
    rw [← hg0]
    exact hg_cont.tendsto qPi
  have hlim : Filter.Tendsto (fun q ↦ |tetCollapsedStrainGreen lam0 q i j k l|)
      (nhds qPi) (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound hg_tendsto
  rw [ContinuousAt, tetCollapsedStrainGreen_pi]
  simp only [Pi.zero_apply]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero, Real.norm_eq_abs] using hlim

/-- Continuity of `tetCollapsedStrainGreen` at every wavevector
$\underline{q}_0 \notin (2\pi\mathbb{Z})^3$ (`main.tex` lines 1492–1494). -/
theorem continuousAt_tetCollapsedStrainGreen_of_not_sin_eq_zero
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    {q₀ : Fin 3 → ℝ} (hsin : ¬ (∀ m : Fin 3, Real.sin (q₀ m / 2) = 0))
    (i j k l : Fin 3) :
    ContinuousAt (fun q ↦ tetCollapsedStrainGreen lam0 q i j k l) q₀ := by
  by_cases hq₀ : tetSymbol q₀ = 0
  · have hcos : ∀ m : Fin 3, Real.cos (q₀ m / 2) = 0 :=
      ((tetSymbol_eq_zero_iff q₀).mp hq₀).resolve_left hsin
    have hk : ∃ k' : Fin 3 → ℤ, ∀ m : Fin 3, q₀ m - 2 * Real.pi * (k' m : ℝ) = Real.pi := by
      have hm (m : Fin 3) : ∃ km : ℤ, q₀ m - 2 * Real.pi * (km : ℝ) = Real.pi := by
        rcases Real.cos_eq_zero_iff.mp (hcos m) with ⟨km, hkm⟩
        exact ⟨km, by linarith⟩
      rcases hm 0 with ⟨k0, hk0⟩
      rcases hm 1 with ⟨k1, hk1⟩
      rcases hm 2 with ⟨k2, hk2⟩
      refine ⟨![k0, k1, k2], fun m ↦ ?_⟩
      fin_cases m <;> assumption
    rcases hk with ⟨k', hk'⟩
    let shift : (Fin 3 → ℝ) → Fin 3 → ℝ := fun q m ↦ q m - 2 * Real.pi * (k' m : ℝ)
    have hshift_q0 : shift q₀ = fun _ ↦ Real.pi := funext hk'
    have hshift_cont : Continuous shift :=
      continuous_pi fun m ↦ (continuous_apply m).sub continuous_const
    have hcpi : ContinuousAt (fun q ↦ tetCollapsedStrainGreen lam0 q i j k l) (shift q₀) := by
      rw [hshift_q0]
      exact continuousAt_tetCollapsedStrainGreen_pi hellip i j k l
    have hc : ContinuousAt (fun q ↦ tetCollapsedStrainGreen lam0 (shift q) i j k l) q₀ :=
      hcpi.comp hshift_cont.continuousAt
    refine hc.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    have hq_eq : q = shift q + fun m ↦ 2 * Real.pi * (k' m : ℝ) :=
      funext fun m ↦ by dsimp only [shift, Pi.add_apply]; ring
    dsimp only
    conv_rhs => rw [hq_eq, tetCollapsedStrainGreen_add_two_pi_int]
  · exact continuousAt_tetCollapsedStrainGreen_of_tetSymbol_ne_zero hellip hq₀ i j k l

/-- Continuity of `tetCollapsedStrainGreen` on the open Brillouin-type cube $(0, 2\pi)^3$. -/
theorem continuousOn_tetCollapsedStrainGreen_openCube
    {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hellip : ∀ n : Fin 3 → ℝ, n ≠ 0 → (Elasticity.acousticTensor lam0 n).PosDef)
    (i j k l : Fin 3) :
    ContinuousOn (fun q ↦ tetCollapsedStrainGreen lam0 q i j k l)
      {q : Fin 3 → ℝ | ∀ m : Fin 3, 0 < q m ∧ q m < 2 * Real.pi} := by
  intro q₀ hq₀
  refine (continuousAt_tetCollapsedStrainGreen_of_not_sin_eq_zero hellip (fun hsin ↦ ?_)
    i j k l).continuousWithinAt
  rcases hq₀ 0 with ⟨h0, h2pi⟩
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' (hsin 0)

/-! ### 5. Isotropic Elasticity Instantiation (`0 < K`, `0 < G`) -/

section IsotropicInstantiation

theorem posDef_acousticTensor_isotropic_fin_three {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (Elasticity.acousticTensor (Elasticity.isotropicElasticity K G) n).PosDef := by
  refine Elasticity.posDef_acousticTensor_isotropicElasticity hG ?_ hn
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

theorem continuousAt_tetCollapsedStrainGreen_isotropic_pi {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (i j k l : Fin 3) :
    ContinuousAt
      (fun q ↦ tetCollapsedStrainGreen (Elasticity.isotropicElasticity K G) q i j k l)
      (fun _ ↦ Real.pi) :=
  continuousAt_tetCollapsedStrainGreen_pi
    (fun _ hn ↦ posDef_acousticTensor_isotropic_fin_three hK hG hn) i j k l

theorem continuousAt_tetCollapsedStrainGreen_isotropic_of_not_sin_eq_zero {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G) {q₀ : Fin 3 → ℝ}
    (hsin : ¬ (∀ m : Fin 3, Real.sin (q₀ m / 2) = 0)) (i j k l : Fin 3) :
    ContinuousAt
      (fun q ↦ tetCollapsedStrainGreen (Elasticity.isotropicElasticity K G) q i j k l) q₀ :=
  continuousAt_tetCollapsedStrainGreen_of_not_sin_eq_zero
    (fun _ hn ↦ posDef_acousticTensor_isotropic_fin_three hK hG hn) hsin i j k l

theorem continuousOn_tetCollapsedStrainGreen_isotropic_openCube {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G) (i j k l : Fin 3) :
    ContinuousOn
      (fun q ↦ tetCollapsedStrainGreen (Elasticity.isotropicElasticity K G) q i j k l)
      {q : Fin 3 → ℝ | ∀ m : Fin 3, 0 < q m ∧ q m < 2 * Real.pi} :=
  continuousOn_tetCollapsedStrainGreen_openCube
    (fun _ hn ↦ posDef_acousticTensor_isotropic_fin_three hK hG hn) i j k l

end IsotropicInstantiation

end Continuity

end Papers.arxiv_2405_11168
