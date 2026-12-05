module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Calculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Formalization Notes Counterexamples

This module provides compiling Lean 4 counterexamples on genuine intended-domain objects
($r = 1$, $m = (1, 1)$, $B_1 = I_1$) documenting four discrepancies in the compiled source of
Bin Qian and Beibei Zhang, *Gradient bounds and Liouville property for a class of hypoelliptic
diffusion via coupling* (`arXiv:2411.13788`, `main.tex`):

1. `erratum_1_posSemidef_counterexample` (`\eqref{ABM}` line 91 vs. `\eqref{C-M}` line 101 and
   Theorem 3.6 `Liou3`, line 591): under only positive semidefiniteness of $A_0$, taking $A_0 = 0$
   gives $\mathcal{C}(t) = 0$ (not positive definite for any $t > 0$) and a non-constant smooth
   positive bounded solution $u(x) = 2 + \sin(x_1)$ to $\mathcal{L} u = 0$.
2. `erratum_2_belncor3_counterexample` (Corollary `BEln-cor-3`, `\eqref{zero-t2-3}`, line 438):
   the printed reverse logarithmic Bakry–Émery inequality writes $\nabla P_t f$ instead of
   $\nabla \ln P_t f$ on the left-hand side; for $f(x) = 2(2 + \sin(x_1))$ at $t = 1$, $x = 0$,
   the printed inequality fails strictly.
3. `erratum_3_poincare_block_counterexample` (right Poincaré block expansion, lines 479–482):
   the printed expansion omits the square on $\|\prod_{j=1}^k B_j \nabla^{(k+1)} f\|_{A_0}$;
   for $f(x) = 4 \sin(x_1)$ at $t = 1$, $x = 0$, the printed inequality fails strictly.
4. `erratum_4_reverse_poincare_block_counterexample` (reverse Poincaré block expansion,
   lines 483–487): the printed expansion omits the square on
   $\|\prod_{j=1}^k B_j \nabla^{(k+1)} P_t f\|_{A_0}$; for $f(x) = \frac{1}{4}\sin(x_1)$ at
   $t = 1$, $x = 0$, the printed inequality fails strictly.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section ErrataHelpers

private abbrev m₁₁ : Fin 2 → ℕ := fun _ ↦ 1

private abbrev B₁₁ : ∀ k : Fin 1, Matrix (Fin (m₁₁ k.castSucc)) (Fin (m₁₁ k.succ)) ℝ :=
  fun _ ↦ 1

private noncomputable def coord0 : KolmogorovSpace m₁₁ →L[ℝ] ℝ :=
  EuclideanSpace.proj (⟨0, 0⟩ : KolmogorovIndex m₁₁)

private lemma coord0_apply (x : KolmogorovSpace m₁₁) : coord0 x = x.ofLp ⟨0, 0⟩ := rfl

private lemma opNorm_coord0_le_one : ‖coord0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [coord0, one_mul] using PiLp.norm_apply_le x (⟨0, 0⟩ : KolmogorovIndex m₁₁)

private lemma rank_B₁₁ : ∀ k : Fin 1, (B₁₁ k).rank = m₁₁ k.succ := fun _ ↦ by
  rw [Matrix.rank_one, Fintype.card_fin]

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one

private lemma inner_single_zero_right (a : ℝ) (x : KolmogorovSpace m₁₁) :
    ⟪x, EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a⟫_ℝ = a * x.ofLp ⟨0, 0⟩ := by
  rw [EuclideanSpace.inner_single_right, conj_trivial, mul_comm]

private lemma hasFDerivAt_comp_coord0 {g : ℝ → ℝ} {g' : ℝ} {x : KolmogorovSpace m₁₁}
    (hg : HasDerivAt g g' (x.ofLp ⟨0, 0⟩)) :
    HasFDerivAt (fun y : KolmogorovSpace m₁₁ ↦ g (y.ofLp ⟨0, 0⟩)) (g' • coord0) x := by
  refine (hg.hasFDerivAt.comp x coord0.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [coord0_apply, mul_comm]

private lemma gradient_comp_coord0 {g : ℝ → ℝ} {g' : ℝ} {x : KolmogorovSpace m₁₁}
    (hg : HasDerivAt g g' (x.ofLp ⟨0, 0⟩)) :
    gradient (fun y : KolmogorovSpace m₁₁ ↦ g (y.ofLp ⟨0, 0⟩)) x =
      EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) g' := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine (hasFDerivAt_comp_coord0 hg).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, coord0_apply]

private lemma gradient_affine_sin_coord0 (a b : ℝ) (x : KolmogorovSpace m₁₁) :
    gradient (fun y : KolmogorovSpace m₁₁ ↦ a + b * Real.sin (y.ofLp ⟨0, 0⟩)) x =
      EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) (b * Real.cos (x.ofLp ⟨0, 0⟩)) :=
  gradient_comp_coord0 (((Real.hasDerivAt_sin (x.ofLp ⟨0, 0⟩)).const_mul b).const_add a)

private lemma kolmogorovBlock_zero_single_zero (c : ℝ) :
    kolmogorovBlock (m := m₁₁) 0 (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) c) =
      EuclideanSpace.single (0 : Fin 1) c := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

private lemma kolmogorovBlock_one_single_zero (c : ℝ) :
    kolmogorovBlock (m := m₁₁) 1 (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) c) = 0 := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

private lemma kolmogorovNormA0Sq_one_single (c : ℝ) :
    kolmogorovNormA0Sq (1 : Matrix (Fin 1) (Fin 1) ℝ) (EuclideanSpace.single (0 : Fin 1) c) =
      c ^ 2 := by
  rw [kolmogorovNormA0Sq_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single, sq]

private lemma kolmogorovNormA0_one_single (c : ℝ) :
    kolmogorovNormA0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (EuclideanSpace.single (0 : Fin 1) c) =
      |c| := by
  rw [kolmogorovNormA0_apply, kolmogorovNormA0Sq_one_single, Real.sqrt_sq_eq_abs]

private lemma kolmogorovDriftMatrix_single_zero (a : ℝ) :
    (kolmogorovDriftMatrix B₁₁).toEuclideanLin
      (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a) = 0 := by
  ext idx
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_zero, Pi.zero_apply]
  rw [Finset.sum_eq_single (⟨0, 0⟩ : KolmogorovIndex m₁₁)]
  · rw [kolmogorovDriftMatrix_of_ne B₁₁ (by simp), zero_mul]
  · intro j _ hj; simp [EuclideanSpace.single, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma inner_kolmogorovExp_neg_single_zero (t a : ℝ) (x : KolmogorovSpace m₁₁) :
    ⟪(kolmogorovExp B₁₁ (-t)).toEuclideanLin x,
      EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a⟫_ℝ = a * x.ofLp ⟨0, 0⟩ := by
  have htr : (kolmogorovExp B₁₁ (-t))ᵀ.toEuclideanLin
      (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a) =
      EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a := by
    rw [kolmogorovExp_transpose_eq_sum_range, neg_neg, Finset.sum_range_succ, Finset.sum_range_one]
    simp [kolmogorovDriftMatrix_single_zero]
  have hinner :
      ⟪(kolmogorovExp B₁₁ (-t)).toEuclideanLin x,
        EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a⟫_ℝ =
      ⟪x, (kolmogorovExp B₁₁ (-t))ᵀ.toEuclideanLin
        (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a)⟫_ℝ := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
    change dotProduct _ ((kolmogorovExp B₁₁ (-t)).mulVec x.ofLp) =
      dotProduct ((kolmogorovExp B₁₁ (-t))ᵀ.mulVec _) x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hinner, htr, inner_single_zero_right]

private lemma inner_kolmogorovExp_diffMatrix_single_zero (t c : ℝ) :
    ⟪(kolmogorovExp B₁₁ t * kolmogorovDiffMatrix (m := m₁₁) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (kolmogorovExp B₁₁ t)ᵀ).toEuclideanLin
        (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) c),
      EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) c⟫_ℝ = c ^ 2 := by
  rw [inner_kolmogorovExp_diffMatrix_eq, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    kolmogorovBlockProd_zero, Matrix.toLpLin_one, LinearMap.id_apply,
    kolmogorovBlock_zero_single_zero, kolmogorovBlock_one_single_zero, map_zero, smul_zero,
    add_zero]
  exact kolmogorovNormA0Sq_one_single c

private lemma inner_kolmogorovForwardCov_single_zero (t a : ℝ) :
    ⟪(kolmogorovForwardCov (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ t).toEuclideanLin
        (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a),
      EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a⟫_ℝ = t * a ^ 2 := by
  rw [inner_kolmogorovForwardCov_eq_integral]
  simp_rw [inner_kolmogorovExp_diffMatrix_single_zero]
  simp

private lemma charFun_kolmogorovMeasure_single_zero {t : ℝ} (ht : 0 ≤ t) (a : ℝ)
    (x : KolmogorovSpace m₁₁) :
    ∫ y, Complex.exp (((a * y.ofLp ⟨0, 0⟩ : ℝ) : ℂ) * Complex.I)
      ∂(kolmogorovMeasure (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ t x) =
    Complex.exp ((-(t * a ^ 2 / 2) : ℝ) + ((a * x.ofLp ⟨0, 0⟩ : ℝ) : ℂ) * Complex.I) := by
  let ξ : KolmogorovSpace m₁₁ := EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) a
  have hfun : (fun y : KolmogorovSpace m₁₁ ↦
        Complex.exp (((a * y.ofLp ⟨0, 0⟩ : ℝ) : ℂ) * Complex.I)) =
      fun y ↦ Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I) := by
    ext y; rw [inner_single_zero_right]
  rw [hfun, ← charFun_apply, charFun_kolmogorovMeasure posDef_one_fin1 rank_B₁₁ ht x ξ,
    inner_kolmogorovExp_neg_single_zero, inner_kolmogorovForwardCov_single_zero]
  congr 1; push_cast; ring

private lemma integrable_exp_coord0 (t a : ℝ) (x : KolmogorovSpace m₁₁) :
    Integrable (fun y : KolmogorovSpace m₁₁ ↦
        Complex.exp (((a * y.ofLp ⟨0, 0⟩ : ℝ) : ℂ) * Complex.I))
      (kolmogorovMeasure (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ t x) := by
  have := isProbabilityMeasure_kolmogorovMeasure posDef_one_fin1 rank_B₁₁ t x
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  exact (by fun_prop : Continuous fun y : KolmogorovSpace m₁₁ ↦
    Complex.exp (((a * coord0 y : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable

private lemma kolmogorovSemigroup_sin_coord0 {t : ℝ} (ht : 0 ≤ t) (a : ℝ)
    (x : KolmogorovSpace m₁₁) :
    kolmogorovSemigroup (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ t
      (fun y ↦ Real.sin (a * y.ofLp ⟨0, 0⟩)) x =
    Real.exp (-(t * a ^ 2 / 2)) * Real.sin (a * x.ofLp ⟨0, 0⟩) := by
  rw [kolmogorovSemigroup_apply]
  have him := Complex.imCLM.integral_comp_comm (integrable_exp_coord0 t a x)
  have hfun : (fun y : KolmogorovSpace m₁₁ ↦
        Complex.imCLM (Complex.exp (((a * y.ofLp ⟨0, 0⟩ : ℝ) : ℂ) * Complex.I))) =
      fun y ↦ Real.sin (a * y.ofLp ⟨0, 0⟩) := funext fun y ↦ Complex.exp_ofReal_mul_I_im _
  rw [← hfun, him, charFun_kolmogorovMeasure_single_zero ht a x]
  change (Complex.exp _).im = _
  rw [Complex.exp_im]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_add]

private lemma kolmogorovSemigroup_cos_coord0 {t : ℝ} (ht : 0 ≤ t) (a : ℝ)
    (x : KolmogorovSpace m₁₁) :
    kolmogorovSemigroup (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ t
      (fun y ↦ Real.cos (a * y.ofLp ⟨0, 0⟩)) x =
    Real.exp (-(t * a ^ 2 / 2)) * Real.cos (a * x.ofLp ⟨0, 0⟩) := by
  rw [kolmogorovSemigroup_apply]
  have hre := Complex.reCLM.integral_comp_comm (integrable_exp_coord0 t a x)
  have hfun : (fun y : KolmogorovSpace m₁₁ ↦
        Complex.reCLM (Complex.exp (((a * y.ofLp ⟨0, 0⟩ : ℝ) : ℂ) * Complex.I))) =
      fun y ↦ Real.cos (a * y.ofLp ⟨0, 0⟩) := funext fun y ↦ Complex.exp_ofReal_mul_I_re _
  rw [← hfun, hre, charFun_kolmogorovMeasure_single_zero ht a x]
  change (Complex.exp _).re = _
  rw [Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_add]

private lemma kolmogorovSemigroup_affine_sin_coord0 (a b : ℝ) :
    kolmogorovSemigroup (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ 1
      (fun y : KolmogorovSpace m₁₁ ↦ a + b * Real.sin (y.ofLp ⟨0, 0⟩)) =
    fun x : KolmogorovSpace m₁₁ ↦
      a + b * Real.exp (-(1 / 2 : ℝ)) * Real.sin (x.ofLp ⟨0, 0⟩) := by
  ext x
  have := isProbabilityMeasure_kolmogorovMeasure posDef_one_fin1 rank_B₁₁ 1 x
  have hsin_int : Integrable (fun y : KolmogorovSpace m₁₁ ↦ b * Real.sin (y.ofLp ⟨0, 0⟩))
      (kolmogorovMeasure (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ 1 x) :=
    Integrable.of_bound
      (by fun_prop : Continuous fun y : KolmogorovSpace m₁₁ ↦ b * Real.sin (coord0 y)
        ).aestronglyMeasurable |b|
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one _))
  rw [kolmogorovSemigroup_add _ _ (integrable_const a) hsin_int,
    kolmogorovSemigroup_const posDef_one_fin1 rank_B₁₁, kolmogorovSemigroup_const_mul]
  have hsin1 := kolmogorovSemigroup_sin_coord0 zero_le_one 1 x
  simp only [one_mul, one_pow] at hsin1
  rw [hsin1]
  ring

private lemma kolmogorovSemigroup_mul_sin_sq_coord0_zero (b : ℝ) :
    kolmogorovSemigroup (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ 1
      (fun y ↦ (b * Real.sin (y.ofLp ⟨0, 0⟩)) ^ 2) 0 = b ^ 2 * (1 - Real.exp (-2)) / 2 := by
  have := isProbabilityMeasure_kolmogorovMeasure posDef_one_fin1 rank_B₁₁ 1 0
  have htrig : (fun y : KolmogorovSpace m₁₁ ↦ (b * Real.sin (y.ofLp ⟨0, 0⟩)) ^ 2) =
      fun y ↦ (b ^ 2 / 2) * (1 - Real.cos (2 * y.ofLp ⟨0, 0⟩)) := by
    ext y
    have hcos := Real.cos_two_mul (y.ofLp ⟨0, 0⟩)
    have hsc := Real.sin_sq_add_cos_sq (y.ofLp ⟨0, 0⟩)
    nlinarith
  have hcos_int : Integrable (fun y : KolmogorovSpace m₁₁ ↦ Real.cos (2 * y.ofLp ⟨0, 0⟩))
      (kolmogorovMeasure (1 : Matrix (Fin 1) (Fin 1) ℝ) B₁₁ 1 0) :=
    Integrable.of_bound
      (by fun_prop : Continuous fun y : KolmogorovSpace m₁₁ ↦ Real.cos (2 * coord0 y)
        ).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  rw [htrig, kolmogorovSemigroup_const_mul,
    kolmogorovSemigroup_sub _ _ (integrable_const 1) hcos_int,
    kolmogorovSemigroup_const posDef_one_fin1 rank_B₁₁,
    kolmogorovSemigroup_cos_coord0 zero_le_one 2 0]
  norm_num
  ring

private lemma lipschitzWith_affine_sin_coord0 (a b : ℝ) :
    LipschitzWith ⟨|b|, abs_nonneg b⟩
      (fun y : KolmogorovSpace m₁₁ ↦ a + b * Real.sin (y.ofLp ⟨0, 0⟩)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  have hsin : |Real.sin (x.ofLp ⟨0, 0⟩) - Real.sin (y.ofLp ⟨0, 0⟩)| ≤
      |x.ofLp ⟨0, 0⟩ - y.ofLp ⟨0, 0⟩| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x.ofLp ⟨0, 0⟩) (y.ofLp ⟨0, 0⟩)
  have hcoord : |x.ofLp ⟨0, 0⟩ - y.ofLp ⟨0, 0⟩| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    simpa [WithLp.ofLp_sub] using PiLp.norm_apply_le (x - y) (⟨0, 0⟩ : KolmogorovIndex m₁₁)
  exact mul_le_mul_of_nonneg_left (hsin.trans hcoord) (abs_nonneg b)

private lemma contDiff_affine_sin_coord0 (n : WithTop ℕ∞) (a b : ℝ) :
    ContDiff ℝ n (fun y : KolmogorovSpace m₁₁ ↦ a + b * Real.sin (y.ofLp ⟨0, 0⟩)) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp coord0.contDiff))

end ErrataHelpers

/-! ### Counterexamples for Source Discrepancies 1–4 -/

section Counterexamples

/-- **Source Erratum 1** (`\eqref{ABM}` line 91 vs. `\eqref{C-M}` line 101 and Theorem 3.6
`Liou3`, line 591 of `main.tex`): assuming only positive
semidefiniteness of $A_0$ together with full column rank $\mathrm{rank}(B_1) = m_1$ permits
$A_0 = 0$, for which $\mathcal{C}(t) = 0$ is not positive definite for any $t > 0$ and the
non-constant smooth positive bounded function $u(x) = 2 + \sin(x_1)$ satisfies
$\mathcal{L} u \equiv 0$. -/
theorem erratum_1_posSemidef_counterexample :
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ := 0
    let B : ∀ k : Fin 1, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ := fun _ ↦ 1
    let u : KolmogorovSpace m → ℝ := fun x ↦ 2 + Real.sin (x.ofLp ⟨0, 0⟩)
    A₀.PosSemidef ∧
      (∀ k : Fin 1, (B k).rank = m k.succ) ∧
      (∀ t > 0, ¬ (kolmogorovCov A₀ B t).PosDef) ∧
      ContDiff ℝ ∞ u ∧ (∀ x, 0 < u x) ∧ (∀ x, u x ≤ 3) ∧
      (∀ x, kolmogorovOp A₀ B u x = 0) ∧ ¬ (∀ x y, u x = u y) := by
  intro m A₀ B u
  have hu_eq : u = fun y : KolmogorovSpace m₁₁ ↦ 2 + 1 * Real.sin (y.ofLp ⟨0, 0⟩) := by
    ext y; simp [u]
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq]; exact contDiff_affine_sin_coord0 ∞ 2 1
  refine ⟨Matrix.PosSemidef.zero, rank_B₁₁, ?_, hu_cd, ?_, ?_, ?_, ?_⟩
  · intro t _ hpd
    have hdiff : kolmogorovDiffMatrix (m := m) A₀ = 0 := by
      ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      by_cases h₁ : k₁ = 0 <;> by_cases h₂ : k₂ = 0
      · subst h₁; subst h₂; simp [A₀]
      all_goals simp [kolmogorovDiffMatrix_def, h₁, h₂]
    have hcov : kolmogorovCov A₀ B t = 0 := by rw [kolmogorovCov_def, hdiff]; simp
    rw [hcov] at hpd
    have hv : Pi.single (M := fun _ : KolmogorovIndex m ↦ ℝ) ⟨0, 0⟩ (1 : ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, 0⟩
      simp at this
    have hpos := hpd.dotProduct_mulVec_pos hv
    simp at hpos
  · intro x; linarith [Real.neg_one_le_sin (x.ofLp ⟨0, 0⟩)]
  · intro x; linarith [Real.sin_le_one (x.ofLp ⟨0, 0⟩)]
  · intro x
    rw [kolmogorovOp_eq_fderiv A₀ B (hu_cd.of_le (by simp)) x, hu_eq,
      gradient_affine_sin_coord0, kolmogorovDriftMatrix_single_zero, inner_zero_right]
    simp [A₀]
  · intro hconst
    have hEq := hconst 0 (EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m) (Real.pi / 2))
    simp [u, EuclideanSpace.single, Real.sin_pi_div_two] at hEq

/-- **Source Erratum 2** (Corollary `BEln-cor-3`, `\eqref{zero-t2-3}`, line 438 of
`main.tex`): the printed reverse logarithmic Bakry–Émery
inequality contains $\nabla P_t f$ instead of $\nabla \ln P_t f$ on the left-hand side. For
$m = (1, 1)$, $A_0 = 1$, $B_1 = 1$, and $f(x) = 2(2 + \sin(x_1))$, $f$ satisfies all regularity,
positivity, boundedness, Lipschitz, and bounded-Hessian hypotheses, yet at $t = 1$, $x = 0$ the
printed inequality fails strictly ($2 P_1(f \Gamma(\ln f))(0) \le 2 < 16 e^{-1} =
P_1 f(0) \langle E(1) A E(1)^* \nabla P_1 f(0), \nabla P_1 f(0) \rangle$). -/
theorem erratum_2_belncor3_counterexample :
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ := 1
    let B : ∀ k : Fin 1, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ := fun _ ↦ 1
    let f : KolmogorovSpace m → ℝ := fun x ↦ 2 * (2 + Real.sin (x.ofLp ⟨0, 0⟩))
    A₀.PosDef ∧
      (∀ k : Fin 1, (B k).rank = m k.succ) ∧
      ContDiff ℝ 2 f ∧
      (∀ x, 0 < f x) ∧
      (∃ K, LipschitzWith K f) ∧
      (∃ M, ∀ x, |f x| ≤ M) ∧
      (∃ M₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) ∧
      2 * kolmogorovSemigroup A₀ B 1
        (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) 0 <
        kolmogorovSemigroup A₀ B 1 f 0 *
          ⟪(kolmogorovExp B 1 * kolmogorovDiffMatrix A₀ *
            (kolmogorovExp B 1)ᵀ).toEuclideanLin
              (gradient (kolmogorovSemigroup A₀ B 1 f) 0),
            gradient (kolmogorovSemigroup A₀ B 1 f) 0⟫_ℝ := by
  intro m A₀ B f
  have hf_eq : f = fun y : KolmogorovSpace m₁₁ ↦ 4 + 2 * Real.sin (y.ofLp ⟨0, 0⟩) := by
    ext y; dsimp only [f]; ring
  have hf_cd : ContDiff ℝ 2 f := by rw [hf_eq]; exact contDiff_affine_sin_coord0 2 4 2
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by
    dsimp only [f]; linarith [Real.neg_one_le_sin (x.ofLp ⟨0, 0⟩)]
  refine ⟨posDef_one_fin1, rank_B₁₁, hf_cd, hf_pos, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨|2|, abs_nonneg _⟩, ?_⟩
    rw [hf_eq]; exact lipschitzWith_affine_sin_coord0 4 2
  · refine ⟨6, fun x ↦ ?_⟩
    rw [abs_of_pos (hf_pos x)]; dsimp only [f]; linarith [Real.sin_le_one (x.ofLp ⟨0, 0⟩)]
  · refine ⟨2, fun x ↦ ?_⟩
    let g : ℝ → ℝ := fun u ↦ 4 + 2 * Real.sin u
    have hg_cd : ContDiff ℝ 2 g := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
    have hcomp : f = g ∘ coord0 := by
      ext y; dsimp only [f, g, Function.comp_apply, coord0_apply]; ring
    rw [hcomp, coord0.iteratedFDeriv_comp_right hg_cd x (i := 2) le_rfl]
    have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ 2 g (coord0 x)) (fun _ : Fin 2 ↦ coord0)
    have hprod : ∏ _i : Fin 2, ‖coord0‖ ≤ 1 := by
      simp only [Fin.prod_univ_two]; nlinarith [opNorm_coord0_le_one, norm_nonneg coord0]
    have hd1 : deriv g = fun u ↦ 2 * Real.cos u :=
      funext fun u ↦ (((Real.hasDerivAt_sin u).const_mul 2).const_add 4).deriv
    have hd2 : iteratedDeriv 2 g (coord0 x) = -2 * Real.sin (coord0 x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      linarith [((Real.hasDerivAt_cos (coord0 x)).const_mul 2).deriv]
    have hng : ‖iteratedFDeriv ℝ 2 g (coord0 x)‖ ≤ 2 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd2, Real.norm_eq_abs, abs_mul]
      have h2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [h2]; linarith [Real.abs_sin_le_one (coord0 x)]
    calc ‖(iteratedFDeriv ℝ 2 g (coord0 x)).compContinuousLinearMap fun _ ↦ coord0‖
        ≤ ‖iteratedFDeriv ℝ 2 g (coord0 x)‖ * ∏ _i : Fin 2, ‖coord0‖ := hle
      _ ≤ 2 * 1 := mul_le_mul hng hprod (by positivity) (by norm_num)
      _ = 2 := mul_one 2
  · have hlhs : 2 * kolmogorovSemigroup A₀ B 1
        (fun y ↦ f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y) 0 ≤ 2 := by
      have hbd : ∀ y : KolmogorovSpace m₁₁,
          |f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y| ≤ 1 := fun y ↦ by
        have hpos_s : 0 < 2 + Real.sin (y.ofLp ⟨0, 0⟩) := by
          linarith [Real.neg_one_le_sin (y.ofLp ⟨0, 0⟩)]
        have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (2 * (2 + Real.sin u)))
            (Real.cos (y.ofLp ⟨0, 0⟩) / (2 + Real.sin (y.ofLp ⟨0, 0⟩))) (y.ofLp ⟨0, 0⟩) := by
          have h1 : HasDerivAt (fun u : ℝ ↦ 2 * (2 + Real.sin u))
              (2 * Real.cos (y.ofLp ⟨0, 0⟩)) (y.ofLp ⟨0, 0⟩) :=
            ((Real.hasDerivAt_sin (y.ofLp ⟨0, 0⟩)).const_add 2).const_mul 2
          refine (h1.log (by linarith)).congr_deriv ?_
          field_simp [hpos_s.ne']
        have hgrad : gradient (fun z ↦ Real.log (f z)) y =
            EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁)
              (Real.cos (y.ofLp ⟨0, 0⟩) / (2 + Real.sin (y.ofLp ⟨0, 0⟩))) :=
          gradient_comp_coord0 hderiv
        have hval : f y * kolmogorovGamma A₀ (fun z ↦ Real.log (f z)) y =
            (Real.cos (y.ofLp ⟨0, 0⟩)) ^ 2 / (2 + Real.sin (y.ofLp ⟨0, 0⟩)) := by
          rw [kolmogorovGamma_apply, kolmogorovBlockGrad_apply, hgrad,
            kolmogorovBlock_zero_single_zero, kolmogorovNormA0Sq_one_single]
          dsimp only [f]; field_simp [hpos_s.ne']
        rw [hval, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos_s.le), div_le_one hpos_s]
        have hcos2 : (Real.cos (y.ofLp ⟨0, 0⟩)) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (y.ofLp ⟨0, 0⟩), sq_nonneg (Real.sin (y.ofLp ⟨0, 0⟩))]
        linarith [Real.neg_one_le_sin (y.ofLp ⟨0, 0⟩)]
      have hsem := abs_kolmogorovSemigroup_le (A₀ := A₀) (B := B)
        posDef_one_fin1 rank_B₁₁ (t := 1) (x := 0) hbd
      linarith [(abs_le.mp hsem).2]
    have hPf : kolmogorovSemigroup A₀ B 1 f =
        fun x : KolmogorovSpace m₁₁ ↦
          4 + 2 * Real.exp (-(1 / 2 : ℝ)) * Real.sin (x.ofLp ⟨0, 0⟩) := by
      rw [hf_eq]; exact kolmogorovSemigroup_affine_sin_coord0 4 2
    have hPf0 : kolmogorovSemigroup A₀ B 1 f 0 = 4 := by rw [hPf]; simp
    have hgradPf0 : gradient (kolmogorovSemigroup A₀ B 1 f) 0 =
        EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) (2 * Real.exp (-(1 / 2 : ℝ))) := by
      rw [hPf, gradient_affine_sin_coord0]; simp
    have hrhs : kolmogorovSemigroup A₀ B 1 f 0 *
        ⟪(kolmogorovExp B 1 * kolmogorovDiffMatrix A₀ * (kolmogorovExp B 1)ᵀ).toEuclideanLin
            (gradient (kolmogorovSemigroup A₀ B 1 f) 0),
          gradient (kolmogorovSemigroup A₀ B 1 f) 0⟫_ℝ = 16 * Real.exp (-1) := by
      rw [hPf0, hgradPf0, inner_kolmogorovExp_diffMatrix_single_zero]
      have hexp : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
        rw [sq, ← Real.exp_add]; norm_num
      calc 4 * (2 * Real.exp (-(1 / 2 : ℝ))) ^ 2
          = 16 * (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by ring
        _ = 16 * Real.exp (-1) := by rw [hexp]
    rw [hrhs]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) hexp1
    linarith

/-- **Source Erratum 3** (right Poincaré block expansion, lines 479–482 of
`main.tex`): the printed block expansion omits the square on
$\|\prod_{j=1}^k B_j \nabla^{(k+1)} f\|_{A_0}$. For $m = (1, 1)$, $A_0 = 1$, $B_1 = 1$, and
$f(x) = 4 \sin(x_1)$, $f$ is $C^1$, bounded, and globally Lipschitz, yet at $t = 1$, $x = 0$
the printed upper bound is at most $4$ while the variance equals $8(1 - e^{-2}) > 6$. -/
theorem erratum_3_poincare_block_counterexample :
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ := 1
    let B : ∀ k : Fin 1, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ := fun _ ↦ 1
    let f : KolmogorovSpace m → ℝ := fun x ↦ 4 * Real.sin (x.ofLp ⟨0, 0⟩)
    A₀.PosDef ∧
      (∀ k : Fin 1, (B k).rank = m k.succ) ∧
      ContDiff ℝ 1 f ∧
      (∃ K, LipschitzWith K f) ∧
      (∃ M, ∀ x, |f x| ≤ M) ∧
      (∑ k : Fin 2,
        ((1 : ℝ) ^ (2 * k.1 + 1) / ((Nat.factorial k.1 : ℝ) ^ 2 * (2 * k.1 + 1))) *
          kolmogorovSemigroup A₀ B 1
            (fun y ↦ kolmogorovNormA0 A₀
              ((kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) 0) +
        2 * (∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
          if k₁.1 < k₂.1 then
            ((1 : ℝ) ^ (k₁.1 + k₂.1 + 1) /
              ((Nat.factorial k₁.1 : ℝ) * (Nat.factorial k₂.1 : ℝ) * (k₁.1 + k₂.1 + 1))) *
              kolmogorovSemigroup A₀ B 1
                (fun y ↦ ⟪A₀.toEuclideanLin
                  ((kolmogorovBlockProd B k₁).toEuclideanLin (kolmogorovBlockGrad k₁ f y)),
                  (kolmogorovBlockProd B k₂).toEuclideanLin (kolmogorovBlockGrad k₂ f y)⟫_ℝ) 0
          else 0) <
      kolmogorovSemigroup A₀ B 1 (fun y ↦ (f y) ^ 2) 0 -
        (kolmogorovSemigroup A₀ B 1 f 0) ^ 2 := by
  intro m A₀ B f
  have hf_eq : f = fun y : KolmogorovSpace m₁₁ ↦ 0 + 4 * Real.sin (y.ofLp ⟨0, 0⟩) := by
    ext y; simp [f]
  have hf_cd : ContDiff ℝ 1 f := by rw [hf_eq]; exact contDiff_affine_sin_coord0 1 0 4
  refine ⟨posDef_one_fin1, rank_B₁₁, hf_cd, ?_, ?_, ?_⟩
  · refine ⟨⟨|4|, abs_nonneg _⟩, ?_⟩
    rw [hf_eq]; exact lipschitzWith_affine_sin_coord0 0 4
  · refine ⟨4, fun x ↦ ?_⟩
    dsimp only [f]; rw [abs_mul]
    have h4 : |(4 : ℝ)| = 4 := by norm_num
    rw [h4]; linarith [Real.abs_sin_le_one (x.ofLp ⟨0, 0⟩)]
  · have hgrad (y : KolmogorovSpace m₁₁) : gradient f y =
        EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁) (4 * Real.cos (y.ofLp ⟨0, 0⟩)) := by
      rw [hf_eq]; exact gradient_affine_sin_coord0 0 4 y
    have hg0 (y : KolmogorovSpace m₁₁) : kolmogorovBlockGrad 0 f y =
        EuclideanSpace.single (0 : Fin 1) (4 * Real.cos (y.ofLp ⟨0, 0⟩)) := by
      rw [kolmogorovBlockGrad_apply, hgrad, kolmogorovBlock_zero_single_zero]
    have hg1 (y : KolmogorovSpace m₁₁) : kolmogorovBlockGrad 1 f y = 0 := by
      rw [kolmogorovBlockGrad_apply, hgrad, kolmogorovBlock_one_single_zero]
    have hlhs :
        (∑ k : Fin 2,
          ((1 : ℝ) ^ (2 * k.1 + 1) / ((Nat.factorial k.1 : ℝ) ^ 2 * (2 * k.1 + 1))) *
            kolmogorovSemigroup A₀ B 1
              (fun y ↦ kolmogorovNormA0 A₀
                ((kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlockGrad k f y))) 0) +
          2 * (∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
            if k₁.1 < k₂.1 then
              ((1 : ℝ) ^ (k₁.1 + k₂.1 + 1) /
                ((Nat.factorial k₁.1 : ℝ) * (Nat.factorial k₂.1 : ℝ) * (k₁.1 + k₂.1 + 1))) *
                kolmogorovSemigroup A₀ B 1
                  (fun y ↦ ⟪A₀.toEuclideanLin
                    ((kolmogorovBlockProd B k₁).toEuclideanLin (kolmogorovBlockGrad k₁ f y)),
                    (kolmogorovBlockProd B k₂).toEuclideanLin (kolmogorovBlockGrad k₂ f y)⟫_ℝ) 0
            else 0) ≤ 4 := by
      have hzero : kolmogorovSemigroup A₀ B 1 (fun _ ↦ (0 : ℝ)) 0 = 0 := by
        rw [kolmogorovSemigroup_apply, integral_zero]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, lt_self_iff_false, Nat.zero_lt_one, Nat.not_lt_zero, ↓reduceIte,
        kolmogorovBlockProd_zero, Matrix.toLpLin_one, LinearMap.id_apply, hg0, hg1, map_zero,
        kolmogorovNormA0_zero, inner_zero_right, hzero]
      have hbd : ∀ y : KolmogorovSpace m₁₁, |kolmogorovNormA0 A₀
          (EuclideanSpace.single (0 : Fin 1) (4 * Real.cos (y.ofLp ⟨0, 0⟩)))| ≤ 4 := fun y ↦ by
        rw [kolmogorovNormA0_one_single, abs_abs, abs_mul]
        have h4 : |(4 : ℝ)| = 4 := by norm_num
        rw [h4]; linarith [Real.abs_cos_le_one (y.ofLp ⟨0, 0⟩)]
      have hsem := abs_kolmogorovSemigroup_le (A₀ := A₀) (B := B)
        posDef_one_fin1 rank_B₁₁ (t := 1) (x := 0) hbd
      have hle := (abs_le.mp hsem).2
      norm_num
      linarith
    have hPf0 : kolmogorovSemigroup A₀ B 1 f 0 = 0 := by
      rw [hf_eq, kolmogorovSemigroup_affine_sin_coord0]; simp
    have hPf2 : kolmogorovSemigroup A₀ B 1 (fun y ↦ (f y) ^ 2) 0 = 8 * (1 - Real.exp (-2)) := by
      dsimp only [f, A₀, B]
      rw [kolmogorovSemigroup_mul_sin_sq_coord0_zero 4]
      ring
    rw [hPf2, hPf0]
    have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hinv : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp2
    linarith

/-- **Source Erratum 4** (reverse Poincaré block expansion, lines 483–487 of
`main.tex`): the printed block expansion omits the square on
$\|\prod_{j=1}^k B_j \nabla^{(k+1)} P_t f\|_{A_0}$. For $m = (1, 1)$, $A_0 = 1$, $B_1 = 1$, and
$f(x) = \frac{1}{4}\sin(x_1)$, $f$ is $C^1$, bounded, and globally Lipschitz, yet at $t = 1$,
$x = 0$ the variance is $(1 - e^{-2})/32 < 1/32$ while the printed lower bound equals
$\frac{1}{4} e^{-1/2} > 1/8$. -/
theorem erratum_4_reverse_poincare_block_counterexample :
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ := 1
    let B : ∀ k : Fin 1, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ := fun _ ↦ 1
    let f : KolmogorovSpace m → ℝ := fun x ↦ (1 / 4 : ℝ) * Real.sin (x.ofLp ⟨0, 0⟩)
    A₀.PosDef ∧
      (∀ k : Fin 1, (B k).rank = m k.succ) ∧
      ContDiff ℝ 1 f ∧
      (∃ K, LipschitzWith K f) ∧
      (∃ M, ∀ x, |f x| ≤ M) ∧
      kolmogorovSemigroup A₀ B 1 (fun y ↦ (f y) ^ 2) 0 -
        (kolmogorovSemigroup A₀ B 1 f 0) ^ 2 <
      (∑ k : Fin 2,
        ((1 : ℝ) ^ (2 * k.1 + 1) / ((Nat.factorial k.1 : ℝ) ^ 2 * (2 * k.1 + 1))) *
          kolmogorovNormA0 A₀
            ((kolmogorovBlockProd B k).toEuclideanLin
              (kolmogorovBlockGrad k (kolmogorovSemigroup A₀ B 1 f) 0))) +
        2 * (∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
          if k₁.1 < k₂.1 then
            (((-1 : ℝ) ^ (k₁.1 + k₂.1) * (1 : ℝ) ^ (k₁.1 + k₂.1 + 1)) /
              ((Nat.factorial k₁.1 : ℝ) * (Nat.factorial k₂.1 : ℝ) * (k₁.1 + k₂.1 + 1))) *
              ⟪A₀.toEuclideanLin
                ((kolmogorovBlockProd B k₁).toEuclideanLin
                  (kolmogorovBlockGrad k₁ (kolmogorovSemigroup A₀ B 1 f) 0)),
                (kolmogorovBlockProd B k₂).toEuclideanLin
                  (kolmogorovBlockGrad k₂ (kolmogorovSemigroup A₀ B 1 f) 0)⟫_ℝ
          else 0) := by
  intro m A₀ B f
  have hf_eq : f = fun y : KolmogorovSpace m₁₁ ↦ 0 + (1 / 4 : ℝ) * Real.sin (y.ofLp ⟨0, 0⟩) := by
    ext y; simp [f]
  have hf_cd : ContDiff ℝ 1 f := by rw [hf_eq]; exact contDiff_affine_sin_coord0 1 0 (1 / 4)
  refine ⟨posDef_one_fin1, rank_B₁₁, hf_cd, ?_, ?_, ?_⟩
  · refine ⟨⟨|(1 / 4 : ℝ)|, abs_nonneg _⟩, ?_⟩
    rw [hf_eq]; exact lipschitzWith_affine_sin_coord0 0 (1 / 4)
  · refine ⟨1 / 4, fun x ↦ ?_⟩
    dsimp only [f]; rw [abs_mul]
    have h4 : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
    rw [h4]; linarith [Real.abs_sin_le_one (x.ofLp ⟨0, 0⟩)]
  · have hPf : kolmogorovSemigroup A₀ B 1 f =
        fun x : KolmogorovSpace m₁₁ ↦
          0 + (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) * Real.sin (x.ofLp ⟨0, 0⟩) := by
      rw [hf_eq]; exact kolmogorovSemigroup_affine_sin_coord0 0 (1 / 4)
    have hPf0 : kolmogorovSemigroup A₀ B 1 f 0 = 0 := by rw [hPf]; simp
    have hPf2 : kolmogorovSemigroup A₀ B 1 (fun y ↦ (f y) ^ 2) 0 =
        (1 - Real.exp (-2)) / 32 := by
      dsimp only [f, A₀, B]
      rw [kolmogorovSemigroup_mul_sin_sq_coord0_zero (1 / 4)]
      ring
    have hgradPf0 : gradient (kolmogorovSemigroup A₀ B 1 f) 0 =
        EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁₁)
          ((1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))) := by
      rw [hPf, gradient_affine_sin_coord0]; simp
    have hg0 : kolmogorovBlockGrad 0 (kolmogorovSemigroup A₀ B 1 f) 0 =
        EuclideanSpace.single (0 : Fin 1) ((1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))) := by
      rw [kolmogorovBlockGrad_apply, hgradPf0, kolmogorovBlock_zero_single_zero]
    have hg1 : kolmogorovBlockGrad 1 (kolmogorovSemigroup A₀ B 1 f) 0 = 0 := by
      rw [kolmogorovBlockGrad_apply, hgradPf0, kolmogorovBlock_one_single_zero]
    rw [hPf2, hPf0]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, lt_self_iff_false, Nat.zero_lt_one, Nat.not_lt_zero, ↓reduceIte,
      kolmogorovBlockProd_zero, Matrix.toLpLin_one, LinearMap.id_apply, hg0, hg1, map_zero,
      kolmogorovNormA0_zero, inner_zero_right]
    rw [kolmogorovNormA0_one_single,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos _))]
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hinv : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      simpa [one_div] using inv_strictAnti₀ (Real.exp_pos (1 / 2 : ℝ)) hexp_half
    have hpos_m2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
    norm_num
    linarith

end Counterexamples

end Papers.arxiv_2411_13788
