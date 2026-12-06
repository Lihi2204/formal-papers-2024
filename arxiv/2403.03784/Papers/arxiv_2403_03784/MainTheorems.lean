/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity
public import PaperLib.Analysis.PDE.NormalizedPLaplace.WeakJacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_03784.CaccioppoliPointwise
public import Papers.arxiv_2403_03784.Defs
public import Papers.arxiv_2403_03784.HigherIntegrability

import PaperLib.Analysis.PDE.NormalizedPLaplace.HessianAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2403_03784.Approximation
import Papers.arxiv_2403_03784.WeakCompactness
import Papers.arxiv_2403_03784.WeakGluing

/-!
# Quantitative Second-Order Sobolev Regularity Theorems for Normalized $p(\cdot)$-Laplace Equations

Establishes the quantitative $W^{1, 2 + \delta}_{\mathrm{loc}}$ higher-integrability lemma of
Section 4 and the four main regularity theorems of Section 1 in Wang–Zhou (`arXiv:2403.03784v1`),
together with non-constant variable-exponent witnesses in dimensions $n = 2$ and $n = 3$:

* `lem4_1_higher_integrability`: quantitative $W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ higher
  integrability and concentric-ball reverse-Hölder estimate for $\|\nabla u\|^\beta \nabla u$.
* `thm1_1_homogeneous_dim2`: planar ($n = 2$) $W^{1, 2}_{\mathrm{loc}}(\Omega)$ and
  $W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ regularity, $W^{2, 2}_{\mathrm{loc}}(\Omega)$ Hessian
  integrability, conjugate-gradient planar quasiregularity, and homogeneous reverse-Hölder bounds.
* `thm1_2_homogeneous_dim_ge3`: higher-dimensional ($n \ge 3$)
  $W^{2, 2}_{\mathrm{loc}}(\Omega_n^\ast)$ and $W^{2, 2 + \delta}_{\mathrm{loc}}(U)$ regularity on
  the subcritical locus $\Omega_n^\ast$, pointwise $\sigma_2$ inequalities, and power-gradient
  regularity for $\beta > \beta_\star(n, p_+^U)$.
* `thm1_3_inhomogeneous_dim2` and `thm1_4_inhomogeneous_dim_ge3`: planar ($n = 2$) and
  higher-dimensional ($n \ge 3$) quantitative second-order Sobolev regularity for inhomogeneous
  equations $-\Delta^N_{p(\cdot)} u = f$ with continuous $f \in C^0(\Omega)$.
* `nonvacuity_homogeneous_variable_exponent` and `nonvacuity_inhomogeneous_variable_exponent`:
  non-constant variable-exponent witnesses instantiating all hypotheses and conclusions in
  dimensions $n = 2$ and $n = 3$.

## Main declarations

* `Papers.arxiv_2403_03784.lem4_1_higher_integrability`,
  `Papers.arxiv_2403_03784.thm1_1_homogeneous_dim2`,
  `Papers.arxiv_2403_03784.thm1_2_homogeneous_dim_ge3`,
  `Papers.arxiv_2403_03784.thm1_3_inhomogeneous_dim2`,
  `Papers.arxiv_2403_03784.thm1_4_inhomogeneous_dim_ge3`,
  `Papers.arxiv_2403_03784.nonvacuity_homogeneous_variable_exponent`,
  `Papers.arxiv_2403_03784.nonvacuity_inhomogeneous_variable_exponent`.

## Source correspondence

* Section 1, Theorems 1.1–1.4 (`\eqref{bound3}`, `\eqref{bound2}`, `\eqref{eq4.x1}`,
  `\eqref{bound4}`, `main.tex` L339–489) and Section 4, Lemma 4.1 (`\label{lem4-2}`, `\eqref{xxx1}`,
  `main.tex` L1701–1850) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib
  PaperLib.Curvilinear PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix Matrix.Norms.Frobenius NNReal
  RealInnerProductSpace

noncomputable section

/-! ### Section 4 Higher Integrability and Local Gluing Helpers -/

section HigherIntegrabilityAndGluing

private lemma contDiffOn_and_continuousOn_grad_of_viscositySolution {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) (hf : ContinuousOn f Ω)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    ContDiffOn ℝ 1 u Ω ∧ ContinuousOn (∇ u) Ω := by
  have hu_c1 := contDiffOn_one_of_isNormalizedPLaplaceViscositySolution hn hΩ hp hf hu
  exact ⟨hu_c1,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hu_c1.continuousOn_fderiv_of_isOpen hΩ le_rfl)⟩

/-- Quantitative interior $W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ higher integrability and
concentric-ball reverse-Hölder estimate for the power-weighted gradient
$\|\nabla u\|^\beta \nabla u$ of a viscosity solution $u$ to $-\Delta^N_{p(\cdot)} u = f$ across
any subdomain $U \Subset \Omega$ with $1 < t_- \le p(x) \le t_+$ and
$\beta > \beta_\star(n, t_+)$ ($\beta \ge 0$). -/
theorem lem4_1_higher_integrability {n : ℕ} (hn : 2 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hU : IsSubdomain U Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) (hf : ContinuousOn f Ω)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u)
    {t_minus t_plus β : ℝ} (ht_minus : 1 < t_minus)
    (hpU : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hβ_star : betaStar n t_plus < β) (hβ_nn : 0 ≤ β) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ powerGradient β 0 (∇ u x)
    let δ : ℝ := higherIntegrabilityDelta t_minus t_plus n β
    let C : ℝ := higherIntegrabilityConst t_minus t_plus n β
    MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)),
        0 < R → closedBall z R ⊆ U →
          IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
            (ball z ((1 / 4 : ℝ) * R)) volume ∧
          (⨍ x in ball z ((1 / 4 : ℝ) * R),
            frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
          C * (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ) +
            (⨍ x in ball z ((3 / 4 : ℝ) * R),
              (‖∇ u x‖ ^ β * |f x|) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))) := by
  intro F δ C
  obtain ⟨hF2, hCacc, -⟩ :=
    thm4_1_sobolev_reg_and_sigma2 hn hΩ hU hp hf hu ht_minus hpU hβ_star hβ_nn
  obtain ⟨_, hgrad_cont⟩ :=
    contDiffOn_and_continuousOn_grad_of_viscositySolution hn hΩ.isOpen hp hf hu
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖∇ u x‖ ^ β * |f x|
  have hG_nn : ∀ x, 0 ≤ G x := fun _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) β) (abs_nonneg _)
  have hG_cont : ContinuousOn G Ω :=
    ((Real.continuous_rpow_const hβ_nn).comp_continuousOn hgrad_cont.norm).mul
      (continuous_abs.comp_continuousOn hf)
  have hG_bdd : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
      ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball z R), |G x| ≤ M := fun z R _ hBR ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn
      (hG_cont.mono (hBR.trans hU.subset))
    exact ⟨M, ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
      Real.norm_eq_abs _ ▸ hM x (ball_subset_closedBall hx)⟩
  obtain ⟨hF_hi, hball_hi⟩ := higherIntegrability_of_unnormalized_caccioppoli hn hU.isOpen hF2
    ((hG_cont.mono hU.subset).aestronglyMeasurable hU.isOpen.measurableSet) hG_bdd hCacc
  refine ⟨hF_hi, fun z R c hR hBR ↦ ?_⟩
  obtain ⟨hInt, hEst⟩ := hball_hi z R c hR hBR
  simp_rw [abs_of_nonneg (hG_nn _)] at hEst; exact ⟨hInt, hEst⟩

private lemma memW1pLoc_two_on_open_of_balls {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hf : ContinuousOn f Ω) (hu : IsNormalizedPLaplaceViscositySolution Ω p f u)
    {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_balls : ∀ (z : EuclideanSpace ℝ (Fin n)) {R : ℝ},
      0 < R → closedBall z R ⊆ W → betaStar n (pPlus p (ball z R)) < β) :
    MemW1pLoc volume ⟨W, hW⟩ 2 (fun x ↦ powerGradient β 0 (∇ u x)) := by
  refine memW1pLoc_of_locally (by simp) hW fun z hz ↦ ?_
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW z hz
  have hR : 0 < r / 2 := half_pos hr
  have hBR_W : closedBall z (r / 2) ⊆ W := (closedBall_subset_ball (half_lt_self hr)).trans hrW
  have hsub_Ω := isSubdomain_ball_of_closedBall_subset z hR (hBR_W.trans hWΩ)
  exact ⟨ball z (r / 2), isOpen_ball, mem_ball_self hR, ball_subset_closedBall.trans hBR_W,
    (thm4_1_sobolev_reg_and_sigma2 hn hΩ hsub_Ω hp hf hu
      (one_lt_pMinus_subdomain hΩ.isOpen hsub_Ω hp)
      (fun x hx ↦ mem_Icc_pMinus_pPlus_subdomain hΩ.isOpen hsub_Ω hp hx)
      (hβ_balls z hR hBR_W) hβ_nn).1⟩

private lemma memScalarW2pLoc_two_on_subcritical {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hf : ContinuousOn f Ω) (hu : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    let Ω_star : Set (EuclideanSpace ℝ (Fin n)) := subcriticalNormalizedSet n Ω p
    MemScalarW2pLoc 2 Ω_star u ∧
      MemLpLocOn volume 2 Ω_star (weakJacobianMatrix Ω_star (∇ u)) := by
  intro Ω_star
  have hΩ_star_open := isOpen_subcriticalNormalizedSet hΩ.isOpen (hp.continuousOn hΩ.isOpen)
  have hΩ_star_sub : Ω_star ⊆ Ω := subcriticalNormalizedSet_subset n Ω p
  obtain ⟨hu_c1, _⟩ :=
    contDiffOn_and_continuousOn_grad_of_viscositySolution (by omega) hΩ.isOpen hp hf hu
  have hF0 := memW1pLoc_two_on_open_of_balls (by omega) hΩ hΩ_star_open hΩ_star_sub hp hf hu
    le_rfl fun z {R} hR hBR ↦ (betaStar_pPlus_lt_zero_of_isSubdomain_subcritical hn hΩ.isOpen hp
      (isSubdomain_ball_of_closedBall_subset z hR hBR)).2
  have hF0_eq : (fun x ↦ powerGradient (0 : ℝ) 0 (∇ u x)) = ∇ u := funext fun _ ↦ by simp
  rw [hF0_eq] at hF0
  exact memScalarW2pLoc_of_contDiffOn_and_memW1pLoc hΩ_star_open (hu_c1.mono hΩ_star_sub) hF0

private def conjugateVec2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).comp
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) -
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).comp
      (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

private lemma conjugateVec2CLM_apply (q : EuclideanSpace ℝ (Fin 2)) :
    conjugateVec2CLM q = conjugateVec2 q := by
  ext i
  refine (Fin.forall_fin_two (p := fun j ↦ conjugateVec2CLM q j = conjugateVec2 q j)).mpr
      ⟨?_, ?_⟩ i <;>
    simp [conjugateVec2CLM, innerSL_apply_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.single]

private lemma conjugateVec2_powerGradient_eq {β : ℝ} (q : EuclideanSpace ℝ (Fin 2)) :
    ‖q‖ ^ β • conjugateVec2 q = conjugateVec2 (powerGradient β 0 q) := by
  rw [powerGradient_zero_right, ← conjugateVec2CLM_apply, ← conjugateVec2CLM_apply, map_smul]

private lemma conjugateVec2_memW1pLoc_and_weakJacobian
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : MemW1pLoc volume ⟨W, hW⟩ 2 F) :
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ conjugateVec2 (F x)
    MemW1pLoc volume ⟨W, hW⟩ 2 G ∧
      ∀ᵐ x ∂volume.restrict W,
        frobeniusNorm (weakJacobianMatrix W G x) ^ 2 =
          frobeniusNorm (weakJacobianMatrix W F x) ^ 2 ∧
        Matrix.det (weakJacobianMatrix W G x) = -Matrix.det (weakJacobianMatrix W F x) := by
  intro G
  have hG_w12 : MemW1pLoc volume ⟨W, hW⟩ 2 G := by
    rw [memW1pLoc_iff_forall_w1pVec]
    intro V hVc hVW
    obtain ⟨w_vec, hw_vec⟩ := (memW1pLoc_iff_forall_w1pVec.mp hF) V hVc hVW
    let v : W1pVec volume V 2 2 :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then w_vec 0 else -w_vec 1)
    refine ⟨v, ?_⟩
    have hcoord : ∀ i : Fin 2,
        (fun x ↦ W1pVec.value v x i) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ G x i := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · filter_upwards [W1pVec.value_apply_ae v, W1pVec.value_apply_ae w_vec, hw_vec]
          with x hx1 hx2 hx3
        have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hx3
        rw [hx1 0]
        dsimp only [v, G]
        rw [PiLp.toLp_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ← hx2 0, h0,
          conjugateVec2_apply_zero]
      · filter_upwards [W1pVec.value_apply_ae v, W1pVec.value_apply_ae w_vec,
          W1p.value_neg_ae (w_vec 1), hw_vec] with x hx1 hx2 hneg hx3
        have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hx3
        rw [hx1 1]
        dsimp only [v, G]
        rw [PiLp.toLp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hneg]
        change -W1p.value (w_vec 1) x = conjugateVec2 (F x) 1
        rw [← hx2 1, h1, conjugateVec2_apply_one]
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    exact PiLp.ext hx
  refine ⟨hG_w12, ?_⟩
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_memW1pLoc hW hF
  have hG_eq : G = fun x ↦ conjugateVec2CLM (F x) := funext fun x ↦ (conjugateVec2CLM_apply _).symm
  have hDG : HasWeakFDerivOn volume ⟨W, hW⟩ G (fun x ↦ conjugateVec2CLM.comp (D x)) := by
    rw [hG_eq]; exact hD.clm_comp conjugateVec2CLM
  filter_upwards [weakJacobianMatrix_ae_eq hW hD, weakJacobianMatrix_ae_eq hW hDG] with x hxF hxG
  have hrow0 : ∀ j : Fin 2, weakJacobianMatrix W G x 0 j = weakJacobianMatrix W F x 0 j := fun j ↦
    by rw [hxG, hxF, Matrix.of_apply, Matrix.of_apply, ContinuousLinearMap.comp_apply,
      conjugateVec2CLM_apply, conjugateVec2_apply_zero]
  have hrow1 : ∀ j : Fin 2, weakJacobianMatrix W G x 1 j = -weakJacobianMatrix W F x 1 j := fun j ↦
    by rw [hxG, hxF, Matrix.of_apply, Matrix.of_apply, ContinuousLinearMap.comp_apply,
      conjugateVec2CLM_apply, conjugateVec2_apply_one]
  exact ⟨by simp only [frobeniusNorm_sq, Fin.sum_univ_two, hrow0, hrow1]; ring,
    by simp only [Matrix.det_fin_two, hrow0, hrow1]; ring⟩

private lemma zero_source_term_vanishes {n : ℕ} {β q : ℝ} (hq : 0 < q)
    {z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (⨍ x in ball z r,
      (‖∇ u x‖ ^ β * |(0 : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ q ∂volume) ^ (1 / q) = 0 := by
  have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖∇ u x‖ ^ β * |(0 : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ q) = fun _ ↦ 0 := by
    ext x; simp [Real.zero_rpow hq.ne']
  rw [hzero, setAverage_eq, integral_zero, smul_zero, Real.zero_rpow (one_div_pos.mpr hq).ne']

private lemma norm_powerGradient_sq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ : 0 ≤ β) (q : E) :
    ‖powerGradient β 0 q - 0‖ ^ 2 = ‖q‖ ^ (2 * β + 2) := by
  rw [sub_zero, norm_powerGradient_zero_right (by linarith : -1 < β) q,
    ← Real.rpow_natCast (‖q‖ ^ (β + 1)) 2, ← Real.rpow_mul (norm_nonneg q)]
  congr 1; ring

private lemma homogeneous_subdomain_reg {n : ℕ} (hn : 2 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hU : IsSubdomain U Ω)
    {p u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p 0 u)
    {β : ℝ} (hβ_star : betaStar n (pPlus p U) < β) (hβ_nn : 0 ≤ β) :
    let F := fun x ↦ powerGradient β 0 (∇ u x)
    let δ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) n β
    let C := higherIntegrabilityConst (pMinus p U) (pPlus p U) n β
    MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
      (∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (c : EuclideanSpace ℝ (Fin n)),
        0 < r → closedBall z r ⊆ U →
          IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
            (ball z ((1 / 4 : ℝ) * r)) volume ∧
          (⨍ x in ball z ((1 / 4 : ℝ) * r),
              frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
            C * (1 / r * (⨍ x in ball z ((3 / 4 : ℝ) * r),
              ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ))) ∧
      ∀ᵐ x ∂volume.restrict U,
        frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ≤
          caccioppoliSigma2Const (pMinus p U) (pPlus p U) n β *
            sigma2Matrix (weakJacobianMatrix U F x) := by
  intro F δ C
  have hf0 : ContinuousOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ω := continuousOn_const
  have ht_minus := one_lt_pMinus_subdomain hΩ.isOpen hU hp
  have hpU := fun x (hx : x ∈ U) ↦ mem_Icc_pMinus_pPlus_subdomain hΩ.isOpen hU hp hx
  obtain ⟨-, -, hσ2⟩ :=
    thm4_1_sobolev_reg_and_sigma2 hn hΩ hU hp hf0 hu ht_minus hpU hβ_star hβ_nn
  obtain ⟨hF_hi, hball_hi⟩ :=
    lem4_1_higher_integrability hn hΩ hU hp hf0 hu ht_minus hpU hβ_star hβ_nn
  have h2δ_pos : 0 < 2 + δ := by
    linarith [higherIntegrabilityDelta_pos (pMinus p U) (pPlus p U) n β]
  refine ⟨hF_hi, fun z r c hr hBr ↦ ?_, ?_⟩
  · obtain ⟨hInt, hEst⟩ := hball_hi z r c hr hBr
    rw [zero_source_term_vanishes h2δ_pos, add_zero] at hEst; exact ⟨hInt, hEst⟩
  · filter_upwards [hσ2] with x hx
    rw [Pi.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero] at hx; exact hx

private lemma inhomogeneous_subdomain_reg {n : ℕ} (hn : 2 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hU : IsSubdomain U Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hf : ContinuousOn f Ω) (hu : IsNormalizedPLaplaceViscositySolution Ω p f u)
    {β : ℝ} (hβ_star : betaStar n (pPlus p U) < β) (hβ_nn : 0 ≤ β) :
    let F := fun x ↦ powerGradient β 0 (∇ u x)
    let δ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) n β
    let C := higherIntegrabilityConst (pMinus p U) (pPlus p U) n β
    MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → closedBall z r ⊆ U →
        IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
          (ball z ((1 / 4 : ℝ) * r)) volume ∧
        (⨍ x in ball z ((1 / 4 : ℝ) * r),
            frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
          C * (1 / r * (⨍ x in ball z ((3 / 4 : ℝ) * r),
              ‖∇ u x‖ ^ (2 * β + 2) ∂volume) ^ (1 / 2 : ℝ) +
            (⨍ x in ball z ((3 / 4 : ℝ) * r),
              (‖∇ u x‖ ^ β * |f x|) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))) := by
  intro F δ C
  have ht_minus := one_lt_pMinus_subdomain hΩ.isOpen hU hp
  have hpU := fun x (hx : x ∈ U) ↦ mem_Icc_pMinus_pPlus_subdomain hΩ.isOpen hU hp hx
  obtain ⟨hF_hi, hball_hi⟩ :=
    lem4_1_higher_integrability hn hΩ hU hp hf hu ht_minus hpU hβ_star hβ_nn
  refine ⟨hF_hi, fun z r hr hBr ↦ ?_⟩
  obtain ⟨hInt, hEst⟩ := hball_hi z r 0 hr hBr
  simp_rw [norm_powerGradient_sq_eq hβ_nn] at hEst; exact ⟨hInt, hEst⟩

end HigherIntegrabilityAndGluing

/-! ### Section 1 Main Regularity Theorems (Theorems 1.1–1.4) -/

section MainRegularityTheorems

/-- Planar ($n = 2$) second-order Sobolev regularity, conjugate-gradient planar quasiregularity,
and quantitative reverse-Hölder higher integrability for viscosity solutions $u$ to the
homogeneous normalized $p(\cdot)$-Laplace equation $-\Delta^N_{p(\cdot)} u = 0$ across all
$\beta \ge 0$. -/
theorem thm1_1_homogeneous_dim2
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsDomain Ω)
    {p u : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    {β : ℝ} (hβ : 0 ≤ β)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p 0 u) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ powerGradient β 0 (∇ u x)
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ‖∇ u x‖ ^ β • conjugateVec2 (∇ u x)
    (MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 F ∧
      MemScalarW2pLoc 2 Ω u ∧
      MemLpLocOn volume 2 Ω (weakJacobianMatrix Ω (∇ u)) ∧
      MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 G ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsSubdomain U Ω →
        (∀ᵐ x ∂volume.restrict U,
          frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ≤
            -caccioppoliSigma2Const (pMinus p U) (pPlus p U) 2 β *
              Matrix.det (weakJacobianMatrix U F x)) ∧
        (∀ᵐ x ∂volume.restrict U,
          frobeniusNorm (weakJacobianMatrix U G x) ^ 2 ≤
            caccioppoliSigma2Const (pMinus p U) (pPlus p U) 2 β *
              Matrix.det (weakJacobianMatrix U G x))) ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsSubdomain U Ω),
      let δ : ℝ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) 2 β
      let C : ℝ := higherIntegrabilityConst (pMinus p U) (pPlus p U) 2 β
      MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
        ∀ (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)), 0 < R →
          closedBall z R ⊆ U →
            IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
              (ball z ((1 / 4 : ℝ) * R)) volume ∧
            (⨍ x in ball z ((1 / 4 : ℝ) * R),
                frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤
              C * (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R),
                ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) := by
  intro F G
  have hf0 : ContinuousOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) Ω := continuousOn_const
  obtain ⟨hu_c1, _⟩ :=
    contDiffOn_and_continuousOn_grad_of_viscositySolution le_rfl hΩ.isOpen hp hf0 hu
  have hF_Ω : MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 F :=
    memW1pLoc_two_on_open_of_balls le_rfl hΩ hΩ.isOpen subset_rfl hp hf0 hu hβ
      fun _ {_} _ _ ↦ by rw [betaStar_two]; linarith
  have hF0_Ω : MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 (∇ u) := by
    have h0 := memW1pLoc_two_on_open_of_balls le_rfl hΩ hΩ.isOpen subset_rfl hp hf0 hu
      (le_rfl : (0 : ℝ) ≤ 0) fun _ {_} _ _ ↦ by rw [betaStar_two]; norm_num
    simpa using h0
  obtain ⟨hu_w22, hH_lp⟩ :=
    memScalarW2pLoc_of_contDiffOn_and_memW1pLoc hΩ.isOpen hu_c1 hF0_Ω
  have hG_eq : G = fun x ↦ conjugateVec2 (F x) :=
    funext fun x ↦ conjugateVec2_powerGradient_eq (∇ u x)
  have hG_Ω : MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 G :=
    hG_eq ▸ (conjugateVec2_memW1pLoc_and_weakJacobian hΩ.isOpen hF_Ω).1
  refine ⟨⟨hF_Ω, hu_w22, hH_lp, hG_Ω, fun U hU ↦ ?_⟩, fun U hU ↦ ?_⟩
  · have hβ_star : betaStar 2 (pPlus p U) < β := by rw [betaStar_two]; linarith
    have hσ2 := (homogeneous_subdomain_reg le_rfl hΩ hU hp hu hβ_star hβ).2.2
    have hF_det : ∀ᵐ x ∂volume.restrict U,
        frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ≤
          -caccioppoliSigma2Const (pMinus p U) (pPlus p U) 2 β *
            Matrix.det (weakJacobianMatrix U F x) := by
      filter_upwards [hσ2] with x hx; rw [sigma2Matrix_fin_two] at hx; linarith
    have hJG := (conjugateVec2_memW1pLoc_and_weakJacobian hU.isOpen
      (hF_Ω.mono (hU.subset : (⟨U, hU.isOpen⟩ : Opens _) ≤ ⟨Ω, hΩ.isOpen⟩))).2
    rw [← hG_eq] at hJG
    refine ⟨hF_det, ?_⟩
    filter_upwards [hF_det, hJG] with x _ ⟨hfrobG, hdetG⟩; rw [hfrobG, hdetG]; linarith
  · obtain ⟨hF_hi, hball_hi, -⟩ :=
      homogeneous_subdomain_reg le_rfl hΩ hU hp hu (by rw [betaStar_two]; linarith) hβ
    exact ⟨hF_hi, hball_hi⟩

/-- Higher-dimensional ($n \ge 3$) second-order Sobolev regularity on the subcritical locus
$\Omega_n^\ast = \{x \in \Omega \mid p(x) < 3 + \frac{2}{n - 2}\}$, almost-everywhere $\sigma_2$
inequalities, and quantitative $W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ higher integrability for
$\|\nabla u\|^\beta \nabla u$ whenever $\beta > \beta_\star(n, p_+^U)$ and $\beta \ge 0$, for
viscosity solutions $u$ to the homogeneous normalized $p(\cdot)$-Laplace equation
$-\Delta^N_{p(\cdot)} u = 0$. -/
theorem thm1_2_homogeneous_dim_ge3 {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p 0 u) :
    let Ω_star : Set (EuclideanSpace ℝ (Fin n)) := subcriticalNormalizedSet n Ω p
    (MemScalarW2pLoc 2 Ω_star u ∧
      MemLpLocOn volume 2 Ω_star (weakJacobianMatrix Ω_star (∇ u)) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsSubdomain U Ω_star →
        let δ₀ : ℝ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) n 0
        MemScalarW2pLoc (ENNReal.ofReal (2 + δ₀)) U u ∧
          MemLpLocOn volume (ENNReal.ofReal (2 + δ₀)) U (weakJacobianMatrix U (∇ u)) ∧
          ∀ᵐ x ∂volume.restrict U,
            frobeniusNorm (weakJacobianMatrix U (∇ u) x) ^ 2 ≤
              caccioppoliSigma2Const (pMinus p U) (pPlus p U) n 0 *
                sigma2Matrix (weakJacobianMatrix U (∇ u) x)) ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsSubdomain U Ω),
      ∀ {β : ℝ}, betaStar n (pPlus p U) < β → 0 ≤ β →
        let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
          fun x ↦ powerGradient β 0 (∇ u x)
        let δ : ℝ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) n β
        let C : ℝ := higherIntegrabilityConst (pMinus p U) (pPlus p U) n β
        MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
          (∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)), 0 < R →
            closedBall z R ⊆ U →
              IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
                (ball z ((1 / 4 : ℝ) * R)) volume ∧
              (⨍ x in ball z ((1 / 4 : ℝ) * R),
                  frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^
                  (1 / (2 + δ)) ≤
                C * (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R),
                  ‖F x - c‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ))) ∧
          ∀ᵐ x ∂volume.restrict U,
            frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ≤
              caccioppoliSigma2Const (pMinus p U) (pPlus p U) n β *
                sigma2Matrix (weakJacobianMatrix U F x) := by
  intro Ω_star
  have hn2 : 2 ≤ n := by omega
  have hf0 : ContinuousOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ω := continuousOn_const
  obtain ⟨hu_c1, _⟩ :=
    contDiffOn_and_continuousOn_grad_of_viscositySolution hn2 hΩ.isOpen hp hf0 hu
  obtain ⟨hu_w22_star, hH_lp_star⟩ := memScalarW2pLoc_two_on_subcritical hn hΩ hp hf0 hu
  refine ⟨⟨hu_w22_star, hH_lp_star, fun U hU_star ↦ ?_⟩,
    fun U hU _ hβ_star hβ_nn ↦ homogeneous_subdomain_reg hn2 hΩ hU hp hu hβ_star hβ_nn⟩
  intro δ₀
  obtain ⟨hU_Ω, hβ0_star⟩ :=
    betaStar_pPlus_lt_zero_of_isSubdomain_subcritical hn hΩ.isOpen hp hU_star
  obtain ⟨hF0_hi, -, hσ2_0⟩ := homogeneous_subdomain_reg hn2 hΩ hU_Ω hp hu hβ0_star le_rfl
  have hF0_eq : (fun x ↦ powerGradient (0 : ℝ) 0 (∇ u x)) = ∇ u := funext fun _ ↦ by simp
  rw [hF0_eq] at hF0_hi hσ2_0
  obtain ⟨hu_w2_hi, hH_lp_hi⟩ :=
    memScalarW2pLoc_of_contDiffOn_and_memW1pLoc hU_Ω.isOpen (hu_c1.mono hU_Ω.subset) hF0_hi
  exact ⟨hu_w2_hi, hH_lp_hi, hσ2_0⟩

/-- Planar ($n = 2$) second-order $W^{2, 2}_{\mathrm{loc}}(\Omega)$ and power-weighted
$W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ regularity and quantitative inhomogeneous ball estimates
across all $\beta \ge 0$ for viscosity solutions $u$ to $-\Delta^N_{p(\cdot)} u = f$ with
continuous source $f \in C^0(\Omega)$. -/
theorem thm1_3_inhomogeneous_dim2
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsDomain Ω)
    {p f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) (hf : ContinuousOn f Ω)
    {β : ℝ} (hβ : 0 ≤ β)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ powerGradient β 0 (∇ u x)
    (MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 F ∧
      MemLpLocOn volume 2 Ω (weakJacobianMatrix Ω F) ∧
      MemScalarW2pLoc 2 Ω u ∧
      MemLpLocOn volume 2 Ω (weakJacobianMatrix Ω (∇ u))) ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsSubdomain U Ω),
      let δ : ℝ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) 2 β
      let C : ℝ := higherIntegrabilityConst (pMinus p U) (pPlus p U) 2 β
      MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
        ∀ (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
          IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
            (ball z ((1 / 4 : ℝ) * R)) volume ∧
          (⨍ x in ball z ((1 / 4 : ℝ) * R),
              frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤ C *
            (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R),
                ‖∇ u x‖ ^ (2 * β + 2) ∂volume) ^ (1 / 2 : ℝ) +
              (⨍ x in ball z ((3 / 4 : ℝ) * R),
                (‖∇ u x‖ ^ β * |f x|) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))) := by
  intro F
  obtain ⟨hu_c1, _⟩ :=
    contDiffOn_and_continuousOn_grad_of_viscositySolution le_rfl hΩ.isOpen hp hf hu
  have hF_Ω : MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 F :=
    memW1pLoc_two_on_open_of_balls le_rfl hΩ hΩ.isOpen subset_rfl hp hf hu hβ
      fun _ {_} _ _ ↦ by rw [betaStar_two]; linarith
  have hJF_Ω := memLpLocOn_weakJacobianMatrix_of_memW1pLoc hΩ.isOpen hF_Ω
  have hF0_Ω : MemW1pLoc volume ⟨Ω, hΩ.isOpen⟩ 2 (∇ u) := by
    have h0 := memW1pLoc_two_on_open_of_balls le_rfl hΩ hΩ.isOpen subset_rfl hp hf hu
      (le_rfl : (0 : ℝ) ≤ 0) fun _ {_} _ _ ↦ by rw [betaStar_two]; norm_num
    simpa using h0
  obtain ⟨hu_w22, hH_lp⟩ :=
    memScalarW2pLoc_of_contDiffOn_and_memW1pLoc hΩ.isOpen hu_c1 hF0_Ω
  exact ⟨⟨hF_Ω, hJF_Ω, hu_w22, hH_lp⟩, fun U hU ↦
    inhomogeneous_subdomain_reg le_rfl hΩ hU hp hf hu (by rw [betaStar_two]; linarith) hβ⟩

/-- Higher-dimensional ($n \ge 3$) second-order $W^{2, 2}_{\mathrm{loc}}(\Omega_n^\ast)$ and
$W^{2, 2 + \delta}_{\mathrm{loc}}(U)$ regularity on the subcritical locus $\Omega_n^\ast$, together
with $W^{1, 2 + \delta}_{\mathrm{loc}}(U)$ higher integrability and quantitative inhomogeneous ball
estimates for $\|\nabla u\|^\beta \nabla u$ whenever $\beta > \beta_\star(n, p_+^U)$ and
$\beta \ge 0$, for viscosity solutions $u$ to $-\Delta^N_{p(\cdot)} u = f$ with continuous source
$f \in C^0(\Omega)$. -/
theorem thm1_4_inhomogeneous_dim_ge3 {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) (hf : ContinuousOn f Ω)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    let Ω_star : Set (EuclideanSpace ℝ (Fin n)) := subcriticalNormalizedSet n Ω p
    (MemScalarW2pLoc 2 Ω_star u ∧
      MemLpLocOn volume 2 Ω_star (weakJacobianMatrix Ω_star (∇ u)) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsSubdomain U Ω_star →
        let δ₀ : ℝ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) n 0
        MemScalarW2pLoc (ENNReal.ofReal (2 + δ₀)) U u ∧
          MemLpLocOn volume (ENNReal.ofReal (2 + δ₀)) U (weakJacobianMatrix U (∇ u))) ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsSubdomain U Ω),
      ∀ {β : ℝ}, betaStar n (pPlus p U) < β → 0 ≤ β →
        let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
          fun x ↦ powerGradient β 0 (∇ u x)
        let δ : ℝ := higherIntegrabilityDelta (pMinus p U) (pPlus p U) n β
        let C : ℝ := higherIntegrabilityConst (pMinus p U) (pPlus p U) n β
        MemW1pLoc volume ⟨U, hU.isOpen⟩ (ENNReal.ofReal (2 + δ)) F ∧
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → closedBall z R ⊆ U →
            IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ))
              (ball z ((1 / 4 : ℝ) * R)) volume ∧
            (⨍ x in ball z ((1 / 4 : ℝ) * R),
                frobeniusNorm (weakJacobianMatrix U F x) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ)) ≤ C *
              (1 / R * (⨍ x in ball z ((3 / 4 : ℝ) * R),
                  ‖∇ u x‖ ^ (2 * β + 2) ∂volume) ^ (1 / 2 : ℝ) +
                (⨍ x in ball z ((3 / 4 : ℝ) * R),
                  (‖∇ u x‖ ^ β * |f x|) ^ (2 + δ) ∂volume) ^ (1 / (2 + δ))) := by
  intro Ω_star
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hu_c1, _⟩ :=
    contDiffOn_and_continuousOn_grad_of_viscositySolution hn2 hΩ.isOpen hp hf hu
  obtain ⟨hu_w22_star, hH_lp_star⟩ := memScalarW2pLoc_two_on_subcritical hn hΩ hp hf hu
  refine ⟨⟨hu_w22_star, hH_lp_star, fun U hU_star ↦ ?_⟩,
    fun U hU _ hβ_star hβ_nn ↦ inhomogeneous_subdomain_reg hn2 hΩ hU hp hf hu hβ_star hβ_nn⟩
  intro δ₀
  obtain ⟨hU_Ω, hβ0_star⟩ :=
    betaStar_pPlus_lt_zero_of_isSubdomain_subcritical hn hΩ.isOpen hp hU_star
  obtain ⟨hF0_hi, -⟩ := inhomogeneous_subdomain_reg hn2 hΩ hU_Ω hp hf hu hβ0_star le_rfl
  have hF0_eq : (fun x ↦ powerGradient (0 : ℝ) 0 (∇ u x)) = ∇ u := funext fun _ ↦ by simp
  rw [hF0_eq] at hF0_hi
  exact memScalarW2pLoc_of_contDiffOn_and_memW1pLoc hU_Ω.isOpen (hu_c1.mono hU_Ω.subset) hF0_hi

end MainRegularityTheorems

/-! ### Intended-Domain Variable-Exponent Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def varExp {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 + (1 / 4 : ℝ) * Real.sin (x 0)

private lemma varExp_bounds {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    (7 / 4 : ℝ) ≤ varExp x ∧ varExp x ≤ (9 / 4 : ℝ) := by
  dsimp [varExp]; constructor <;> linarith [Real.neg_one_le_sin (x 0), Real.sin_le_one (x 0)]

private lemma varExp_locallyLipschitz_and_nonconst {n : ℕ} [NeZero n]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    LocallyLipschitzExponent Ω varExp ∧
      varExp (0 : EuclideanSpace ℝ (Fin n)) ≠
        varExp (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := by
  have hlip : LipschitzWith 1 (varExp (n := n)) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsin := Real.abs_sin_sub_sin_le (x 0) (y 0)
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin n)
    have hdiff : |varExp x - varExp y| = (1 / 4 : ℝ) * |Real.sin (x 0) - Real.sin (y 0)| := by
      dsimp [varExp]
      rw [show 2 + (1 / 4 : ℝ) * Real.sin (x 0) - (2 + (1 / 4 : ℝ) * Real.sin (y 0)) =
        (1 / 4 : ℝ) * (Real.sin (x 0) - Real.sin (y 0)) by ring, abs_mul, abs_of_pos (by norm_num)]
    rw [hdiff]; linarith [hsin.trans hcoord, abs_nonneg (Real.sin (x 0) - Real.sin (y 0))]
  refine ⟨locallyLipschitzExponent_iff.mpr
    ⟨fun x _ ↦ by linarith [(varExp_bounds x).1], fun _ _ ↦ ⟨1, hlip.lipschitzOnWith⟩⟩, ?_⟩
  have hsin1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hp0 : varExp (0 : EuclideanSpace ℝ (Fin n)) = 2 := by simp [varExp]
  have hp1 : varExp (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 2 + (1 / 4 : ℝ) * Real.sin 1 := by
    simp [varExp, EuclideanSpace.single]
  rw [hp0, hp1]; linarith

private lemma isDomain_and_subdomain_balls {n : ℕ} :
    IsDomain (ball (0 : EuclideanSpace ℝ (Fin n)) 2) ∧
      IsSubdomain (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
  ⟨isDomain_iff.mpr ⟨isOpen_ball,
      (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 2).isConnected (nonempty_ball.mpr two_pos)⟩,
    isSubdomain_ball_of_closedBall_subset 0 one_pos (closedBall_subset_ball (by norm_num))⟩

private lemma isSubdomain_ball_subcritical_dim3 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 2
    let U : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    IsSubdomain U (subcriticalNormalizedSet 3 Ω varExp) ∧ betaStar 3 (pPlus varExp U) < 1 := by
  intro Ω U
  have hstar_eq : subcriticalNormalizedSet 3 Ω varExp = Ω := by
    rw [subcriticalNormalizedSet_of_three_le le_rfl]; ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by linarith [(varExp_bounds x).2]⟩⟩
  have hsub : IsSubdomain U (subcriticalNormalizedSet 3 Ω varExp) := by
    rw [hstar_eq]; exact isDomain_and_subdomain_balls.2
  exact ⟨hsub, ((betaStar_pPlus_lt_zero_of_isSubdomain_subcritical le_rfl isOpen_ball
    (varExp_locallyLipschitz_and_nonconst Ω).1 hsub).2).trans zero_lt_one⟩

private lemma viscositySolution_coord_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) :
    IsNormalizedPLaplaceViscositySolution Ω varExp 0 (fun x ↦ x 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ e₀
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) = L₀ := by
    ext x; simp [L₀, e₀, EuclideanSpace.inner_single_left]
  have hu_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) := hu_eq ▸ L₀.contDiff
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), ∇ (fun y ↦ y 0) x = e₀ := fun x ↦ by
    rw [hu_eq]; exact (hasGradientAt_iff_hasFDerivAt.mpr L₀.hasFDerivAt).gradient
  have hhess : ∀ x : EuclideanSpace ℝ (Fin n),
      TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin n) ↦ y 0) x = 0 := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, show ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y 0) = fun _ ↦ e₀
      from funext hgrad]; exact fderiv_const_apply e₀
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 : e₀ 0 = 0 := by rw [h0]; rfl
    simp [e₀, EuclideanSpace.single] at h1
  refine isNormalizedPLaplaceViscositySolution_of_contDiffOn hΩ
    (fun x _ ↦ by linarith [(varExp_bounds x).1]) hu_cd.contDiffOn fun x _ ↦ ?_
  rw [hgrad x, hhess x, negNormalizedPLaplaceUpper_of_ne_zero _ he₀_ne,
    negNormalizedPLaplaceLower_of_ne_zero _ he₀_ne, regNormalizedPLaplaceOp_def]; simp

private lemma viscositySolution_half_norm_sq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -((n : ℝ) + varExp x - 2)
    ContinuousOn f Ω ∧ f 0 ≠ f (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) ∧
      ∇ u 0 = 0 ∧ IsNormalizedPLaplaceViscositySolution Ω varExp f u := by
  intro u f
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨hp_lip, hp_ne⟩ := varExp_locallyLipschitz_and_nonconst Ω
  have hf_cont : ContinuousOn f Ω :=
    (continuousOn_const.add (hp_lip.continuousOn hΩ) |>.sub continuousOn_const).neg
  have hf_ne : f 0 ≠ f (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := fun hfeq ↦
    hp_ne (by dsimp [f] at hfeq; linarith)
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), ∇ u x = x := fun x ↦ by
    have heq : u = fun y : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; dsimp [u]; ring
    rw [heq]; simpa using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hhess : ∀ x : EuclideanSpace ℝ (Fin n),
      TauCeti.hessianOperator u x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ by rw [← TauCeti.fderiv_gradient, show ∇ u = id from funext hgrad]; exact fderiv_id
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap = (n : ℝ) := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
  refine ⟨hf_cont, hf_ne, hgrad 0, isNormalizedPLaplaceViscositySolution_of_contDiffOn hΩ
    (fun x _ ↦ by linarith [(varExp_bounds x).1]) hu_cd.contDiffOn fun x _ ↦ ?_⟩
  rw [hgrad x, hhess x]
  by_cases hx : x = 0
  · subst hx
    have hp0 : varExp (0 : EuclideanSpace ℝ (Fin n)) = 2 := by simp [varExp]
    rw [negNormalizedPLaplaceUpper_zero_of_two_le (by linarith),
      negNormalizedPLaplaceLower_zero_of_two_le (by linarith), htr]
    dsimp [f]; rw [hp0]; constructor <;> ring
  · rw [negNormalizedPLaplaceUpper_of_ne_zero _ hx, negNormalizedPLaplaceLower_of_ne_zero _ hx,
      regNormalizedPLaplaceOp_def, htr, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      add_zero, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
    dsimp [f]; constructor <;> ring

/-- Intended-domain variable-exponent non-vacuity witness for the homogeneous regularity theorems
in dimensions $n = 2$ and $n = 3$: on $\Omega = B(0, 2)$ and $U = B(0, 1)$ with the genuinely
non-constant locally Lipschitz exponent $p(x) = 2 + \frac{1}{4}\sin(x_0)$ ($p(0) \ne p(e_0)$),
the linear coordinate $u(x) = x_0$ is a non-constant viscosity solution to
$-\Delta^N_{p(\cdot)} u = 0$ satisfying all hypotheses and conclusions of both the planar and
higher-dimensional homogeneous regularity theorems at $\beta = 1$. -/
theorem nonvacuity_homogeneous_variable_exponent :
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let p₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + (1 / 4 : ℝ) * Real.sin (x 0)
    let u₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let Ω₃ : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 2
    let U₃ : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let p₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 + (1 / 4 : ℝ) * Real.sin (x 0)
    let u₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
    (IsDomain Ω₂ ∧ IsSubdomain U₂ Ω₂ ∧ LocallyLipschitzExponent Ω₂ p₂ ∧
      p₂ 0 ≠ p₂ (EuclideanSpace.single 0 1) ∧ IsNormalizedPLaplaceViscositySolution Ω₂ p₂ 0 u₂ ∧
      MemScalarW2pLoc 2 Ω₂ u₂ ∧ MemW1pLoc volume ⟨U₂, isOpen_ball⟩
        (ENNReal.ofReal (2 + higherIntegrabilityDelta (pMinus p₂ U₂) (pPlus p₂ U₂) 2 1))
        (fun x ↦ powerGradient 1 0 (∇ u₂ x))) ∧
    (IsDomain Ω₃ ∧ IsSubdomain U₃ (subcriticalNormalizedSet 3 Ω₃ p₃) ∧ IsSubdomain U₃ Ω₃ ∧
      LocallyLipschitzExponent Ω₃ p₃ ∧ p₃ 0 ≠ p₃ (EuclideanSpace.single 0 1) ∧
      betaStar 3 (pPlus p₃ U₃) < 1 ∧ IsNormalizedPLaplaceViscositySolution Ω₃ p₃ 0 u₃ ∧
      MemScalarW2pLoc 2 (subcriticalNormalizedSet 3 Ω₃ p₃) u₃ ∧
      MemScalarW2pLoc
        (ENNReal.ofReal (2 + higherIntegrabilityDelta (pMinus p₃ U₃) (pPlus p₃ U₃) 3 0)) U₃ u₃ ∧
      MemW1pLoc volume ⟨U₃, isOpen_ball⟩
        (ENNReal.ofReal (2 + higherIntegrabilityDelta (pMinus p₃ U₃) (pPlus p₃ U₃) 3 1))
        (fun x ↦ powerGradient 1 0 (∇ u₃ x))) := by
  intro Ω₂ U₂ p₂ u₂ Ω₃ U₃ p₃ u₃
  obtain ⟨hdom₂, hsub₂⟩ := isDomain_and_subdomain_balls (n := 2)
  obtain ⟨hlip₂, hne₂⟩ := varExp_locallyLipschitz_and_nonconst Ω₂
  have hsol₂ := viscositySolution_coord_zero le_rfl Ω₂ isOpen_ball
  have hthm1 := thm1_1_homogeneous_dim2 hdom₂ hlip₂ zero_le_one hsol₂
  obtain ⟨hdom₃, hsub₃⟩ := isDomain_and_subdomain_balls (n := 3)
  obtain ⟨hlip₃, hne₃⟩ := varExp_locallyLipschitz_and_nonconst Ω₃
  obtain ⟨hsub₃_star, hβ₃⟩ := isSubdomain_ball_subcritical_dim3
  have hsol₃ := viscositySolution_coord_zero (by norm_num) Ω₃ isOpen_ball
  have hthm2 := thm1_2_homogeneous_dim_ge3 le_rfl hdom₃ hlip₃ hsol₃
  exact ⟨⟨hdom₂, hsub₂, hlip₂, hne₂, hsol₂, hthm1.1.2.1, (hthm1.2 U₂ hsub₂).1⟩,
    ⟨hdom₃, hsub₃_star, hsub₃, hlip₃, hne₃, hβ₃, hsol₃, hthm2.1.1,
      (hthm2.1.2.2 U₃ hsub₃_star).1, (hthm2.2 U₃ hsub₃ hβ₃ zero_le_one).1⟩⟩

/-- Intended-domain variable-exponent non-vacuity witness for the inhomogeneous regularity theorems
in dimensions $n = 2$ and $n = 3$: on $\Omega = B(0, 2)$ and $U = B(0, 1)$ with the genuinely
non-constant locally Lipschitz exponent $p(x) = 2 + \frac{1}{4}\sin(x_0)$ ($p(0) \ne p(e_0)$) and
continuous non-constant source $f(x) = -(n + p(x) - 2)$, the quadratic $u(x) = \frac{1}{2}\|x\|^2$
has an interior critical point $\nabla u(0) = 0 \in U$ and is a viscosity solution to
$-\Delta^N_{p(\cdot)} u = f$ satisfying all hypotheses and conclusions of both the planar and
higher-dimensional inhomogeneous regularity theorems at $\beta = 1$. -/
theorem nonvacuity_inhomogeneous_variable_exponent :
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let p₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + (1 / 4 : ℝ) * Real.sin (x 0)
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -((2 : ℝ) + p₂ x - 2)
    let u₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let Ω₃ : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 2
    let U₃ : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let p₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 + (1 / 4 : ℝ) * Real.sin (x 0)
    let f₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -((3 : ℝ) + p₃ x - 2)
    let u₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    (IsDomain Ω₂ ∧ IsSubdomain U₂ Ω₂ ∧ LocallyLipschitzExponent Ω₂ p₂ ∧
      p₂ 0 ≠ p₂ (EuclideanSpace.single 0 1) ∧ ContinuousOn f₂ Ω₂ ∧
      f₂ 0 ≠ f₂ (EuclideanSpace.single 0 1) ∧ ∇ u₂ 0 = 0 ∧
      IsNormalizedPLaplaceViscositySolution Ω₂ p₂ f₂ u₂ ∧ MemScalarW2pLoc 2 Ω₂ u₂ ∧
      MemW1pLoc volume ⟨U₂, isOpen_ball⟩
        (ENNReal.ofReal (2 + higherIntegrabilityDelta (pMinus p₂ U₂) (pPlus p₂ U₂) 2 1))
        (fun x ↦ powerGradient 1 0 (∇ u₂ x))) ∧
    (IsDomain Ω₃ ∧ IsSubdomain U₃ (subcriticalNormalizedSet 3 Ω₃ p₃) ∧ IsSubdomain U₃ Ω₃ ∧
      LocallyLipschitzExponent Ω₃ p₃ ∧ p₃ 0 ≠ p₃ (EuclideanSpace.single 0 1) ∧
      betaStar 3 (pPlus p₃ U₃) < 1 ∧ ContinuousOn f₃ Ω₃ ∧
      f₃ 0 ≠ f₃ (EuclideanSpace.single 0 1) ∧ ∇ u₃ 0 = 0 ∧
      IsNormalizedPLaplaceViscositySolution Ω₃ p₃ f₃ u₃ ∧
      MemScalarW2pLoc 2 (subcriticalNormalizedSet 3 Ω₃ p₃) u₃ ∧
      MemScalarW2pLoc
        (ENNReal.ofReal (2 + higherIntegrabilityDelta (pMinus p₃ U₃) (pPlus p₃ U₃) 3 0)) U₃ u₃ ∧
      MemW1pLoc volume ⟨U₃, isOpen_ball⟩
        (ENNReal.ofReal (2 + higherIntegrabilityDelta (pMinus p₃ U₃) (pPlus p₃ U₃) 3 1))
        (fun x ↦ powerGradient 1 0 (∇ u₃ x))) := by
  intro Ω₂ U₂ p₂ f₂ u₂ Ω₃ U₃ p₃ f₃ u₃
  obtain ⟨hdom₂, hsub₂⟩ := isDomain_and_subdomain_balls (n := 2)
  obtain ⟨hlip₂, hne₂⟩ := varExp_locallyLipschitz_and_nonconst Ω₂
  obtain ⟨hf₂_cont, hf₂_ne, hgrad₂_0, hsol₂⟩ :=
    viscositySolution_half_norm_sq (n := 2) le_rfl Ω₂ isOpen_ball
  have hthm3 := thm1_3_inhomogeneous_dim2 hdom₂ hlip₂ hf₂_cont zero_le_one hsol₂
  obtain ⟨hdom₃, hsub₃⟩ := isDomain_and_subdomain_balls (n := 3)
  obtain ⟨hlip₃, hne₃⟩ := varExp_locallyLipschitz_and_nonconst Ω₃
  obtain ⟨hsub₃_star, hβ₃⟩ := isSubdomain_ball_subcritical_dim3
  obtain ⟨hf₃_cont, hf₃_ne, hgrad₃_0, hsol₃⟩ :=
    viscositySolution_half_norm_sq (n := 3) (by norm_num) Ω₃ isOpen_ball
  have hthm4 := thm1_4_inhomogeneous_dim_ge3 le_rfl hdom₃ hlip₃ hf₃_cont hsol₃
  exact ⟨⟨hdom₂, hsub₂, hlip₂, hne₂, hf₂_cont, hf₂_ne, hgrad₂_0, hsol₂, hthm3.1.2.2.1,
      (hthm3.2 U₂ hsub₂).1⟩,
    ⟨hdom₃, hsub₃_star, hsub₃, hlip₃, hne₃, hβ₃, hf₃_cont, hf₃_ne, hgrad₃_0, hsol₃, hthm4.1.1,
      (hthm4.1.2.2 U₃ hsub₃_star).1, (hthm4.2 U₃ hsub₃ hβ₃ zero_le_one).1⟩⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2403_03784
