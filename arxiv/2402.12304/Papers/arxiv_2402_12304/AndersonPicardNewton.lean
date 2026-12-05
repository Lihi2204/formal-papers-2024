module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Pollock, Leo G. Rebholz, Xuemin Tu,
   Mengying Xiao, "Analysis of the Picard-Newton Iteration for the Navier-Stokes Equations:
   Global Stability and Quadratic Convergence", arXiv:2402.12304 (v1),
   https://arxiv.org/abs/2402.12304, DOI: https://doi.org/10.1007/s10915-025-02946-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.DepthOneGain
public import Papers.arxiv_2402_12304.Defs

/-!
# Anderson-Accelerated Picard--Newton Iteration for Steady Navier--Stokes (Section 4)

Steady Navier--Stokes instantiation of the depth-one Anderson acceleration gain theory,
mesh-independent Oseen--Picard Lipschitz bounds, and the depth-one undamped AAPicard--Newton
method (`g_N ∘ g_{AP}`, Algorithm 4.3) for Pollock--Rebholz--Tu--Xiao (`arXiv:2402.12304v1`,
Section 4 of `PicardNewton_2_19_24.tex`).

## Main declarations

- **Section 4.1: Steady-NSE depth-one Anderson gain theory & mesh independence**:
  `Papers.arxiv_2402_12304.affine_defect_subspaceOseenPicardMap_eq`,
  `Papers.arxiv_2402_12304.formNorm_affine_defect_subspaceOseenPicardMap_le`,
  `Papers.arxiv_2402_12304.formNorm_affine_defect_subspaceOseenPicardMap_le_temamConst`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_steadyNS_andersonStep_le_half`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_steadyNS_andersonStep_le`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_steadyNS_andersonStep_le_temamConst`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_steadyNS_andersonStep_le_of_alpha_lt_one`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_steadyNS_temamConst_of_alpha_lt_one`,
  `Papers.arxiv_2402_12304.steadyNSAlpha_le_ambient`,
  `Papers.arxiv_2402_12304.formNorm_subspaceOseenPicardMap_sub_le_ambient`.
- **Section 4.2: Residual-minimizing AAPicard--Newton ($m = 1$, $\beta = 1$, Algorithm 4.3)**:
  `Papers.arxiv_2402_12304.aaPicardWeight`,
  `Papers.arxiv_2402_12304.aaPicardHalfStep`,
  `Papers.arxiv_2402_12304.isAndersonMinimizer_aaPicardWeight`,
  `Papers.arxiv_2402_12304.aaPicardHalfStep_eq_andersonStep`,
  `Papers.arxiv_2402_12304.formNorm_aaPicardWeight_residual_le`,
  `Papers.arxiv_2402_12304.aaPicardHalfStep_eq_of_isWeakSteadyNSSolution`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_aaPicardHalfStep_le`,
  `Papers.arxiv_2402_12304.formNorm_andersonResidual_aaPicardHalfStep_le_temamConst`,
  `Papers.arxiv_2402_12304.IsAAPicardNewtonStep`,
  `Papers.arxiv_2402_12304.IsAAPicardNewtonTrajectory`,
  `Papers.arxiv_2402_12304.formNorm_sub_aaPicardHalfStep_le_of_abs_le`,
  `Papers.arxiv_2402_12304.formNorm_sub_aaPicardHalfStep_le_temamConst_of_abs_le`,
  `Papers.arxiv_2402_12304.formNorm_sub_aapn_le_of_small_uHat`,
  `Papers.arxiv_2402_12304.formNorm_sub_aapn_le_temamConst_of_small_uHat`,
  `Papers.arxiv_2402_12304.mul_formNorm_sub_aapn_le_of_nonsingular`,
  `Papers.arxiv_2402_12304.mul_formNorm_sub_aapn_le_temamConst_of_nonsingular`,
  `Papers.arxiv_2402_12304.formNorm_sub_aapn_le_of_nonsingular`,
  `Papers.arxiv_2402_12304.formNorm_sub_aapn_le_temamConst_of_nonsingular`.
- **Section 4.2: Literal printed Step 3 formula of Algorithm 4.3 & 3D solenoidal witness**:
  `Papers.arxiv_2402_12304.algAAPNLiteralWeight`,
  `Papers.arxiv_2402_12304.algAAPNLiteralHalfStep`,
  `Papers.arxiv_2402_12304.isAndersonMinimizer_algAAPNLiteralWeight`,
  `Papers.arxiv_2402_12304.formNorm_algAAPNLiteralHalfStep_le_dualFormNorm`,
  `Papers.arxiv_2402_12304.IsAAPicardNewtonLiteralStep`,
  `Papers.arxiv_2402_12304.exists_nontrivial_isAAPicardNewtonStep_solenoidal`.

## Source correspondence

Section 4.1 (`\eqref{eqn:opt-v0}`, `\eqref{eqn:update-v0}`, Remark 4.1, `\eqref{thetadef}`,
`\eqref{eqn:m1-thm}`, `\eqref{sigdef}`, Remark 4.2) and Section 4.2 (Algorithm 4.3,
`\eqref{wpaa}`, `\eqref{wn}`) of
`PicardNewton_2_19_24.tex` (`arXiv:2402.12304v1`).

## Formalization Notes

In Algorithm 4.3 Step 3 (line 942 of `PicardNewton_2_19_24.tex`), the displayed formula writes
$\alpha^{k+1} = (\nabla \tilde{\tilde u}_{k+1}, \nabla(\tilde{\tilde u}_{k+1} -
\tilde u_{k+1})) / \|\nabla(\tilde{\tilde u}_{k+1} - \tilde u_{k+1})\|^2$ using the stage
iterates $\tilde{\tilde u}_{k+1}, \tilde u_{k+1}$ rather than the stage residuals
$w_2 = \tilde{\tilde u}_{k+1} - \tilde u_{k+1}$ and $w_1 = \tilde u_{k+1} - u_k$ specified by
the depth-$1$ undamped Anderson acceleration $g_{AP}$ in Section 4.1
(`\eqref{eqn:opt-v0}`--`\eqref{eqn:update-v0}`). Both the residual-minimizing Step 3
(`aaPicardWeight` / `IsAAPicardNewtonStep`) and the literal printed Step 3
(`algAAPNLiteralWeight` / `IsAAPicardNewtonLiteralStep`) are formalized below.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_12304

open AndersonAcceleration Bornology Filter MeasureTheory Metric Set SteadyNavierStokes
  TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instAAPNSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instAAPNSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instAAPNSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instAAPNSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instAAPNSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

/-! ### Domain-Agnostic Variational Helpers on Abstract Vector Spaces -/

section AbstractVariationalHelpers

private theorem oseen_affine_defect_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {x₀ x₁ y₀ y₁ yBar : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hs₀ : IsOseenPicardStep A bStar ν f x₀ y₀)
    (hs₁ : IsOseenPicardStep A bStar ν f x₁ y₁)
    (hsB : IsOseenPicardStep A bStar ν f (α₀ • x₀ + α₁ • x₁) yBar) (v : E) :
    ν * A ((α₀ • y₀ + α₁ • y₁) - yBar) v +
      bStar (α₀ • x₀ + α₁ • x₁) ((α₀ • y₀ + α₁ • y₁) - yBar) v +
      (α₀ * α₁) * bStar (x₀ - x₁) (y₀ - y₁) v = 0 := by
  set xBar := α₀ • x₀ + α₁ • x₁
  have h₀ : ν * A y₀ v + bStar x₀ y₀ v = f v := hs₀ v
  have h₁ : ν * A y₁ v + bStar x₁ y₁ v = f v := hs₁ v
  have hB : ν * A yBar v + bStar xBar yBar v = f v := hsB v
  have hx₀ : x₀ = xBar + α₁ • (x₀ - x₁) := by
    dsimp only [xBar]; rw [show α₀ = 1 - α₁ by linarith, sub_smul, one_smul, smul_sub]; abel
  have hx₁ : x₁ = xBar - α₀ • (x₀ - x₁) := by
    dsimp only [xBar]; rw [show α₁ = 1 - α₀ by linarith, sub_smul, one_smul, smul_sub]; abel
  have hb₀ : bStar x₀ y₀ v = bStar xBar y₀ v + α₁ * bStar (x₀ - x₁) y₀ v := by
    conv_lhs => rw [hx₀]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hb₁ : bStar x₁ y₁ v = bStar xBar y₁ v - α₀ * bStar (x₀ - x₁) y₁ v := by
    conv_lhs => rw [hx₁]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hA_lin : A ((α₀ • y₀ + α₁ • y₁) - yBar) v = α₀ * A y₀ v + α₁ * A y₁ v - A yBar v := by
    rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have hbB_lin : bStar xBar ((α₀ • y₀ + α₁ • y₁) - yBar) v =
      α₀ * bStar xBar y₀ v + α₁ * bStar xBar y₁ v - bStar xBar yBar v := by
    rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have hbD_lin : bStar (x₀ - x₁) (y₀ - y₁) v =
      bStar (x₀ - x₁) y₀ v - bStar (x₀ - x₁) y₁ v := by
    rw [map_sub (bStar (x₀ - x₁)), LinearMap.sub_apply]
  rw [hb₀] at h₀
  rw [hb₁] at h₁
  calc
    ν * A ((α₀ • y₀ + α₁ • y₁) - yBar) v +
        bStar xBar ((α₀ • y₀ + α₁ • y₁) - yBar) v +
        (α₀ * α₁) * bStar (x₀ - x₁) (y₀ - y₁) v
      = α₀ * (ν * A y₀ v + (bStar xBar y₀ v + α₁ * bStar (x₀ - x₁) y₀ v)) +
          α₁ * (ν * A y₁ v + (bStar xBar y₁ v - α₀ * bStar (x₀ - x₁) y₁ v)) -
          (ν * A yBar v + bStar xBar yBar v) := by
          rw [hA_lin, hbB_lin, hbD_lin]; ring
    _ = α₀ * f v + α₁ * f v - f v := by rw [h₀, h₁, hB]
    _ = (α₀ + α₁ - 1) * f v := by ring
    _ = 0 := by rw [hα]; ring

private theorem oseen_affine_defect_formNorm_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν M κ : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hκ : 0 ≤ κ)
    (hskew : ∀ w v : E, bStar w v v = 0)
    (hbBound : ∀ x y z : E, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : E →ₗ[ℝ] ℝ} {x₀ x₁ y₀ y₁ yBar : E} {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1)
    (hs₀ : IsOseenPicardStep A bStar ν f x₀ y₀)
    (hs₁ : IsOseenPicardStep A bStar ν f x₁ y₁)
    (hsB : IsOseenPicardStep A bStar ν f (α₀ • x₀ + α₁ • x₁) yBar)
    (hLipY : formNorm A (y₀ - y₁) ≤ κ * formNorm A (x₀ - x₁)) :
    formNorm A ((α₀ • y₀ + α₁ • y₁) - yBar) ≤
      (M * ν⁻¹ * κ) * |α₀| * |α₁| * formNorm A (x₀ - x₁) ^ 2 := by
  set gHat := (α₀ • y₀ + α₁ • y₁) - yBar
  by_cases hg0 : gHat = 0
  · rw [hg0, formNorm_zero]; positivity
  · have hg_pos : 0 < formNorm A gHat := (formNorm_pos_iff hA).mpr hg0
    have heq := oseen_affine_defect_eq hα hs₀ hs₁ hsB gHat
    rw [hskew _ gHat, add_zero, ← formNorm_sq hA gHat] at heq
    have hsq_eq : ν * formNorm A gHat ^ 2 = -((α₀ * α₁) * bStar (x₀ - x₁) (y₀ - y₁) gHat) := by
      linarith
    have habs : ν * formNorm A gHat ^ 2 ≤
        |α₀| * |α₁| * (M * formNorm A (x₀ - x₁) * formNorm A (y₀ - y₁) * formNorm A gHat) := by
      have hlhs : 0 ≤ ν * formNorm A gHat ^ 2 := by positivity
      calc
        ν * formNorm A gHat ^ 2 = |ν * formNorm A gHat ^ 2| := (abs_of_nonneg hlhs).symm
        _ = |α₀| * |α₁| * |bStar (x₀ - x₁) (y₀ - y₁) gHat| := by
              rw [hsq_eq, abs_neg, abs_mul, abs_mul]
        _ ≤ |α₀| * |α₁| * (M * formNorm A (x₀ - x₁) * formNorm A (y₀ - y₁) * formNorm A gHat) :=
              mul_le_mul_of_nonneg_left (hbBound _ _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcancel : ν * formNorm A gHat ≤
        |α₀| * |α₁| * M * formNorm A (x₀ - x₁) * formNorm A (y₀ - y₁) := by
      refine le_of_mul_le_mul_right ?_ hg_pos
      nlinarith
    have hstep1 : formNorm A gHat ≤
        ν⁻¹ * (|α₀| * |α₁| * M * formNorm A (x₀ - x₁)) * formNorm A (y₀ - y₁) := by
      rw [mul_assoc, le_inv_mul_iff₀ hν]
      exact hcancel.trans_eq (by ring)
    have hfnx : 0 ≤ formNorm A (x₀ - x₁) := formNorm_nonneg A (x₀ - x₁)
    calc
      formNorm A gHat
        ≤ ν⁻¹ * (|α₀| * |α₁| * M * formNorm A (x₀ - x₁)) * (κ * formNorm A (x₀ - x₁)) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hLipY (by positivity))
      _ = (M * ν⁻¹ * κ) * |α₀| * |α₁| * formNorm A (x₀ - x₁) ^ 2 := by ring

private theorem step_one_pair_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (x₀ x₁ : E) (α : ℝ) :
    (1 - α) • g x₀ + α • g x₁ = andersonStep g ![x₀, x₁] ![1 - α, α] 1 := by
  rw [andersonStep_one_eq_affineComb, ← affineComb_fin_two (g x₀) (g x₁) (1 - α) α]
  congr 1
  ext j; fin_cases j <;> rfl

private theorem same_right_affine_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : E) (α : ℝ) : (1 - α) • u + α • u = u := by
  rw [sub_smul, one_smul]; abel

private theorem sub_affine_two_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u u₂ u₁ : E) (α : ℝ) :
    u - ((1 - α) • u₂ + α • u₁) = (1 - α) • (u - u₂) + α • (u - u₁) := by
  simp only [smul_sub, sub_smul, one_smul]; abel

private theorem formNorm_affine_two_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (v₂ v₁ : E) (α : ℝ) :
    formNorm A ((1 - α) • v₂ + α • v₁) ≤ |1 - α| * formNorm A v₂ + |α| * formNorm A v₁ :=
  (formNorm_add_le hA ((1 - α) • v₂) (α • v₁)).trans_eq
    (by rw [formNorm_smul, formNorm_smul])

private theorem abstract_sub_affine_two_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {u u₀ u₁ u₂ : E} {α α_AA M_α : ℝ} (hα_nonneg : 0 ≤ α) (hα_bdd : |α_AA| ≤ M_α)
    (herr₁ : formNorm A (u - u₁) ≤ α * formNorm A (u - u₀))
    (herr₂ : formNorm A (u - u₂) ≤ α ^ 2 * formNorm A (u - u₀)) :
    formNorm A (u - ((1 - α_AA) • u₂ + α_AA • u₁)) ≤
        (|1 - α_AA| * α ^ 2 + |α_AA| * α) * formNorm A (u - u₀) ∧
      formNorm A (u - ((1 - α_AA) • u₂ + α_AA • u₁)) ≤
        ((1 + M_α) * α ^ 2 + M_α * α) * formNorm A (u - u₀) := by
  have hexact : formNorm A (u - ((1 - α_AA) • u₂ + α_AA • u₁)) ≤
      (|1 - α_AA| * α ^ 2 + |α_AA| * α) * formNorm A (u - u₀) := by
    rw [sub_affine_two_eq u u₂ u₁ α_AA]
    calc
      formNorm A ((1 - α_AA) • (u - u₂) + α_AA • (u - u₁))
        ≤ |1 - α_AA| * formNorm A (u - u₂) + |α_AA| * formNorm A (u - u₁) :=
            formNorm_affine_two_le hA (u - u₂) (u - u₁) α_AA
      _ ≤ |1 - α_AA| * (α ^ 2 * formNorm A (u - u₀)) +
            |α_AA| * (α * formNorm A (u - u₀)) :=
            add_le_add (mul_le_mul_of_nonneg_left herr₂ (abs_nonneg _))
              (mul_le_mul_of_nonneg_left herr₁ (abs_nonneg _))
      _ = (|1 - α_AA| * α ^ 2 + |α_AA| * α) * formNorm A (u - u₀) := by ring
  have h1mα : |1 - α_AA| ≤ 1 + M_α := by
    have htri := abs_sub (1 : ℝ) α_AA
    rw [abs_one] at htri; linarith
  have hrate_le : |1 - α_AA| * α ^ 2 + |α_AA| * α ≤ (1 + M_α) * α ^ 2 + M_α * α :=
    add_le_add (mul_le_mul_of_nonneg_right h1mα (sq_nonneg α))
      (mul_le_mul_of_nonneg_right hα_bdd hα_nonneg)
  exact ⟨hexact, hexact.trans (mul_le_mul_of_nonneg_right hrate_le (formNorm_nonneg _ _))⟩

private theorem abstract_newton_error_le_of_small_uHat {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν M : ℝ} (hM : 0 ≤ M)
    (hskew : ∀ w v : E, bStar w v v = 0)
    (hbBound : ∀ x y z : E, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : E →ₗ[ℝ] ℝ} {u uHat uNext : E}
    (hsol : IsWeakSteadyNSSolution A bStar ν f u)
    (hN : IsNewtonSteadyNSStep A bStar ν f uHat uNext)
    (huHat_lt : M * formNorm A uHat < ν) :
    formNorm A (u - uNext) ≤ (M / (ν - M * formNorm A uHat)) * formNorm A (u - uHat) ^ 2 := by
  set eNext := u - uNext
  set eHat := u - uHat
  have hdenom : 0 < ν - M * formNorm A uHat := sub_pos.mpr huHat_lt
  by_cases he0 : eNext = 0
  · rw [he0, formNorm_zero]; positivity
  · have he_pos : 0 < formNorm A eNext := (formNorm_pos_iff hA).mpr he0
    have herr := newton_step_error_eq_neg_sq hsol hN eNext
    rw [hskew uHat eNext, add_zero, ← formNorm_sq hA eNext] at herr
    have hnu_eq : ν * formNorm A eNext ^ 2 =
        -bStar eNext uHat eNext - bStar eHat eHat eNext := by linarith
    have hnu_pos : 0 < ν := (mul_nonneg hM (formNorm_nonneg _ _)).trans_lt huHat_lt
    have habs : ν * formNorm A eNext ^ 2 ≤
        M * formNorm A eNext * formNorm A uHat * formNorm A eNext +
          M * formNorm A eHat * formNorm A eHat * formNorm A eNext := by
      have hlhs : 0 ≤ ν * formNorm A eNext ^ 2 := by positivity
      calc
        ν * formNorm A eNext ^ 2 = |ν * formNorm A eNext ^ 2| := (abs_of_nonneg hlhs).symm
        _ = |(-bStar eNext uHat eNext) + (-bStar eHat eHat eNext)| := by
              rw [hnu_eq, sub_eq_add_neg]
        _ ≤ |-bStar eNext uHat eNext| + |-bStar eHat eHat eNext| := abs_add_le _ _
        _ ≤ M * formNorm A eNext * formNorm A uHat * formNorm A eNext +
              M * formNorm A eHat * formNorm A eHat * formNorm A eNext := by
              rw [abs_neg, abs_neg]; exact add_le_add (hbBound _ _ _) (hbBound _ _ _)
    have hmul : (ν - M * formNorm A uHat) * formNorm A eNext ≤ M * formNorm A eHat ^ 2 := by
      refine le_of_mul_le_mul_right ?_ he_pos
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' hdenom]
    exact hmul

private theorem abstract_newton_error_le_of_nonsingular {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {L_u : E → E →ₗ[ℝ] ℝ} {ν M δ : ℝ} {f : E →ₗ[ℝ] ℝ} {u uHat uNext : E}
    (hL_apply : ∀ w v : E, L_u w v = ν * A w v + bStar u w v + bStar w u v)
    (hM : 0 ≤ M)
    (hbBound : ∀ x y z : E, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hsol : IsWeakSteadyNSSolution A bStar ν f u)
    (hInfSup : ∀ w : E, δ * formNorm A w ≤ dualFormNorm A (L_u w))
    (hN : IsNewtonSteadyNSStep A bStar ν f uHat uNext) :
    (δ - 2 * M * formNorm A (u - uHat)) * formNorm A (u - uNext) ≤
      M * formNorm A (u - uHat) ^ 2 := by
  set eNext := u - uNext
  set eHat := u - uHat
  have hfne : 0 ≤ formNorm A eHat := formNorm_nonneg A eHat
  have hfnn : 0 ≤ formNorm A eNext := formNorm_nonneg A eNext
  have hC_nonneg : 0 ≤ 2 * M * formNorm A eHat * formNorm A eNext + M * formNorm A eHat ^ 2 := by
    positivity
  have hdual : dualFormNorm A (L_u eNext) ≤
      2 * M * formNorm A eHat * formNorm A eNext + M * formNorm A eHat ^ 2 := by
    refine dualFormNorm_le_of_forall_le hC_nonneg fun v ↦ ?_
    have herr := newton_step_linearized_error_eq hsol hN v
    have happ : L_u eNext v = bStar eHat eNext v + bStar eNext eHat v - bStar eHat eHat v := by
      rw [hL_apply, herr]
    rw [happ, sub_eq_add_neg]
    calc
      |(bStar eHat eNext v + bStar eNext eHat v) + (-bStar eHat eHat v)|
        ≤ |bStar eHat eNext v| + |bStar eNext eHat v| + |bStar eHat eHat v| := by
            have h1 := abs_add_le (bStar eHat eNext v + bStar eNext eHat v) (-bStar eHat eHat v)
            have h2 := abs_add_le (bStar eHat eNext v) (bStar eNext eHat v)
            rw [abs_neg] at h1; linarith
      _ ≤ M * formNorm A eHat * formNorm A eNext * formNorm A v +
            M * formNorm A eNext * formNorm A eHat * formNorm A v +
            M * formNorm A eHat * formNorm A eHat * formNorm A v :=
            add_le_add (add_le_add (hbBound _ _ _) (hbBound _ _ _)) (hbBound _ _ _)
      _ = (2 * M * formNorm A eHat * formNorm A eNext + M * formNorm A eHat ^ 2) *
            formNorm A v := by ring
  linarith [hInfSup eNext]

private theorem isOseenPicardStep_zero_rhs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ) (uPrev : E) :
    IsOseenPicardStep A bStar ν 0 uPrev 0 := by
  rw [isOseenPicardStep_iff]
  intro v
  simp

private theorem isNewtonSteadyNSStep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ) :
    IsNewtonSteadyNSStep A bStar ν 0 0 0 := by
  rw [isNewtonSteadyNSStep_iff]
  intro v
  simp

private theorem zero_stage_diff_ne_zero {E : Type*} [AddCommGroup E] {u : E} (hu : u ≠ 0) :
    ((0 : E) - 0) - (0 - u) ≠ 0 := by simpa using hu

end AbstractVariationalHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Section 4.1: Steady-NSE Depth-One AA Gain Bound and Mesh Independence -/

section SteadyNSEAndersonGain

section SubspaceGain

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

/-- Exact variational equation for the two-point affine interpolation defect
$\hat g := (\alpha_0 g_P(x_0) + \alpha_1 g_P(x_1)) - g_P(\alpha_0 x_0 + \alpha_1 x_1)$ of the
Oseen--Picard operator $g_P$ when $\alpha_0 + \alpha_1 = 1$:
$\nu (\nabla \hat g, \nabla v) + b^*(\bar x, \hat g, v) +
\alpha_0 \alpha_1 b^*(x_0 - x_1, g_P(x_0) - g_P(x_1), v) = 0$ for all $v \in V_h$. -/
theorem affine_defect_subspaceOseenPicardMap_eq [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) (x₀ x₁ : Vh) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) (v : Vh) :
    ν * galerkinGradForm Vh
        ((α₀ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₀ +
          α₁ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₁) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f (α₀ • x₀ + α₁ • x₁)) v +
      galerkinTemamForm hb hd1 hd3 Vh (α₀ • x₀ + α₁ • x₁)
        ((α₀ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₀ +
          α₁ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₁) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f (α₀ • x₀ + α₁ • x₁)) v +
      (α₀ * α₁) * galerkinTemamForm hb hd1 hd3 Vh (x₀ - x₁)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₀ -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₁) v = 0 :=
  oseen_affine_defect_eq hα
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f x₀)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f x₁)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f (α₀ • x₀ + α₁ • x₁)) v

/-- Sharp two-point affine interpolation defect bound for the steady Navier--Stokes Oseen--Picard
operator $g_P$: for $\alpha_0 + \alpha_1 = 1$ and $\bar x = \alpha_0 x_0 + \alpha_1 x_1$,
$\|\nabla((\alpha_0 g_P(x_0) + \alpha_1 g_P(x_1)) - g_P(\bar x))\| \le
(M \nu^{-1} \alpha) |\alpha_0| |\alpha_1| \|\nabla(x_0 - x_1)\|^2$, corresponding to effective
derivative-Lipschitz constant $\hat\kappa_g = 2 M \nu^{-1} \alpha$. -/
theorem formNorm_affine_defect_subspaceOseenPicardMap_le [CompleteSpace Vh] {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) (x₀ x₁ : Vh) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    formNorm (galerkinGradForm Vh)
        ((α₀ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₀ +
          α₁ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₁) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f (α₀ • x₀ + α₁ • x₁)) ≤
      (M * ν⁻¹ * steadyNSAlpha M ν f) * |α₀| * |α₁| *
        formNorm (galerkinGradForm Vh) (x₀ - x₁) ^ 2 :=
  oseen_affine_defect_formNorm_le (isInnerProductForm_galerkinGradForm hb Vh)
    hν hM (steadyNSAlpha_nonneg hM ν f) (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound hα
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f x₀)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f x₁)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f (α₀ • x₀ + α₁ • x₁))
    (formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν hM hbBound f x₀ x₁)

private theorem formNorm_affineComb_defect_subspaceOseenPicardMap_le [CompleteSpace Vh] {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) (x_k x_prev : Vh) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    formNorm (galerkinGradForm Vh)
        ((α₀ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x_k +
          α₁ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x_prev) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f (affineComb ![x_k, x_prev] ![α₀, α₁])) ≤
      ((2 * M * ν⁻¹ * steadyNSAlpha M ν f) / 2) * |α₀| * |α₁| *
        formNorm (galerkinGradForm Vh) (x_k - x_prev) ^ 2 := by
  rw [affineComb_fin_two]
  exact (formNorm_affine_defect_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν hM hbBound f
    x_k x_prev hα).trans_eq (by ring)

/-- Sharp steady Navier--Stokes depth-one damped Anderson residual bound (with coefficient
$M \nu^{-1} \alpha = \hat\kappa_g / 2$) for the Oseen--Picard operator $g_P$ on $V_h$. -/
theorem formNorm_andersonResidual_steadyNS_andersonStep_le_half [CompleteSpace Vh] {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) {x_k x_prev : Vh} {α₀ α₁ θ_prev β_k β_prev σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hσ_pos : 0 < σ)
    (hσ : σ * formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k -
          andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hPrev : formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) *
        formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hα : IsAndersonMinimizer (galerkinGradForm Vh)
      ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁]) :
    formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
          (andersonStep (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
            ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain (galerkinGradForm Vh)
          ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
            andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁])
        θ_prev β_k β_prev (steadyNSAlpha M ν f) (M * ν⁻¹ * steadyNSAlpha M ν f) σ
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k))
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev)) := by
  have hα_nonneg : 0 ≤ steadyNSAlpha M ν f := steadyNSAlpha_nonneg hM ν f
  have hκHat : 0 ≤ 2 * M * ν⁻¹ * steadyNSAlpha M ν f := by positivity
  have hbd := formNorm_andersonResidual_andersonStep_le_half
    (isInnerProductForm_galerkinGradForm hb Vh) hβ_k_pos hβ_k_le hκHat hσ_pos
    (formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν hM hbBound f _ _)
    (formNorm_affineComb_defect_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν hM hbBound f
      x_k x_prev hα.add_eq_one_of_fin_two) hσ hPrev hα
  rwa [show (2 * M * ν⁻¹ * steadyNSAlpha M ν f) / 2 = M * ν⁻¹ * steadyNSAlpha M ν f by ring]
    at hbd

/-- Steady Navier--Stokes depth-one damped Anderson residual bound for the Oseen--Picard
operator $g_P$ with $\kappa_g = \alpha$ and $\hat\kappa_g = 2 M \nu^{-1} \alpha$ under residual
nondegeneracy $\sigma > 0$. -/
theorem formNorm_andersonResidual_steadyNS_andersonStep_le [CompleteSpace Vh] {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) {x_k x_prev : Vh} {α₀ α₁ θ_prev β_k β_prev σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hσ_pos : 0 < σ)
    (hσ : σ * formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k -
          andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hPrev : formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) *
        formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hα : IsAndersonMinimizer (galerkinGradForm Vh)
      ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁]) :
    formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
          (andersonStep (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
            ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain (galerkinGradForm Vh)
          ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
            andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁])
        θ_prev β_k β_prev (steadyNSAlpha M ν f) (2 * M * ν⁻¹ * steadyNSAlpha M ν f) σ
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k))
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev)) := by
  have hα_nonneg : 0 ≤ steadyNSAlpha M ν f := steadyNSAlpha_nonneg hM ν f
  have hκHat : 0 ≤ 2 * M * ν⁻¹ * steadyNSAlpha M ν f := by positivity
  exact formNorm_andersonResidual_andersonStep_le
    (isInnerProductForm_galerkinGradForm hb Vh) hβ_k_pos hβ_k_le hκHat hσ_pos
    (formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν hM hbBound f _ _)
    (formNorm_affineComb_defect_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν hM hbBound f
      x_k x_prev hα.add_eq_one_of_fin_two) hσ hPrev hα

/-- Contractive small-data specialization of the steady Navier--Stokes depth-one Anderson
residual bound: when $\alpha < 1$, $g_P$ is contractive and residual nondegeneracy holds
automatically with $\sigma = 1 - \alpha > 0$. -/
theorem formNorm_andersonResidual_steadyNS_andersonStep_le_of_alpha_lt_one [CompleteSpace Vh]
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} (hα_lt : steadyNSAlpha M ν f < 1)
    {x_k x_prev : Vh} {α₀ α₁ θ_prev β_k β_prev : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1)
    (hPrev : formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      ((1 - steadyNSAlpha M ν f)⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) *
        formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hα : IsAndersonMinimizer (galerkinGradForm Vh)
      ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁]) :
    formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
          (andersonStep (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
            ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound
        (andersonGain (galerkinGradForm Vh)
          ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
            andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁])
        θ_prev β_k β_prev (steadyNSAlpha M ν f)
        (2 * M * ν⁻¹ * steadyNSAlpha M ν f) (1 - steadyNSAlpha M ν f)
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k))
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev)) := by
  have hα_nonneg : 0 ≤ steadyNSAlpha M ν f := steadyNSAlpha_nonneg hM ν f
  have hκHat : 0 ≤ 2 * M * ν⁻¹ * steadyNSAlpha M ν f := by positivity
  exact formNorm_andersonResidual_andersonStep_le_of_contractive
    (isInnerProductForm_galerkinGradForm hb Vh) hβ_k_pos hβ_k_le hα_lt hκHat
    (formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν hM hbBound f)
    (formNorm_affineComb_defect_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν hM hbBound f
      x_k x_prev hα.add_eq_one_of_fin_two) hPrev hα

/-- Sharp two-point affine interpolation defect bound for $g_P$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_affine_defect_subspaceOseenPicardMap_le_temamConst [CompleteSpace Vh] {ν : ℝ}
    (hν : 0 < ν) (f : StrongDual ℝ Vh) (x₀ x₁ : Vh) {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    formNorm (galerkinGradForm Vh)
        ((α₀ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₀ +
          α₁ • subspaceOseenPicardMap hb hd1 hd3 Vh hν f x₁) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f (α₀ • x₀ + α₁ • x₁)) ≤
      (temamConst hb hd1 hd3 * ν⁻¹ * steadyNSAlpha (temamConst hb hd1 hd3) ν f) * |α₀| * |α₁| *
        formNorm (galerkinGradForm Vh) (x₀ - x₁) ^ 2 :=
  formNorm_affine_defect_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν
    (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f x₀ x₁ hα

/-- Steady Navier--Stokes depth-one damped Anderson residual bound for $g_P$ with canonical Temam
constant $M = \mathrm{temamConst}$ under residual nondegeneracy $\sigma > 0$. -/
theorem formNorm_andersonResidual_steadyNS_andersonStep_le_temamConst [CompleteSpace Vh] {ν : ℝ}
    (hν : 0 < ν) (f : StrongDual ℝ Vh) {x_k x_prev : Vh} {α₀ α₁ θ_prev β_k β_prev σ : ℝ}
    (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1) (hσ_pos : 0 < σ)
    (hσ : σ * formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤ formNorm (galerkinGradForm Vh)
      (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k -
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hPrev : formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      (σ⁻¹ * Real.sqrt (1 - θ_prev ^ 2) + β_prev * θ_prev) * formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hα : IsAndersonMinimizer (galerkinGradForm Vh)
      ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁]) :
    formNorm (galerkinGradForm Vh) (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
      (andersonStep (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound (andersonGain (galerkinGradForm Vh)
        ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
          andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁])
        θ_prev β_k β_prev (steadyNSAlpha (temamConst hb hd1 hd3) ν f)
        (2 * temamConst hb hd1 hd3 * ν⁻¹ * steadyNSAlpha (temamConst hb hd1 hd3) ν f) σ
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k))
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev)) :=
  formNorm_andersonResidual_steadyNS_andersonStep_le hb hd1 hd3 Vh hν
    (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
    f hβ_k_pos hβ_k_le hσ_pos hσ hPrev hα

/-- Contractive small-data specialization of the steady Navier--Stokes depth-one Anderson residual
bound with canonical Temam constant $M = \mathrm{temamConst}$ ($\sigma = 1 - \alpha > 0$). -/
theorem formNorm_andersonResidual_steadyNS_temamConst_of_alpha_lt_one
    [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    (hα_lt : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1)
    {x_k x_prev : Vh} {α₀ α₁ θ_prev β_k β_prev : ℝ} (hβ_k_pos : 0 < β_k) (hβ_k_le : β_k ≤ 1)
    (hPrev : formNorm (galerkinGradForm Vh) (x_k - x_prev) ≤
      ((1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f)⁻¹ * Real.sqrt (1 - θ_prev ^ 2) +
        β_prev * θ_prev) * formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev))
    (hα : IsAndersonMinimizer (galerkinGradForm Vh)
      ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁]) :
    formNorm (galerkinGradForm Vh) (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
      (andersonStep (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) ![x_k, x_prev] ![α₀, α₁] β_k)) ≤
      depthOneGainBound (andersonGain (galerkinGradForm Vh)
        ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k,
          andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev] ![α₀, α₁])
        θ_prev β_k β_prev (steadyNSAlpha (temamConst hb hd1 hd3) ν f)
        (2 * temamConst hb hd1 hd3 * ν⁻¹ * steadyNSAlpha (temamConst hb hd1 hd3) ν f)
        (1 - steadyNSAlpha (temamConst hb hd1 hd3) ν f)
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_k))
        (formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) x_prev)) :=
  formNorm_andersonResidual_steadyNS_andersonStep_le_of_alpha_lt_one hb hd1 hd3 Vh hν
    (temamConst_pos hb hd1 hd3).le (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh)
    hα_lt hβ_k_pos hβ_k_le hPrev hα

end SubspaceGain

/-- Subspace-independent (mesh-independent) bound on the discrete data parameter $\alpha$:
for any conforming velocity subspace $V_h \le H^1_0(\Omega; \mathbb{R}^d)$ and ambient forcing
$F \in H^{-1}(\Omega; \mathbb{R}^d)$, the subspace parameter
`steadyNSAlpha M ν (F.comp Vh.subtypeL)` is uniformly bounded by the ambient constant
$M \nu^{-2} \|F\|_{H^{-1}(\Omega)}$ independently of $V_h$. -/
theorem steadyNSAlpha_le_ambient (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) {M : ℝ} (hM : 0 ≤ M) (ν : ℝ)
    (F : StrongDual ℝ (SobolevH10Vec Ω)) :
    steadyNSAlpha M ν (F.comp Vh.subtypeL) ≤
      M * ν⁻¹ ^ 2 * dualFormNorm (velocityGradForm Ω) F.toLinearMap := by
  obtain ⟨c, hc_pos, hc⟩ := exists_mul_norm_le_formNorm_velocityGradForm hb
  have hbdd : ∃ C : ℝ, ∀ v : SobolevH10Vec Ω,
      |F.toLinearMap v| ≤ C * formNorm (velocityGradForm Ω) v := by
    refine ⟨‖F‖ * c⁻¹, fun v ↦ ?_⟩
    have hFv : |F v| ≤ ‖F‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using F.le_opNorm v
    have hnorm : ‖v‖ ≤ c⁻¹ * formNorm (velocityGradForm Ω) v :=
      (le_inv_mul_iff₀ hc_pos).mpr (hc v)
    exact hFv.trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg F)).trans_eq (by ring))
  have hcomp : (F.comp Vh.subtypeL).toLinearMap = F.toLinearMap.comp Vh.subtype := rfl
  rw [steadyNSAlpha_eq_mul, hcomp]
  exact mul_le_mul_of_nonneg_left (dualFormNorm_galerkinGradForm_le Vh hbdd) (by positivity)

/-- Subspace-independent (mesh-independent) Lipschitz bound for the steady Navier--Stokes
Oseen--Picard operator $g_P$ on any complete conforming subspace $V_h \le H^1_0(\Omega;
\mathbb{R}^d)$. -/
theorem formNorm_subspaceOseenPicardMap_sub_le_ambient
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (F : StrongDual ℝ (SobolevH10Vec Ω)) (u₁ u₂ : Vh) :
    formNorm (galerkinGradForm Vh)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν (F.comp Vh.subtypeL) u₁ -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν (F.comp Vh.subtypeL) u₂) ≤
      (temamConst hb hd1 hd3 * ν⁻¹ ^ 2 * dualFormNorm (velocityGradForm Ω) F.toLinearMap) *
        formNorm (galerkinGradForm Vh) (u₁ - u₂) := by
  have hM := (temamConst_pos hb hd1 hd3).le
  exact (formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν hM
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) (F.comp Vh.subtypeL) u₁ u₂).trans
    (mul_le_mul_of_nonneg_right
      (steadyNSAlpha_le_ambient hb Vh hM ν F) (formNorm_nonneg _ _))

end SteadyNSEAndersonGain

/-! ### Section 4.2: Algorithm 4.3 — AAPicard--Newton ($m = 1$, No Relaxation) -/

section AAPicardNewtonAlgorithm

section ResidualMinimizingStep3

/-- Residual-minimizing depth-$1$ Anderson mixing weight on the two Picard stage residuals
$w_2 = \tilde{\tilde u}_{k+1} - \tilde u_{k+1}$ and $w_1 = \tilde u_{k+1} - u_k$:
$\alpha^{k+1} = (\nabla w_2, \nabla(w_2 - w_1)) / \|\nabla(w_2 - w_1)\|^2$. -/
def aaPicardWeight (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k uTilde uTildeTilde : Vh) : ℝ :=
  galerkinGradForm Vh (uTildeTilde - uTilde) ((uTildeTilde - uTilde) - (uTilde - u_k)) /
    formNorm (galerkinGradForm Vh) ((uTildeTilde - uTilde) - (uTilde - u_k)) ^ 2

/-- Definitional formula unfolding `aaPicardWeight`. -/
theorem aaPicardWeight_def (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k uTilde uTildeTilde : Vh) :
    aaPicardWeight Vh u_k uTilde uTildeTilde =
      galerkinGradForm Vh (uTildeTilde - uTilde) ((uTildeTilde - uTilde) - (uTilde - u_k)) /
        formNorm (galerkinGradForm Vh) ((uTildeTilde - uTilde) - (uTilde - u_k)) ^ 2 := by rfl

/-- Identification of `aaPicardWeight` with `andersonOneWeight` on the stage residuals
$(w_2, w_1) = (\tilde{\tilde u}_{k+1} - \tilde u_{k+1}, \tilde u_{k+1} - u_k)$. -/
theorem aaPicardWeight_eq_andersonOneWeight (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (u_k uTilde uTildeTilde : Vh) :
    aaPicardWeight Vh u_k uTilde uTildeTilde =
      andersonOneWeight (galerkinGradForm Vh) (uTildeTilde - uTilde) (uTilde - u_k) := by
  rw [aaPicardWeight_def, andersonOneWeight_def]

@[simp, grind =]
theorem aaPicardWeight_self (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    aaPicardWeight Vh u u u = 0 := by
  rw [aaPicardWeight_eq_andersonOneWeight, sub_self, andersonOneWeight_self]

/-- Residual-minimizing depth-$1$ undamped Anderson half-step
$\hat u_{k+1} = (1 - \alpha^{k+1}) \tilde{\tilde u}_{k+1} + \alpha^{k+1} \tilde u_{k+1}$. -/
def aaPicardHalfStep (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k uTilde uTildeTilde : Vh) : Vh :=
  let α := aaPicardWeight Vh u_k uTilde uTildeTilde
  (1 - α) • uTildeTilde + α • uTilde

/-- Definitional formula unfolding `aaPicardHalfStep`. -/
theorem aaPicardHalfStep_def (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k uTilde uTildeTilde : Vh) :
    aaPicardHalfStep Vh u_k uTilde uTildeTilde =
      (1 - aaPicardWeight Vh u_k uTilde uTildeTilde) • uTildeTilde +
        aaPicardWeight Vh u_k uTilde uTildeTilde • uTilde := by rfl

@[simp, grind =]
theorem aaPicardHalfStep_same_right (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k u : Vh) :
    aaPicardHalfStep Vh u_k u u = u := by
  rw [aaPicardHalfStep_def]
  exact same_right_affine_eq u (aaPicardWeight Vh u_k u u)

/-- Least-squares optimality of `aaPicardWeight`: for any bounded domain $\Omega$, the weight pair
$(1 - \alpha^{k+1}, \alpha^{k+1})$ minimizes $\|\nabla((1 - \alpha') w_2 + \alpha' w_1)\|$ over all
unit-sum affine weights, including when $w_2 = w_1$. -/
theorem isAndersonMinimizer_aaPicardWeight (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k uTilde uTildeTilde : Vh) :
    IsAndersonMinimizer (galerkinGradForm Vh) ![uTildeTilde - uTilde, uTilde - u_k]
      ![1 - aaPicardWeight Vh u_k uTilde uTildeTilde,
        aaPicardWeight Vh u_k uTilde uTildeTilde] := by
  rw [aaPicardWeight_eq_andersonOneWeight]
  exact isAndersonMinimizer_andersonOneWeight (isInnerProductForm_galerkinGradForm hb Vh) _ _

/-- Equivalence between `aaPicardHalfStep` on two consecutive Picard stages and one undamped
($\beta = 1$) depth-$1$
`andersonStep` of $g_P$ on history window $(\tilde u_{k+1}, u_k)$. -/
theorem aaPicardHalfStep_eq_andersonStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh]
    {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ Vh) (u_k : Vh) :
    aaPicardHalfStep Vh u_k (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f
          (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k)) =
      andersonStep (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
        ![subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k, u_k]
        ![1 - aaPicardWeight Vh u_k (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k)
            (subspaceOseenPicardMap hb hd1 hd3 Vh hν f
              (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k)),
          aaPicardWeight Vh u_k (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k)
            (subspaceOseenPicardMap hb hd1 hd3 Vh hν f
              (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k))] 1 := by
  rw [aaPicardHalfStep_def]
  exact step_one_pair_eq (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) _ u_k _

/-- Stage-residual norm contraction of `aaPicardWeight`:
$\|\nabla((1 - \alpha^{k+1}) w_2 + \alpha^{k+1} w_1)\| \le \|\nabla w_2\|$. -/
theorem formNorm_aaPicardWeight_residual_le (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u_k uTilde uTildeTilde : Vh) :
    formNorm (galerkinGradForm Vh)
        ((1 - aaPicardWeight Vh u_k uTilde uTildeTilde) • (uTildeTilde - uTilde) +
          aaPicardWeight Vh u_k uTilde uTildeTilde • (uTilde - u_k)) ≤
      formNorm (galerkinGradForm Vh) (uTildeTilde - uTilde) := by
  simpa only [affineComb_fin_two, Matrix.cons_val_zero] using
    (isAndersonMinimizer_aaPicardWeight hb Vh u_k uTilde uTildeTilde).formNorm_affineComb_le_zero

/-- Fixed-point consistency of `aaPicardHalfStep`: if $u^* \in V_h$ is a weak steady
Navier--Stokes solution, then Steps 1--3 leave $u^*$ invariant. -/
theorem aaPicardHalfStep_eq_of_isWeakSteadyNSSolution
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {uStar : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap uStar) :
    aaPicardHalfStep Vh uStar (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uStar)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f
          (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uStar)) = uStar := by
  have hfix :=
    (subspaceOseenPicardMap_fixed_iff_isWeakSteadyNSSolution hb hd1 hd3 Vh hν f uStar).mpr hsol
  rw [hfix, hfix, aaPicardHalfStep_same_right]

/-- Picard residual bound for the undamped depth-$1$ Anderson half-step $\hat u_{k+1}$,
instantiating the depth-one residual bound at $\beta_k = 1$, $\theta_{k-1} = 1$, and
$\beta_{k-1} = 1$. -/
theorem formNorm_andersonResidual_aaPicardHalfStep_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) {u_k : Vh} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ : σ * formNorm (galerkinGradForm Vh)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k - u_k) ≤
      formNorm (galerkinGradForm Vh)
        ((subspaceOseenPicardMap hb hd1 hd3 Vh hν f
            (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k) -
          (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k - u_k))) :
    let uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k
    let uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh hν f uTilde
    let α_AA := aaPicardWeight Vh u_k uTilde uTildeTilde
    formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
          (aaPicardHalfStep Vh u_k uTilde uTildeTilde)) ≤
      depthOneGainBound
        (andersonGain (galerkinGradForm Vh) ![uTildeTilde - uTilde, uTilde - u_k]
          ![1 - α_AA, α_AA])
        1 1 1 (steadyNSAlpha M ν f) (2 * M * ν⁻¹ * steadyNSAlpha M ν f) σ
        (formNorm (galerkinGradForm Vh) (uTildeTilde - uTilde))
        (formNorm (galerkinGradForm Vh) (uTilde - u_k)) := by
  set uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k
  set uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh hν f uTilde
  set α_AA := aaPicardWeight Vh u_k uTilde uTildeTilde
  have hw₂ : andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) uTilde =
      uTildeTilde - uTilde := andersonResidual_apply _ _
  have hw₁ : andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) u_k =
      uTilde - u_k := andersonResidual_apply _ _
  have hσ' : σ * formNorm (galerkinGradForm Vh) (uTilde - u_k) ≤
      formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) uTilde -
          andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) u_k) := by
    rwa [hw₂, hw₁]
  have hPrev : formNorm (galerkinGradForm Vh) (uTilde - u_k) ≤
      (σ⁻¹ * Real.sqrt (1 - (1 : ℝ) ^ 2) + (1 : ℝ) * 1) *
        formNorm (galerkinGradForm Vh)
          (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) u_k) := by
    rw [hw₁]; norm_num
  have hmin : IsAndersonMinimizer (galerkinGradForm Vh)
      ![andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) uTilde,
        andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f) u_k]
      ![1 - α_AA, α_AA] := by
    rw [hw₂, hw₁]
    exact isAndersonMinimizer_aaPicardWeight hb Vh u_k uTilde uTildeTilde
  change formNorm (galerkinGradForm Vh)
      (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
        (aaPicardHalfStep Vh u_k uTilde uTildeTilde)) ≤ _
  rw [aaPicardHalfStep_eq_andersonStep hb hd1 hd3 Vh hν f u_k, ← hw₂, ← hw₁]
  exact formNorm_andersonResidual_steadyNS_andersonStep_le hb hd1 hd3 Vh hν hM hbBound f
    zero_lt_one (le_refl (1 : ℝ)) hσ_pos hσ' hPrev hmin

/-- One full four-step transition of depth-$1$ undamped AAPicard--Newton with
residual-minimizing mixing: two Oseen--Picard stages produce $\tilde u$ and $\tilde{\tilde u}$,
`aaPicardHalfStep` forms $\hat u$, and a variational Newton step produces $u_{\mathrm{next}}$. -/
def IsAAPicardNewtonStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (uPrev uTilde uTildeTilde uHat uNext : Vh) : Prop :=
  IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uPrev uTilde ∧
    IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
      uTilde uTildeTilde ∧
    uHat = aaPicardHalfStep Vh uPrev uTilde uTildeTilde ∧
    IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uHat uNext

/-- Definitional formula unfolding `IsAAPicardNewtonStep`. -/
theorem isAAPicardNewtonStep_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (uPrev uTilde uTildeTilde uHat uNext : Vh) :
    IsAAPicardNewtonStep hb hd1 hd3 Vh ν f uPrev uTilde uTildeTilde uHat uNext =
      (IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
          uPrev uTilde ∧
        IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
          uTilde uTildeTilde ∧
        uHat = aaPicardHalfStep Vh uPrev uTilde uTildeTilde ∧
        IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
          uHat uNext) := by rfl

@[simp, grind =]
theorem isAAPicardNewtonStep_iff {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {Vh : Submodule ℝ (SobolevH10Vec Ω)} {ν : ℝ}
    {f : Vh →ₗ[ℝ] ℝ} {uPrev uTilde uTildeTilde uHat uNext : Vh} :
    IsAAPicardNewtonStep hb hd1 hd3 Vh ν f uPrev uTilde uTildeTilde uHat uNext ↔
      IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
        uPrev uTilde ∧
      IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
        uTilde uTildeTilde ∧
      uHat = aaPicardHalfStep Vh uPrev uTilde uTildeTilde ∧
      IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
        uHat uNext := by exact Iff.rfl

/-- Trajectory predicate for depth-$1$ undamped AAPicard--Newton with residual-minimizing
mixing. -/
def IsAAPicardNewtonTrajectory (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (uSeq uTildeSeq uTildeTildeSeq uHatSeq : ℕ → Vh) : Prop :=
  ∀ k : ℕ, IsAAPicardNewtonStep hb hd1 hd3 Vh ν f
    (uSeq k) (uTildeSeq k) (uTildeTildeSeq k) (uHatSeq k) (uSeq (k + 1))

/-- Definitional formula unfolding `IsAAPicardNewtonTrajectory`. -/
theorem isAAPicardNewtonTrajectory_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (uSeq uTildeSeq uTildeTildeSeq uHatSeq : ℕ → Vh) :
    IsAAPicardNewtonTrajectory hb hd1 hd3 Vh ν f uSeq uTildeSeq uTildeTildeSeq uHatSeq =
      (∀ k : ℕ, IsAAPicardNewtonStep hb hd1 hd3 Vh ν f
        (uSeq k) (uTildeSeq k) (uTildeTildeSeq k) (uHatSeq k) (uSeq (k + 1))) := by rfl

@[simp, grind =]
theorem isAAPicardNewtonTrajectory_iff {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {Vh : Submodule ℝ (SobolevH10Vec Ω)} {ν : ℝ}
    {f : Vh →ₗ[ℝ] ℝ} {uSeq uTildeSeq uTildeTildeSeq uHatSeq : ℕ → Vh} :
    IsAAPicardNewtonTrajectory hb hd1 hd3 Vh ν f uSeq uTildeSeq uTildeTildeSeq uHatSeq ↔
      ∀ k : ℕ, IsAAPicardNewtonStep hb hd1 hd3 Vh ν f
        (uSeq k) (uTildeSeq k) (uTildeTildeSeq k) (uHatSeq k) (uSeq (k + 1)) := by exact Iff.rfl

/-- Fixed-point characterization of `IsAAPicardNewtonStep`: a velocity $u \in V_h$ is a stationary
point $(u, u, u, u, u)$ of `IsAAPicardNewtonStep` if and only if $u$ is a weak steady
Navier--Stokes solution. -/
theorem isAAPicardNewtonStep_self_iff_isWeakSteadyNSSolution
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (u : Vh) :
    IsAAPicardNewtonStep hb hd1 hd3 Vh ν f u u u u u ↔
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f u := by
  rw [isAAPicardNewtonStep_iff, ← isWeakSteadyNSSolution_iff_isOseenPicardStep_self,
    ← isWeakSteadyNSSolution_iff_isNewtonSteadyNSStep_self, aaPicardHalfStep_same_right]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, rfl, h⟩⟩

/-- Bounded-weight half-step stability for `aaPicardHalfStep`: if $|\alpha^{k+1}| \le M_\alpha$,
then
$\|\nabla \hat u_{k+1}\| \le (1 + 2 M_\alpha) \nu^{-1} \|f\|_{V_h'}$. -/
theorem formNorm_aaPicardHalfStep_le_of_abs_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) {ν M_α : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    {u_k uTilde uTildeTilde : Vh}
    (hs₁ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u_k uTilde)
    (hs₂ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uTilde uTildeTilde)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α) :
    formNorm (galerkinGradForm Vh) (aaPicardHalfStep Vh u_k uTilde uTildeTilde) ≤
      (1 + 2 * M_α) * ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by
  have hG := isInnerProductForm_galerkinGradForm hb Vh
  set α_AA := aaPicardWeight Vh u_k uTilde uTildeTilde
  have hb₁ := formNorm_le_dualFormNorm_of_isOseenPicardStep hG hν
    (dualFormNorm_strongDual_bdd hb Vh f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh u_k uTilde) hs₁
  have hb₂ := formNorm_le_dualFormNorm_of_isOseenPicardStep hG hν
    (dualFormNorm_strongDual_bdd hb Vh f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh uTilde uTildeTilde) hs₂
  have h1mα : |1 - α_AA| ≤ 1 + M_α := by
    have htri := abs_sub (1 : ℝ) α_AA
    rw [abs_one] at htri; linarith
  rw [aaPicardHalfStep_def]
  calc
    formNorm (galerkinGradForm Vh) ((1 - α_AA) • uTildeTilde + α_AA • uTilde)
      ≤ |1 - α_AA| * formNorm (galerkinGradForm Vh) uTildeTilde +
          |α_AA| * formNorm (galerkinGradForm Vh) uTilde :=
          formNorm_affine_two_le hG uTildeTilde uTilde α_AA
    _ ≤ (1 + M_α) * (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) +
          M_α * (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) :=
          add_le_add (mul_le_mul h1mα hb₂ (formNorm_nonneg _ _) (by linarith [abs_nonneg α_AA]))
            (mul_le_mul hα_bdd hb₁ (formNorm_nonneg _ _) (by linarith [abs_nonneg α_AA]))
    _ = (1 + 2 * M_α) * ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by ring

private theorem formNorm_sub_oseenPicardStep_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} {u uPrev uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hs : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev uNext) :
    formNorm (galerkinGradForm Vh) (u - uNext) ≤
      steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u - uPrev) := by
  rw [eq_subspaceOseenPicardMap_of_step hb hd1 hd3 Vh hν f hs]
  exact formNorm_sub_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν hM hbBound hsol uPrev

/-- Exact and bounded-weight half-step error bounds for `aaPicardHalfStep` around any weak steady
Navier--Stokes solution $u \in V_h$:
$\|\nabla(u - \hat u_{k+1})\| \le (|1 - \alpha^{k+1}| \alpha^2 + |\alpha^{k+1}| \alpha)
\|\nabla(u - u_k)\| \le ((1 + M_\alpha) \alpha^2 + M_\alpha \alpha) \|\nabla(u - u_k)\|$
whenever $|\alpha^{k+1}| \le M_\alpha$. -/
theorem formNorm_sub_aaPicardHalfStep_le_of_abs_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M M_α : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hs₁ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u_k uTilde)
    (hs₂ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uTilde uTildeTilde)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α) :
    formNorm (galerkinGradForm Vh) (u - aaPicardHalfStep Vh u_k uTilde uTildeTilde) ≤
        (|1 - aaPicardWeight Vh u_k uTilde uTildeTilde| * steadyNSAlpha M ν f ^ 2 +
          |aaPicardWeight Vh u_k uTilde uTildeTilde| * steadyNSAlpha M ν f) *
          formNorm (galerkinGradForm Vh) (u - u_k) ∧
      formNorm (galerkinGradForm Vh) (u - aaPicardHalfStep Vh u_k uTilde uTildeTilde) ≤
        ((1 + M_α) * steadyNSAlpha M ν f ^ 2 + M_α * steadyNSAlpha M ν f) *
          formNorm (galerkinGradForm Vh) (u - u_k) := by
  have hα_nonneg : 0 ≤ steadyNSAlpha M ν f := steadyNSAlpha_nonneg hM ν f
  have herr₁ := formNorm_sub_oseenPicardStep_le hb hd1 hd3 Vh hν hM hbBound hsol hs₁
  have herr₂ : formNorm (galerkinGradForm Vh) (u - uTildeTilde) ≤
      steadyNSAlpha M ν f ^ 2 * formNorm (galerkinGradForm Vh) (u - u_k) :=
    (formNorm_sub_oseenPicardStep_le hb hd1 hd3 Vh hν hM hbBound hsol hs₂).trans
      ((mul_le_mul_of_nonneg_left herr₁ hα_nonneg).trans_eq (by ring))
  rw [aaPicardHalfStep_def]
  exact abstract_sub_affine_two_le (isInnerProductForm_galerkinGradForm hb Vh)
    hα_nonneg hα_bdd herr₁ herr₂

/-- Bounded-weight quadratic error bound for `IsAAPicardNewtonStep` when
$M \|\nabla \hat u_{k+1}\| < \nu$ and $|\alpha^{k+1}| \le M_\alpha$:
$\|\nabla(u - u_{k+1})\| \le \frac{M}{\nu - M \|\nabla \hat u_{k+1}\|}
((1 + M_\alpha) \alpha^2 + M_\alpha \alpha)^2 \|\nabla(u - u_k)\|^2$. -/
theorem formNorm_sub_aapn_le_of_small_uHat
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M M_α : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hstep : IsAAPicardNewtonStep hb hd1 hd3 Vh ν f.toLinearMap
      u_k uTilde uTildeTilde uHat uNext)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α)
    (huHat_lt : M * formNorm (galerkinGradForm Vh) uHat < ν) :
    formNorm (galerkinGradForm Vh) (u - uNext) ≤
      (M / (ν - M * formNorm (galerkinGradForm Vh) uHat)) *
        ((1 + M_α) * steadyNSAlpha M ν f ^ 2 + M_α * steadyNSAlpha M ν f) ^ 2 *
        formNorm (galerkinGradForm Vh) (u - u_k) ^ 2 := by
  obtain ⟨hs₁, hs₂, rfl, hN⟩ := hstep
  have hhalf := (formNorm_sub_aaPicardHalfStep_le_of_abs_le hb hd1 hd3 Vh hν hM hbBound
    hsol hs₁ hs₂ hα_bdd).2
  have hnewt := abstract_newton_error_le_of_small_uHat (isInnerProductForm_galerkinGradForm hb Vh)
    hM (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound hsol hN huHat_lt
  have hsq := pow_le_pow_left₀ (formNorm_nonneg _ _) hhalf 2
  have hcoef : 0 ≤ M / (ν - M * formNorm (galerkinGradForm Vh)
      (aaPicardHalfStep Vh u_k uTilde uTildeTilde)) :=
    div_nonneg hM (sub_pos.mpr huHat_lt).le
  exact hnewt.trans ((mul_le_mul_of_nonneg_left hsq hcoef).trans_eq (by ring))

/-- Bounded-weight local quadratic error bound for `IsAAPicardNewtonStep` near any
nonsingular weak steady Navier--Stokes solution $u \in V_h$ for arbitrary data size when
$|\alpha^{k+1}| \le M_\alpha$:
$(\delta - 2 M \|\nabla(u - \hat u_{k+1})\|) \|\nabla(u - u_{k+1})\| \le
M ((1 + M_\alpha) \alpha^2 + M_\alpha \alpha)^2 \|\nabla(u - u_k)\|^2$. -/
theorem mul_formNorm_sub_aapn_le_of_nonsingular
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M M_α δ : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hstep : IsAAPicardNewtonStep hb hd1 hd3 Vh ν f.toLinearMap
      u_k uTilde uTildeTilde uHat uNext)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α) :
    (δ - 2 * M * formNorm (galerkinGradForm Vh) (u - uHat)) *
        formNorm (galerkinGradForm Vh) (u - uNext) ≤
      M * ((1 + M_α) * steadyNSAlpha M ν f ^ 2 + M_α * steadyNSAlpha M ν f) ^ 2 *
        formNorm (galerkinGradForm Vh) (u - u_k) ^ 2 := by
  obtain ⟨hs₁, hs₂, rfl, hN⟩ := hstep
  have hhalf := (formNorm_sub_aaPicardHalfStep_le_of_abs_le hb hd1 hd3 Vh hν hM hbBound
    hsol hs₁ hs₂ hα_bdd).2
  let L_u : Vh → Vh →ₗ[ℝ] ℝ := fun w ↦ (newtonLinearizedForm hb hd1 hd3 Vh ν u w).toLinearMap
  have hL_apply : ∀ w v : Vh, L_u w v = ν * galerkinGradForm Vh w v +
      galerkinTemamForm hb hd1 hd3 Vh u w v + galerkinTemamForm hb hd1 hd3 Vh w u v :=
    fun w v ↦ newtonLinearizedForm_apply hb hd1 hd3 Vh ν u w v
  have hnewt := abstract_newton_error_le_of_nonsingular hL_apply hM hbBound hsol
    ((isNonsingularSteadyNSSolution_iff hb hd1 hd3 Vh).mp hns).2 hN
  have hsq := pow_le_pow_left₀ (formNorm_nonneg _ _) hhalf 2
  exact hnewt.trans ((mul_le_mul_of_nonneg_left hsq hM).trans_eq (by ring))

/-- Quotient form of the local quadratic error bound for `IsAAPicardNewtonStep` near a nonsingular
weak steady Navier--Stokes solution $u \in V_h$ when $2 M \|\nabla(u - \hat u_{k+1})\| < \delta$. -/
theorem formNorm_sub_aapn_le_of_nonsingular
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M M_α δ : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hstep : IsAAPicardNewtonStep hb hd1 hd3 Vh ν f.toLinearMap
      u_k uTilde uTildeTilde uHat uNext)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α)
    (heHat_lt : 2 * M * formNorm (galerkinGradForm Vh) (u - uHat) < δ) :
    formNorm (galerkinGradForm Vh) (u - uNext) ≤
      (M / (δ - 2 * M * formNorm (galerkinGradForm Vh) (u - uHat))) *
        ((1 + M_α) * steadyNSAlpha M ν f ^ 2 + M_α * steadyNSAlpha M ν f) ^ 2 *
        formNorm (galerkinGradForm Vh) (u - u_k) ^ 2 := by
  have hdenom : 0 < δ - 2 * M * formNorm (galerkinGradForm Vh) (u - uHat) :=
    sub_pos.mpr heHat_lt
  have hmul := mul_formNorm_sub_aapn_le_of_nonsingular hb hd1 hd3 Vh hν hM hbBound
    hsol hns hstep hα_bdd
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hdenom]
  exact hmul.trans_eq (by ring)

/-- Picard residual bound for `aaPicardHalfStep` with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_andersonResidual_aaPicardHalfStep_le_temamConst
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) {u_k : Vh} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ : σ * formNorm (galerkinGradForm Vh)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k - u_k) ≤
      formNorm (galerkinGradForm Vh)
        ((subspaceOseenPicardMap hb hd1 hd3 Vh hν f
            (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k) -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k) -
          (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k - u_k))) :
    let uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh hν f u_k
    let uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh hν f uTilde
    let α_AA := aaPicardWeight Vh u_k uTilde uTildeTilde
    formNorm (galerkinGradForm Vh)
        (andersonResidual (subspaceOseenPicardMap hb hd1 hd3 Vh hν f)
          (aaPicardHalfStep Vh u_k uTilde uTildeTilde)) ≤
      depthOneGainBound
        (andersonGain (galerkinGradForm Vh) ![uTildeTilde - uTilde, uTilde - u_k]
          ![1 - α_AA, α_AA]) 1 1 1 (steadyNSAlpha (temamConst hb hd1 hd3) ν f)
        (2 * temamConst hb hd1 hd3 * ν⁻¹ * steadyNSAlpha (temamConst hb hd1 hd3) ν f) σ
        (formNorm (galerkinGradForm Vh) (uTildeTilde - uTilde))
        (formNorm (galerkinGradForm Vh) (uTilde - u_k)) :=
  formNorm_andersonResidual_aaPicardHalfStep_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f hσ_pos hσ

/-- Exact and bounded-weight half-step error bounds for `aaPicardHalfStep` with canonical Temam
constant $M = \mathrm{temamConst}$. -/
theorem formNorm_sub_aaPicardHalfStep_le_temamConst_of_abs_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M_α : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hs₁ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap u_k uTilde)
    (hs₂ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uTilde uTildeTilde)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α) :
    formNorm (galerkinGradForm Vh) (u - aaPicardHalfStep Vh u_k uTilde uTildeTilde) ≤
        (|1 - aaPicardWeight Vh u_k uTilde uTildeTilde| *
            steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 +
          |aaPicardWeight Vh u_k uTilde uTildeTilde| *
            steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
          formNorm (galerkinGradForm Vh) (u - u_k) ∧
      formNorm (galerkinGradForm Vh) (u - aaPicardHalfStep Vh u_k uTilde uTildeTilde) ≤
        ((1 + M_α) * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 +
          M_α * steadyNSAlpha (temamConst hb hd1 hd3) ν f) *
          formNorm (galerkinGradForm Vh) (u - u_k) :=
  formNorm_sub_aaPicardHalfStep_le_of_abs_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsol hs₁ hs₂ hα_bdd

/-- Bounded-weight quadratic error bound for `IsAAPicardNewtonStep` when
$M \|\nabla \hat u_{k+1}\| < \nu$ with canonical Temam constant $M = \mathrm{temamConst}$. -/
theorem formNorm_sub_aapn_le_temamConst_of_small_uHat
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M_α : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hstep : IsAAPicardNewtonStep hb hd1 hd3 Vh ν f.toLinearMap
      u_k uTilde uTildeTilde uHat uNext)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α)
    (huHat_lt : temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) uHat < ν) :
    formNorm (galerkinGradForm Vh) (u - uNext) ≤
      (temamConst hb hd1 hd3 / (ν - temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) uHat)) *
        ((1 + M_α) * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 +
          M_α * steadyNSAlpha (temamConst hb hd1 hd3) ν f) ^ 2 *
        formNorm (galerkinGradForm Vh) (u - u_k) ^ 2 :=
  formNorm_sub_aapn_le_of_small_uHat hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsol hstep hα_bdd huHat_lt

/-- Bounded-weight local quadratic error bound for `IsAAPicardNewtonStep` near any nonsingular
steady Navier--Stokes solution $u \in V_h$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem mul_formNorm_sub_aapn_le_temamConst_of_nonsingular
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M_α δ : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hstep : IsAAPicardNewtonStep hb hd1 hd3 Vh ν f.toLinearMap
      u_k uTilde uTildeTilde uHat uNext)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α) :
    (δ - 2 * temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) (u - uHat)) *
        formNorm (galerkinGradForm Vh) (u - uNext) ≤
      temamConst hb hd1 hd3 *
        ((1 + M_α) * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 +
          M_α * steadyNSAlpha (temamConst hb hd1 hd3) ν f) ^ 2 *
        formNorm (galerkinGradForm Vh) (u - u_k) ^ 2 :=
  mul_formNorm_sub_aapn_le_of_nonsingular hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsol hns hstep hα_bdd

/-- Quotient form of the local quadratic error bound for `IsAAPicardNewtonStep` near a nonsingular
steady Navier--Stokes solution $u \in V_h$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_sub_aapn_le_temamConst_of_nonsingular
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [CompleteSpace Vh] {ν M_α δ : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {u u_k uTilde uTildeTilde uHat uNext : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u)
    (hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν u δ)
    (hstep : IsAAPicardNewtonStep hb hd1 hd3 Vh ν f.toLinearMap
      u_k uTilde uTildeTilde uHat uNext)
    (hα_bdd : |aaPicardWeight Vh u_k uTilde uTildeTilde| ≤ M_α)
    (heHat_lt : 2 * temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) (u - uHat) < δ) :
    formNorm (galerkinGradForm Vh) (u - uNext) ≤
      (temamConst hb hd1 hd3 /
        (δ - 2 * temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) (u - uHat))) *
        ((1 + M_α) * steadyNSAlpha (temamConst hb hd1 hd3) ν f ^ 2 +
          M_α * steadyNSAlpha (temamConst hb hd1 hd3) ν f) ^ 2 *
        formNorm (galerkinGradForm Vh) (u - u_k) ^ 2 :=
  formNorm_sub_aapn_le_of_nonsingular hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsol hns hstep hα_bdd heHat_lt

end ResidualMinimizingStep3

/-! ### Literal Printed Step 3 Formula of Algorithm 4.3 (Lines 942--946) and 3D Witness -/

section LiteralAlgorithmStep3

/-- Iterate-based depth-$1$ mixing weight on $(\tilde{\tilde u}_{k+1}, \tilde u_{k+1})$:
$\alpha_{\mathrm{lit}}^{k+1} = (\nabla \tilde{\tilde u}_{k+1},
\nabla(\tilde{\tilde u}_{k+1} - \tilde u_{k+1})) /
\|\nabla(\tilde{\tilde u}_{k+1} - \tilde u_{k+1})\|^2$. -/
def algAAPNLiteralWeight (Vh : Submodule ℝ (SobolevH10Vec Ω)) (uTilde uTildeTilde : Vh) : ℝ :=
  galerkinGradForm Vh uTildeTilde (uTildeTilde - uTilde) /
    formNorm (galerkinGradForm Vh) (uTildeTilde - uTilde) ^ 2

/-- Definitional formula unfolding `algAAPNLiteralWeight`. -/
theorem algAAPNLiteralWeight_def (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (uTilde uTildeTilde : Vh) :
    algAAPNLiteralWeight Vh uTilde uTildeTilde =
      galerkinGradForm Vh uTildeTilde (uTildeTilde - uTilde) /
        formNorm (galerkinGradForm Vh) (uTildeTilde - uTilde) ^ 2 := by rfl

/-- Identification of `algAAPNLiteralWeight` with `andersonOneWeight` on the stage iterates
$(\tilde{\tilde u}_{k+1}, \tilde u_{k+1})$. -/
theorem algAAPNLiteralWeight_eq_andersonOneWeight (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (uTilde uTildeTilde : Vh) :
    algAAPNLiteralWeight Vh uTilde uTildeTilde =
      andersonOneWeight (galerkinGradForm Vh) uTildeTilde uTilde := by
  rw [algAAPNLiteralWeight_def, andersonOneWeight_def]

@[simp, grind =]
theorem algAAPNLiteralWeight_self (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    algAAPNLiteralWeight Vh u u = 0 := by
  rw [algAAPNLiteralWeight_eq_andersonOneWeight, andersonOneWeight_self]

/-- Iterate-based depth-$1$ half-step combination:
$\hat u_{\mathrm{lit}} = (1 - \alpha_{\mathrm{lit}}^{k+1}) \tilde{\tilde u}_{k+1} +
\alpha_{\mathrm{lit}}^{k+1} \tilde u_{k+1}$. -/
def algAAPNLiteralHalfStep (Vh : Submodule ℝ (SobolevH10Vec Ω)) (uTilde uTildeTilde : Vh) : Vh :=
  let α := algAAPNLiteralWeight Vh uTilde uTildeTilde
  (1 - α) • uTildeTilde + α • uTilde

/-- Definitional formula unfolding `algAAPNLiteralHalfStep`. -/
theorem algAAPNLiteralHalfStep_def (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (uTilde uTildeTilde : Vh) :
    algAAPNLiteralHalfStep Vh uTilde uTildeTilde =
      (1 - algAAPNLiteralWeight Vh uTilde uTildeTilde) • uTildeTilde +
        algAAPNLiteralWeight Vh uTilde uTildeTilde • uTilde := by rfl

@[simp, grind =]
theorem algAAPNLiteralHalfStep_self (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    algAAPNLiteralHalfStep Vh u u = u := by
  rw [algAAPNLiteralHalfStep_def]
  exact same_right_affine_eq u (algAAPNLiteralWeight Vh u u)

/-- Least-squares optimality of `algAAPNLiteralWeight`: $(1 - \alpha_{\mathrm{lit}},
\alpha_{\mathrm{lit}})$ minimizes the gradient norm
$\|\nabla((1 - \alpha') \tilde{\tilde u}_{k+1} + \alpha' \tilde u_{k+1})\|$ of the iterate
combination over all unit-sum affine weights. -/
theorem isAndersonMinimizer_algAAPNLiteralWeight
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (uTilde uTildeTilde : Vh) :
    IsAndersonMinimizer (galerkinGradForm Vh) ![uTildeTilde, uTilde]
      ![1 - algAAPNLiteralWeight Vh uTilde uTildeTilde,
        algAAPNLiteralWeight Vh uTilde uTildeTilde] := by
  rw [algAAPNLiteralWeight_eq_andersonOneWeight]
  exact isAndersonMinimizer_andersonOneWeight (isInnerProductForm_galerkinGradForm hb Vh) _ _

/-- Unconditional half-step energy stability of `algAAPNLiteralHalfStep`:
$\|\nabla \hat u_{\mathrm{lit}}\| \le \|\nabla \tilde{\tilde u}_{k+1}\| \le
\nu^{-1} \|f\|_{V_h'}$ without any bounded-weight hypothesis. -/
theorem formNorm_algAAPNLiteralHalfStep_le_dualFormNorm
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    {uTilde uTildeTilde : Vh}
    (hs₂ : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uTilde uTildeTilde) :
    formNorm (galerkinGradForm Vh) (algAAPNLiteralHalfStep Vh uTilde uTildeTilde) ≤
        formNorm (galerkinGradForm Vh) uTildeTilde ∧
      formNorm (galerkinGradForm Vh) (algAAPNLiteralHalfStep Vh uTilde uTildeTilde) ≤
        ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by
  have hle₁ : formNorm (galerkinGradForm Vh) (algAAPNLiteralHalfStep Vh uTilde uTildeTilde) ≤
      formNorm (galerkinGradForm Vh) uTildeTilde := by
    rw [algAAPNLiteralHalfStep_def]
    simpa only [affineComb_fin_two, Matrix.cons_val_zero] using
      (isAndersonMinimizer_algAAPNLiteralWeight hb Vh uTilde
        uTildeTilde).formNorm_affineComb_le_zero
  have hle₂ := formNorm_le_dualFormNorm_of_isOseenPicardStep
    (isInnerProductForm_galerkinGradForm hb Vh) hν (dualFormNorm_strongDual_bdd hb Vh f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh uTilde uTildeTilde) hs₂
  exact ⟨hle₁, hle₁.trans hle₂⟩

/-- One full four-step transition of depth-$1$ AAPicard--Newton using the iterate-based mixing
step `algAAPNLiteralHalfStep`. -/
def IsAAPicardNewtonLiteralStep (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (uPrev uTilde uTildeTilde uHat uNext : Vh) : Prop :=
  IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uPrev uTilde ∧
    IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
      uTilde uTildeTilde ∧
    uHat = algAAPNLiteralHalfStep Vh uTilde uTildeTilde ∧
    IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uHat uNext

/-- Definitional formula unfolding `IsAAPicardNewtonLiteralStep`. -/
theorem isAAPicardNewtonLiteralStep_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ)
    (f : Vh →ₗ[ℝ] ℝ) (uPrev uTilde uTildeTilde uHat uNext : Vh) :
    IsAAPicardNewtonLiteralStep hb hd1 hd3 Vh ν f uPrev uTilde uTildeTilde uHat uNext =
      (IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
          uPrev uTilde ∧
        IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
          uTilde uTildeTilde ∧
        uHat = algAAPNLiteralHalfStep Vh uTilde uTildeTilde ∧
        IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
          uHat uNext) := by rfl

@[simp, grind =]
theorem isAAPicardNewtonLiteralStep_iff {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {Vh : Submodule ℝ (SobolevH10Vec Ω)} {ν : ℝ}
    {f : Vh →ₗ[ℝ] ℝ} {uPrev uTilde uTildeTilde uHat uNext : Vh} :
    IsAAPicardNewtonLiteralStep hb hd1 hd3 Vh ν f uPrev uTilde uTildeTilde uHat uNext ↔
      IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
        uPrev uTilde ∧
      IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
        uTilde uTildeTilde ∧
      uHat = algAAPNLiteralHalfStep Vh uTilde uTildeTilde ∧
      IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f
        uHat uNext := by exact Iff.rfl

private theorem isOseenPicardStep_galerkin_zero_rhs
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ) (uPrev : Vh) :
    IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν 0 uPrev 0 :=
  isOseenPicardStep_zero_rhs (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν uPrev

private theorem isNewtonSteadyNSStep_galerkin_zero
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ) :
    IsNewtonSteadyNSStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν 0 0 0 :=
  isNewtonSteadyNSStep_zero (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν

private theorem isAAPicardNewtonStep_zero_rhs_of_subspace
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (ν : ℝ) (u₀ : Vh) :
    IsAAPicardNewtonStep hb hd1 hd3 Vh ν 0 u₀ 0 0 0 0 ∧
      IsAAPicardNewtonLiteralStep hb hd1 hd3 Vh ν 0 u₀ 0 0 0 0 :=
  ⟨⟨isOseenPicardStep_galerkin_zero_rhs hb hd1 hd3 Vh ν u₀,
      isOseenPicardStep_galerkin_zero_rhs hb hd1 hd3 Vh ν 0,
      (aaPicardHalfStep_same_right Vh u₀ 0).symm,
      isNewtonSteadyNSStep_galerkin_zero hb hd1 hd3 Vh ν⟩,
    ⟨isOseenPicardStep_galerkin_zero_rhs hb hd1 hd3 Vh ν u₀,
      isOseenPicardStep_galerkin_zero_rhs hb hd1 hd3 Vh ν 0,
      (algAAPNLiteralHalfStep_self Vh 0).symm,
      isNewtonSteadyNSStep_galerkin_zero hb hd1 hd3 Vh ν⟩⟩

private theorem stage_diff_zero_ne_zero_of_subspace
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) {u₀ : Vh} (hu₀ : u₀ ≠ 0) :
    ((0 : Vh) - 0) - (0 - u₀) ≠ 0 :=
  zero_stage_diff_ne_zero hu₀

/-- Non-vacuity witness on any velocity subspace $V_h \le H^1_0(\Omega; \mathbb{R}^d)$ containing a
nonzero velocity field: there exists an initial iterate $u_0 \in V_h \setminus \{0\}$ with
non-degenerate stage-residual difference $w_2 - w_1 \ne 0$ satisfying both `IsAAPicardNewtonStep`
and `IsAAPicardNewtonLiteralStep`. -/
theorem exists_nontrivial_isAAPicardNewtonStep_of_subspace
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (hu_ex : ∃ u : SobolevH10Vec Ω, u ≠ 0 ∧ u ∈ Vh)
    (ν : ℝ) :
    ∃ u₀ uTilde uTildeTilde uHat uNext : Vh,
      u₀ ≠ 0 ∧
      (uTildeTilde - uTilde) - (uTilde - u₀) ≠ 0 ∧
      IsAAPicardNewtonStep hb hd1 hd3 Vh ν 0 u₀ uTilde uTildeTilde uHat uNext ∧
      IsAAPicardNewtonLiteralStep hb hd1 hd3 Vh ν 0 u₀ uTilde uTildeTilde uHat uNext := by
  obtain ⟨uRaw, huRaw_ne, huRaw_mem⟩ := hu_ex
  let u₀ : Vh := ⟨uRaw, huRaw_mem⟩
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ huRaw_ne (congrArg Subtype.val h)
  obtain ⟨hstep, hlit⟩ := isAAPicardNewtonStep_zero_rhs_of_subspace hb hd1 hd3 Vh ν u₀
  exact ⟨u₀, 0, 0, 0, 0, hu₀_ne, stage_diff_zero_ne_zero_of_subspace Vh hu₀_ne, hstep, hlit⟩

private theorem exists_nontrivial_only_aapn_of_subspace
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (hu_ex : ∃ u : SobolevH10Vec Ω, u ≠ 0 ∧ u ∈ Vh)
    (ν : ℝ) :
    ∃ u₀ uTilde uTildeTilde uHat uNext : Vh,
      u₀ ≠ 0 ∧
      (uTildeTilde - uTilde) - (uTilde - u₀) ≠ 0 ∧
      IsAAPicardNewtonStep hb hd1 hd3 Vh ν 0 u₀ uTilde uTildeTilde uHat uNext := by
  obtain ⟨u₀, u₁, u₂, uH, uN, hne, hdiff, hstep, -⟩ :=
    exists_nontrivial_isAAPicardNewtonStep_of_subspace hb hd1 hd3 Vh hu_ex ν
  exact ⟨u₀, u₁, u₂, uH, uN, hne, hdiff, hstep⟩

private theorem exists_nontrivial_only_literal_of_subspace
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (hu_ex : ∃ u : SobolevH10Vec Ω, u ≠ 0 ∧ u ∈ Vh)
    (ν : ℝ) :
    ∃ u₀ uTilde uTildeTilde uHat uNext : Vh,
      u₀ ≠ 0 ∧
      (uTildeTilde - uTilde) - (uTilde - u₀) ≠ 0 ∧
      IsAAPicardNewtonLiteralStep hb hd1 hd3 Vh ν 0 u₀ uTilde uTildeTilde uHat uNext := by
  obtain ⟨u₀, u₁, u₂, uH, uN, hne, hdiff, -, hlit⟩ :=
    exists_nontrivial_isAAPicardNewtonStep_of_subspace hb hd1 hd3 Vh hu_ex ν
  exact ⟨u₀, u₁, u₂, uH, uN, hne, hdiff, hlit⟩

private theorem exists_ne_zero_mem_solenoidal_local (hd2 : 2 ≤ d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ u : SobolevH10Vec Ω, u ≠ 0 ∧
      @Membership.mem (SobolevH10Vec Ω) (Submodule ℝ (SobolevH10Vec Ω))
        SetLike.instMembership (solenoidalH10Submodule Ω) u :=
  exists_ne_zero_mem_solenoidalH10Submodule hd2 hΩ

/-- Intended-domain solenoidal non-vacuity witness for `IsAAPicardNewtonStep`: on any bounded
nonempty open domain $\Omega \subseteq \mathbb{R}^d$ ($2 \le d \le 3$) and the divergence-free
solenoidal space $V = \{v \in H^1_0(\Omega; \mathbb{R}^d) : \nabla \cdot v = 0\}$, there exists a
nonzero initial velocity $u_0 \in V \setminus \{0\}$ with non-degenerate stage-residual difference
$w_2 - w_1 \ne 0$ satisfying `IsAAPicardNewtonStep`. -/
theorem exists_nontrivial_isAAPicardNewtonStep_solenoidal
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (ν : ℝ) :
    ∃ u₀ uTilde uTildeTilde uHat uNext : solenoidalH10Submodule Ω,
      u₀ ≠ 0 ∧
      (uTildeTilde - uTilde) - (uTilde - u₀) ≠ 0 ∧
      IsAAPicardNewtonStep hb (Nat.le_trans (by decide : 1 ≤ 2) hd2) hd3
        (solenoidalH10Submodule Ω) ν 0 u₀ uTilde uTildeTilde uHat uNext :=
  exists_nontrivial_only_aapn_of_subspace hb (Nat.le_trans (by decide : 1 ≤ 2) hd2) hd3 _
    (exists_ne_zero_mem_solenoidal_local hd2 hΩ) ν

/-- Intended-domain solenoidal non-vacuity witness for `IsAAPicardNewtonLiteralStep`: on any
bounded nonempty open domain $\Omega \subseteq \mathbb{R}^d$ ($2 \le d \le 3$), there exists a
nonzero initial velocity $u_0 \in V \setminus \{0\}$ with non-degenerate stage-residual difference
$w_2 - w_1 \ne 0$ satisfying `IsAAPicardNewtonLiteralStep`. -/
theorem exists_nontrivial_isAAPicardNewtonLiteralStep_solenoidal
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (ν : ℝ) :
    ∃ u₀ uTilde uTildeTilde uHat uNext : solenoidalH10Submodule Ω,
      u₀ ≠ 0 ∧
      (uTildeTilde - uTilde) - (uTilde - u₀) ≠ 0 ∧
      IsAAPicardNewtonLiteralStep hb (Nat.le_trans (by decide : 1 ≤ 2) hd2) hd3
        (solenoidalH10Submodule Ω) ν 0 u₀ uTilde uTildeTilde uHat uNext :=
  exists_nontrivial_only_literal_of_subspace hb (Nat.le_trans (by decide : 1 ≤ 2) hd2) hd3 _
    (exists_ne_zero_mem_solenoidal_local hd2 hΩ) ν

end LiteralAlgorithmStep3

end AAPicardNewtonAlgorithm

end Papers.arxiv_2402_12304
