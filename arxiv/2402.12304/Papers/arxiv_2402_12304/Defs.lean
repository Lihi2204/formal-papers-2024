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

public import PaperLib.Analysis.PDE.SteadyNavierStokes.WeakExistence

/-!
# Steady Navier--Stokes Constants, Oseen--Picard Map, and Picard--Newton Iteration Definitions

Core variational constants, trilinear estimates, small-data parameter
$\alpha = M \nu^{-2} \|f\|_{-1}$, Oseen--Picard solution operator $g_P$, Newton linearization step
and bilinear form, nonsingularity inf--sup predicate, exact Newton error identities, and two-step
Picard--Newton iteration predicates for Pollock--Rebholz--Tu--Xiao (`arXiv:2402.12304v1`,
`PicardNewton_2_19_24.tex`).

## Main declarations

- **Domain constants & Temam estimates (Section 2)**:
  `Papers.arxiv_2402_12304.poincareConst`, `Papers.arxiv_2402_12304.temamConst`,
  `Papers.arxiv_2402_12304.formNorm_velocityL2_le_poincareConst`,
  `Papers.arxiv_2402_12304.abs_temamTrilinearForm_le_temamConst`,
  `Papers.arxiv_2402_12304.abs_temamTrilinearForm_coupled_temamConst`,
  `Papers.arxiv_2402_12304.abs_galerkinTemamForm_le_temamConst`,
  `Papers.arxiv_2402_12304.abs_galerkinTemamForm_bstarboundb`.
- **Dimensionless data parameter & small-data uniqueness (Section 2.1)**:
  `Papers.arxiv_2402_12304.steadyNSAlpha`,
  `Papers.arxiv_2402_12304.eq_of_isWeakSteadyNSSolution_of_alpha_lt_one`,
  `Papers.arxiv_2402_12304.eq_of_isWeakSteadyNSSolution_temamConst`.
- **Picard step operator $g_P$ & global error/stability bounds (Algorithm 3.1 Step 1)**:
  `Papers.arxiv_2402_12304.subspaceOseenPicardMap`,
  `Papers.arxiv_2402_12304.formNorm_subspaceOseenPicardMap_le`,
  `Papers.arxiv_2402_12304.formNorm_subspaceOseenPicardMap_sub_le`,
  `Papers.arxiv_2402_12304.formNorm_subspaceOseenPicardMap_sub_le_temamConst`,
  `Papers.arxiv_2402_12304.formNorm_sub_subspaceOseenPicardMap_le`,
  `Papers.arxiv_2402_12304.formNorm_sub_subspaceOseenPicardMap_le_temamConst`.
- **Newton step, linearized form, nonsingularity & Picard--Newton iteration**:
  `Papers.arxiv_2402_12304.IsNewtonSteadyNSStep`,
  `Papers.arxiv_2402_12304.newtonLinearizedForm`,
  `Papers.arxiv_2402_12304.IsNonsingularSteadyNSSolution`,
  `Papers.arxiv_2402_12304.isNonsingularSteadyNSSolution_iff_sSup`,
  `Papers.arxiv_2402_12304.newton_step_error_eq_neg_sq`,
  `Papers.arxiv_2402_12304.newton_step_linearized_error_eq`,
  `Papers.arxiv_2402_12304.IsPicardNewtonStep`,
  `Papers.arxiv_2402_12304.IsPicardNewtonTrajectory`.

## Source correspondence

Section 2 (`\eqref{eqn:poincare}`, `\eqref{bstarbound}`, `\eqref{eqn:HSE}`, `\eqref{bstarboundb}`),
Section 2.1 (`\eqref{weakNS}`, `\eqref{nsstab}`, uniqueness for $\alpha < 1$), Algorithm 3.1
(`\label{algpn}`, `\eqref{wp}`, `\eqref{wn}`, `\eqref{pstab}`, `\eqref{picerr}`, `\eqref{n1}`),
and Section 3.2 (`\eqref{nsenonsingular}`) of
`PicardNewton_2_19_24.tex` (`arXiv:2402.12304v1`).

## Formalization Notes

In the proof of Theorem 3.1 (`\label{convthm}`, `\eqref{n1}`, line 455, repeated in Theorem 3.4
at line 589), subtracting Step 2
(`\eqref{wn}`) from `\eqref{weakNS}` produces $+b^*(\hat e_{k+1}, \hat e_{k+1}, v) = 0$
(equivalently $\nu(\nabla e_{k+1}, \nabla v) + b^*(\hat u_{k+1}, e_{k+1}, v) +
b^*(e_{k+1}, \hat u_{k+1}, v) = -b^*(\hat e_{k+1}, \hat e_{k+1}, v)$) rather than
$-b^*(\hat e_{k+1}, \hat e_{k+1}, v) = 0$; taking absolute values leaves all subsequent
inequalities and theorem statements unchanged.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_12304

open Bornology Filter MeasureTheory Metric Set SteadyNavierStokes TopologicalSpace TauCeti
  TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instDefsSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instDefsSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instDefsSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instDefsSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instDefsSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

private theorem add_sub_eq_iff_eq_add_real {a b c d e : ℝ} :
    a + b + c - d = e ↔ a + b + c = e + d :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Section 2: Domain Constants, Sharper Trilinear Estimate, and Data Parameter $\alpha$ -/

section ConstantsAndData

/-- Dirichlet Poincaré constant $C_P > 0$ on bounded open $\Omega \subseteq \mathbb{R}^d$. -/
def poincareConst (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).choose

/-- Definitional formula unfolding `poincareConst`. -/
theorem poincareConst_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    poincareConst hb = (exists_poincare_velocityH10 (Ω := Ω) hb).choose := by rfl

/-- Strict positivity of `poincareConst hb`. -/
theorem poincareConst_pos (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < poincareConst hb :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).choose_spec.1

/-- Dirichlet Poincaré inequality $\|\phi\| \le C_P \|\nabla \phi\|$ on
$H^1_0(\Omega; \mathbb{R}^d)$. -/
theorem formNorm_velocityL2_le_poincareConst (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevH10Vec Ω) : formNorm (velocityL2Form Ω) u ≤
      poincareConst hb * formNorm (velocityGradForm Ω) u :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).choose_spec.2 u

section BoundedDim

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)

/-- Temam skew-symmetric trilinear bound constant $M > 0$ on bounded open
$\Omega \subseteq \mathbb{R}^d$ ($1 \le d \le 3$). -/
def temamConst : ℝ :=
  (exists_temamCoupledConst hb hd1 hd3 (poincareConst_pos hb)
    (formNorm_velocityL2_le_poincareConst hb)).choose

/-- Definitional formula unfolding `temamConst`. -/
theorem temamConst_def :
    temamConst hb hd1 hd3 =
      (exists_temamCoupledConst hb hd1 hd3 (poincareConst_pos hb)
        (formNorm_velocityL2_le_poincareConst hb)).choose := by rfl

/-- Strict positivity of `temamConst hb hd1 hd3`. -/
theorem temamConst_pos : 0 < temamConst hb hd1 hd3 :=
  (exists_temamCoupledConst hb hd1 hd3 (poincareConst_pos hb)
    (formNorm_velocityL2_le_poincareConst hb)).choose_spec.1

/-- Gradient bound $\lvert b^*(v, w, z)\rvert \le M \|\nabla v\| \|\nabla w\| \|\nabla z\|$ on
$H^1_0(\Omega; \mathbb{R}^d)$. -/
theorem abs_temamTrilinearForm_le_temamConst (v w z : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 v w z| ≤ temamConst hb hd1 hd3 *
      formNorm (velocityGradForm Ω) v * formNorm (velocityGradForm Ω) w *
        formNorm (velocityGradForm Ω) z :=
  (exists_temamCoupledConst hb hd1 hd3 (poincareConst_pos hb)
    (formNorm_velocityL2_le_poincareConst hb)).choose_spec.2.2 v w z

/-- Coupled Hölder--Sobolev bound $\lvert b^*(v, w, z)\rvert \le (M / C_P^{1/2}) \|v\|^{1/2}
\|\nabla v\|^{1/2} \|\nabla w\| \|\nabla z\|$ on $H^1_0(\Omega; \mathbb{R}^d)$. -/
theorem abs_temamTrilinearForm_coupled_temamConst (v w z : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 v w z| ≤ temamConst hb hd1 hd3 *
      (Real.sqrt (poincareConst hb))⁻¹ * Real.sqrt (formNorm (velocityL2Form Ω) v) *
        Real.sqrt (formNorm (velocityGradForm Ω) v) * formNorm (velocityGradForm Ω) w *
        formNorm (velocityGradForm Ω) z :=
  (exists_temamCoupledConst hb hd1 hd3 (poincareConst_pos hb)
    (formNorm_velocityL2_le_poincareConst hb)).choose_spec.2.1 v w z

/-- Subspace gradient bound $\lvert b^*(v, w, z)\rvert \le M \|\nabla v\| \|\nabla w\| \|\nabla z\|$
on any $V_h \le H^1_0(\Omega; \mathbb{R}^d)$. -/
theorem abs_galerkinTemamForm_le_temamConst (Vh : Submodule ℝ (SobolevH10Vec Ω)) (v w z : Vh) :
    |galerkinTemamForm hb hd1 hd3 Vh v w z| ≤ temamConst hb hd1 hd3 *
      formNorm (galerkinGradForm Vh) v * formNorm (galerkinGradForm Vh) w *
        formNorm (galerkinGradForm Vh) z := by
  simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq] using
    abs_temamTrilinearForm_le_temamConst hb hd1 hd3 v.1 w.1 z.1

/-- Ratio form of the sharper coupled $L^2$--$H^1_0$ Temam trilinear estimate on $V_h$ from any
coupled constant pair $(C_P, M)$ when $z \neq 0$. -/
theorem abs_galerkinTemamForm_bstarboundb_of_coupled (Vh : Submodule ℝ (SobolevH10Vec Ω))
    {Cp M : ℝ} (hCoupled : ∀ x y z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 x y z| ≤
      M * (Real.sqrt Cp)⁻¹ * Real.sqrt (formNorm (velocityL2Form Ω) x) *
        Real.sqrt (formNorm (velocityGradForm Ω) x) *
        formNorm (velocityGradForm Ω) y * formNorm (velocityGradForm Ω) z)
    {z : Vh} (hz : z ≠ 0) (w v : Vh) : |galerkinTemamForm hb hd1 hd3 Vh z w v| ≤
      (M / Real.sqrt Cp) * Real.sqrt (formNorm (galerkinL2Form Vh) z /
        formNorm (galerkinGradForm Vh) z) * formNorm (galerkinGradForm Vh) z *
        formNorm (galerkinGradForm Vh) w * formNorm (galerkinGradForm Vh) v := by
  have hgz_pos := (formNorm_pos_iff (isInnerProductForm_galerkinGradForm hb Vh)).mpr hz
  have hratio : Real.sqrt (formNorm (galerkinL2Form Vh) z / formNorm (galerkinGradForm Vh) z) *
      formNorm (galerkinGradForm Vh) z = Real.sqrt (formNorm (galerkinL2Form Vh) z) *
        Real.sqrt (formNorm (galerkinGradForm Vh) z) := by
    rw [Real.sqrt_div (formNorm_nonneg _ z)]
    conv_lhs => rhs; rw [(Real.mul_self_sqrt hgz_pos.le).symm]
    field_simp [(Real.sqrt_pos.mpr hgz_pos).ne']
  have hbd := hCoupled z.1 w.1 v.1
  rw [← galerkinTemamForm_apply (Vh := Vh), ← formNorm_galerkinL2Form_eq Vh z,
    ← formNorm_galerkinGradForm_eq Vh z, ← formNorm_galerkinGradForm_eq Vh w,
    ← formNorm_galerkinGradForm_eq Vh v] at hbd
  exact hbd.trans_eq (by rw [div_eq_mul_inv, mul_assoc (M * (Real.sqrt Cp)⁻¹), ← hratio]; ring)

/-- Ratio form of the sharper $L^2$--$H^1_0$ Temam trilinear estimate on $V_h$ for $z \neq 0$. -/
theorem abs_galerkinTemamForm_bstarboundb (Vh : Submodule ℝ (SobolevH10Vec Ω)) {z : Vh}
    (hz : z ≠ 0) (w v : Vh) : |galerkinTemamForm hb hd1 hd3 Vh z w v| ≤
      (temamConst hb hd1 hd3 / Real.sqrt (poincareConst hb)) *
        Real.sqrt (formNorm (galerkinL2Form Vh) z / formNorm (galerkinGradForm Vh) z) *
        formNorm (galerkinGradForm Vh) z * formNorm (galerkinGradForm Vh) w *
        formNorm (galerkinGradForm Vh) v :=
  abs_galerkinTemamForm_bstarboundb_of_coupled hb hd1 hd3 Vh
    (abs_temamTrilinearForm_coupled_temamConst hb hd1 hd3) hz w v

end BoundedDim

/-- Dimensionless steady Navier--Stokes data parameter $\alpha := M \nu^{-2} \|f\|_{V_h'}$. -/
def steadyNSAlpha {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν : ℝ) (f : StrongDual ℝ Vh) : ℝ :=
  oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f.toLinearMap)

/-- Definitional formula unfolding `steadyNSAlpha`. -/
theorem steadyNSAlpha_def {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν : ℝ) (f : StrongDual ℝ Vh) :
    steadyNSAlpha M ν f =
      oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f.toLinearMap) := by rfl

/-- Explicit product formula $\alpha = M \nu^{-2} \|f\|_{V_h'}$. -/
theorem steadyNSAlpha_eq_mul {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν : ℝ) (f : StrongDual ℝ Vh) :
    steadyNSAlpha M ν f = M * ν⁻¹ ^ 2 * dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by
  rw [steadyNSAlpha_def, oseenKappa_def]

@[simp, grind =]
theorem steadyNSAlpha_zero_forcing {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M ν : ℝ) :
    steadyNSAlpha M ν (0 : StrongDual ℝ Vh) = 0 := by
  rw [steadyNSAlpha_eq_mul, ContinuousLinearMap.toLinearMap_zero, dualFormNorm_zero, mul_zero]

/-- Product identity $\nu \alpha = M \nu^{-1} \|f\|_{V_h'}$ for $\nu \neq 0$. -/
theorem nu_mul_steadyNSAlpha {Vh : Submodule ℝ (SobolevH10Vec Ω)} (M : ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (f : StrongDual ℝ Vh) :
    ν * steadyNSAlpha M ν f = M * ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by
  rw [steadyNSAlpha_eq_mul]; field_simp [hν]

/-- Nonnegativity of `steadyNSAlpha M ν f` whenever $0 \le M$. -/
theorem steadyNSAlpha_nonneg {Vh : Submodule ℝ (SobolevH10Vec Ω)} {M : ℝ} (hM : 0 ≤ M)
    (ν : ℝ) (f : StrongDual ℝ Vh) : 0 ≤ steadyNSAlpha M ν f := by
  rw [steadyNSAlpha_def]
  exact oseenKappa_nonneg hM (dualFormNorm_nonneg (galerkinGradForm Vh) f.toLinearMap)

/-- Small-data uniqueness of weak steady Navier--Stokes solutions on $V_h$ whenever
$\alpha < 1$. -/
theorem eq_of_isWeakSteadyNSSolution_of_alpha_lt_one
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Vh : Submodule ℝ (SobolevH10Vec Ω)} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} (hα : steadyNSAlpha M ν f < 1) {u₁ u₂ : Vh}
    (hsol₁ : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u₁)
    (hsol₂ : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u₂) : u₁ = u₂ :=
  eq_of_isWeakSteadyNSSolution (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    ((steadyNSAlpha_def M ν f).symm.trans_lt hα)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh u₁) hbBound
    (formNorm_le_of_isWeakSteadyNSSolution_strongDual hb hd1 hd3 hν hsol₂) hsol₁ hsol₂

/-- Small-data uniqueness of weak steady Navier--Stokes solutions on $V_h$ with canonical Temam
constant $M = \mathrm{temamConst}$ whenever $\alpha < 1$. -/
theorem eq_of_isWeakSteadyNSSolution_temamConst
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Vh : Submodule ℝ (SobolevH10Vec Ω)} {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh}
    (hα : steadyNSAlpha (temamConst hb hd1 hd3) ν f < 1) {u₁ u₂ : Vh}
    (hsol₁ : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u₁)
    (hsol₂ : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u₂) : u₁ = u₂ :=
  eq_of_isWeakSteadyNSSolution_of_alpha_lt_one hb hd1 hd3 hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hα hsol₁ hsol₂

end ConstantsAndData

/-! ### Algorithm 3.1: Oseen--Picard Map $g_P$, Newton Step, and Picard--Newton Predicates -/

section PicardAndNewtonDefs

section SubspacePicard

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

private theorem existsUnique_oseenPicardStep_lin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {bStarₗ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hAeq : ∀ u v : H, A u v = Aₗ u v)
    (hbEq : ∀ w u v : H, bStar w u v = bStarₗ w u v) {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    (f : StrongDual ℝ H) (uPrev : H) :
    ∃! uNext : H, IsOseenPicardStep Aₗ bStarₗ ν f.toLinearMap uPrev uNext := by
  obtain ⟨uNext, huNext, huniq⟩ := existsUnique_isOseenPicardStep_of_hilbert hν hcA hcoerc hskew
    f uPrev
  refine ⟨uNext, fun v ↦ ?_, fun y hy ↦ huniq y fun v ↦ ?_⟩
  · have hv := huNext v; rwa [hAeq, hbEq] at hv
  · have hv := hy v; rwa [← hAeq, ← hbEq] at hv

private theorem existsUnique_subspaceOseenPicardStep [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) (uPrev : Vh) : ∃! uNext : Vh, IsOseenPicardStep (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap uPrev uNext :=
  (exists_coercive_subspaceGradBilinL hb Vh).elim fun _ hc_and ↦
    existsUnique_oseenPicardStep_lin (subspaceGradBilinL_apply Vh)
      (subspaceTemamTrilinL_apply hb hd1 hd3 Vh) hν hc_and.1 hc_and.2
      (subspaceTemamTrilinL_self_eq_zero hb hd1 hd3 Vh) f uPrev

/-- Oseen--Picard solution operator $g_P \colon V_h \to V_h$ solving the linearized Oseen step on
any complete velocity subspace $V_h \le H^1_0(\Omega; \mathbb{R}^d)$. -/
def subspaceOseenPicardMap [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ Vh)
    (uPrev : Vh) : Vh :=
  (existsUnique_subspaceOseenPicardStep hb hd1 hd3 Vh hν f uPrev).choose

/-- `subspaceOseenPicardMap` solves the Oseen--Picard variational equation:
$\nu(\nabla g_P(u_k), \nabla v) + b^*(u_k, g_P(u_k), v) = (f, v)$ for all $v \in V_h$. -/
theorem subspaceOseenPicardMap_spec [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ Vh)
    (uPrev : Vh) : IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      ν f.toLinearMap uPrev (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev) :=
  (existsUnique_subspaceOseenPicardStep hb hd1 hd3 Vh hν f uPrev).choose_spec.1

/-- Uniqueness characterization of the Oseen--Picard step: any solution $\hat u \in V_h$ equals
`subspaceOseenPicardMap`. -/
theorem eq_subspaceOseenPicardMap_of_step [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) {uPrev uNext : Vh} (hstep : IsOseenPicardStep (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap uPrev uNext) :
    uNext = subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev :=
  eq_of_isOseenPicardStep_same_prev (isInnerProductForm_galerkinGradForm hb Vh) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh uPrev) hstep
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f uPrev)

/-- Fixed points of $g_P$ coincide with weak steady Navier--Stokes solutions on $V_h$. -/
@[simp]
theorem subspaceOseenPicardMap_fixed_iff_isWeakSteadyNSSolution [CompleteSpace Vh] {ν : ℝ}
    (hν : 0 < ν) (f : StrongDual ℝ Vh) (u : Vh) :
    subspaceOseenPicardMap hb hd1 hd3 Vh hν f u = u ↔ IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u :=
  ⟨fun hfix ↦ by
    rw [isWeakSteadyNSSolution_iff_isOseenPicardStep_self]
    have h := subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f u
    rwa [hfix] at h,
   fun hsol ↦ (eq_subspaceOseenPicardMap_of_step hb hd1 hd3 Vh hν f
    (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)).symm⟩

/-- Global Picard half-step stability $\|\nabla g_P(u)\| \le \nu^{-1} \|f\|_{V_h'}$ for all
$\nu > 0$ and all $u \in V_h$. -/
theorem formNorm_subspaceOseenPicardMap_le [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap :=
  formNorm_le_dualFormNorm_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν
    (dualFormNorm_strongDual_bdd hb Vh f) (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh _ _)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f uPrev)

/-- Global gradient-norm Lipschitz bound $\|\nabla(g_P(u_1) - g_P(u_2))\| \le \alpha
\|\nabla(u_1 - u_2)\|$ for all $\nu > 0$ and all $u_1, u_2 \in V_h$. -/
theorem formNorm_subspaceOseenPicardMap_sub_le [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : StrongDual ℝ Vh) (u₁ u₂ : Vh) :
    formNorm (galerkinGradForm Vh)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u₁ -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f u₂) ≤
      steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u₁ - u₂) := by
  rw [steadyNSAlpha_def]
  exact formNorm_sub_le_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh u₁) hbBound
    (formNorm_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν f u₂)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f u₁)
    (subspaceOseenPicardMap_spec hb hd1 hd3 Vh hν f u₂)

/-- Picard half-step error bound $\|\nabla(u - g_P(u_k))\| \le \alpha \|\nabla(u - u_k)\|$ valid for
every weak steady Navier--Stokes solution $u \in V_h$, every $u_k \in V_h$, and arbitrary data size
$\alpha \ge 0$. -/
theorem formNorm_sub_subspaceOseenPicardMap_le [CompleteSpace Vh] {ν M : ℝ} (hν : 0 < ν)
    (hM : 0 ≤ M) (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤ M *
      formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    {f : StrongDual ℝ Vh} {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (u - subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev) ≤
      steadyNSAlpha M ν f * formNorm (galerkinGradForm Vh) (u - uPrev) := by
  have hfix := (subspaceOseenPicardMap_fixed_iff_isWeakSteadyNSSolution hb hd1 hd3 Vh hν f u).mpr
    hsol
  conv_lhs => rw [← hfix]
  exact formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν hM hbBound f u uPrev

/-- Global gradient-norm Lipschitz bound for $g_P$ with canonical Temam constant
$M = \mathrm{temamConst}$. -/
theorem formNorm_subspaceOseenPicardMap_sub_le_temamConst [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ Vh) (u₁ u₂ : Vh) :
    formNorm (galerkinGradForm Vh)
        (subspaceOseenPicardMap hb hd1 hd3 Vh hν f u₁ -
          subspaceOseenPicardMap hb hd1 hd3 Vh hν f u₂) ≤
      steadyNSAlpha (temamConst hb hd1 hd3) ν f * formNorm (galerkinGradForm Vh) (u₁ - u₂) :=
  formNorm_subspaceOseenPicardMap_sub_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) f u₁ u₂

/-- Picard half-step error bound $\|\nabla(u - g_P(u_k))\| \le \alpha \|\nabla(u - u_k)\|$ with
canonical Temam constant $M = \mathrm{temamConst}$. -/
theorem formNorm_sub_subspaceOseenPicardMap_le_temamConst [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν)
    {f : StrongDual ℝ Vh} {u : Vh}
    (hsol : IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u) (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (u - subspaceOseenPicardMap hb hd1 hd3 Vh hν f uPrev) ≤
      steadyNSAlpha (temamConst hb hd1 hd3) ν f * formNorm (galerkinGradForm Vh) (u - uPrev) :=
  formNorm_sub_subspaceOseenPicardMap_le hb hd1 hd3 Vh hν (temamConst_pos hb hd1 hd3).le
    (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh) hsol uPrev

end SubspacePicard

/-- Variational Newton step predicate: given linearization velocity $\hat u \in E$,
$u_{\mathrm{next}} \in E$ satisfies
$\nu A(u_{\mathrm{next}}, v) + b^*(\hat u, u_{\mathrm{next}}, v)
+ b^*(u_{\mathrm{next}}, \hat u, v) - b^*(\hat u, \hat u, v) = f(v)$ for all $v \in E$. -/
def IsNewtonSteadyNSStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ)
    (f : E →ₗ[ℝ] ℝ) (uHat uNext : E) : Prop :=
  ∀ v : E, ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v

/-- Definitional formula unfolding `IsNewtonSteadyNSStep`. -/
theorem isNewtonSteadyNSStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ)
    (f : E →ₗ[ℝ] ℝ) (uHat uNext : E) :
    IsNewtonSteadyNSStep A bStar ν f uHat uNext =
      (∀ v : E,
        ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v -
          bStar uHat uHat v = f v) := by rfl

@[simp, grind =]
theorem isNewtonSteadyNSStep_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {uHat uNext : E} : IsNewtonSteadyNSStep A bStar ν f uHat uNext ↔ ∀ v : E,
      ν * A uNext v + bStar uHat uNext v + bStar uNext uHat v - bStar uHat uHat v = f v := by
  exact Iff.rfl

/-- Fixed points of `IsNewtonSteadyNSStep` coincide with weak steady Navier--Stokes solutions. -/
theorem isWeakSteadyNSSolution_iff_isNewtonSteadyNSStep_self {E : Type*} [AddCommGroup E]
    [Module ℝ E] {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ}
    {f : E →ₗ[ℝ] ℝ} {u : E} :
    IsWeakSteadyNSSolution A bStar ν f u ↔ IsNewtonSteadyNSStep A bStar ν f u u := by
  simp only [isWeakSteadyNSSolution_iff, isNewtonSteadyNSStep_iff, add_sub_cancel_right]

/-- Exact Newton step error equation around $\hat u$: for any weak steady solution $u$ and Newton
step $u_{\mathrm{next}}$ linearized at $\hat u$,
setting $e_{\mathrm{next}} = u - u_{\mathrm{next}}$ and $\hat e = u - \hat u$ gives
$\nu A(e_{\mathrm{next}}, v) + b^*(\hat u, e_{\mathrm{next}}, v)
+ b^*(e_{\mathrm{next}}, \hat u, v) = -b^*(\hat e, \hat e, v)$ for all $v$. -/
theorem newton_step_error_eq_neg_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {u uHat uNext : E} (hsol : IsWeakSteadyNSSolution A bStar ν f u)
    (hstep : IsNewtonSteadyNSStep A bStar ν f uHat uNext) (v : E) :
    ν * A (u - uNext) v + bStar uHat (u - uNext) v + bStar (u - uNext) uHat v =
      -bStar (u - uHat) (u - uHat) v := by
  have h1 := hsol v
  have h2 := hstep v
  simp only [map_sub, LinearMap.sub_apply]
  linarith

/-- Exact Newton step error equation linearized at the exact solution $u$: for
$e_{\mathrm{next}} = u - u_{\mathrm{next}}$ and
$\hat e = u - \hat u$,
$\nu A(e_{\mathrm{next}}, v) + b^*(u, e_{\mathrm{next}}, v) + b^*(e_{\mathrm{next}}, u, v)
= b^*(\hat e, e_{\mathrm{next}}, v) + b^*(e_{\mathrm{next}}, \hat e, v) -
b^*(\hat e, \hat e, v)$. -/
theorem newton_step_linearized_error_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {u uHat uNext : E} (hsol : IsWeakSteadyNSSolution A bStar ν f u)
    (hstep : IsNewtonSteadyNSStep A bStar ν f uHat uNext) (v : E) :
    ν * A (u - uNext) v + bStar u (u - uNext) v + bStar (u - uNext) u v =
      bStar (u - uHat) (u - uNext) v + bStar (u - uNext) (u - uHat) v -
        bStar (u - uHat) (u - uHat) v := by
  have herr := newton_step_error_eq_neg_sq hsol hstep v
  simp only [map_sub, LinearMap.sub_apply] at herr ⊢
  linarith

/-- One full two-step Picard--Newton transition: the Oseen--Picard half-step produces $\hat u$
from $u_{\mathrm{prev}}$ and the Newton step produces $u_{\mathrm{next}}$ from $\hat u$. -/
def IsPicardNewtonStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ)
    (f : E →ₗ[ℝ] ℝ) (uPrev uHat uNext : E) : Prop :=
  IsOseenPicardStep A bStar ν f uPrev uHat ∧ IsNewtonSteadyNSStep A bStar ν f uHat uNext

/-- Definitional formula unfolding `IsPicardNewtonStep`. -/
theorem isPicardNewtonStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ)
    (f : E →ₗ[ℝ] ℝ) (uPrev uHat uNext : E) :
    IsPicardNewtonStep A bStar ν f uPrev uHat uNext =
      (IsOseenPicardStep A bStar ν f uPrev uHat ∧
        IsNewtonSteadyNSStep A bStar ν f uHat uNext) := by rfl

@[simp, grind =]
theorem isPicardNewtonStep_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {uPrev uHat uNext : E} :
    IsPicardNewtonStep A bStar ν f uPrev uHat uNext ↔
      IsOseenPicardStep A bStar ν f uPrev uHat ∧
        IsNewtonSteadyNSStep A bStar ν f uHat uNext := by exact Iff.rfl

/-- Trajectory predicate for the two-step Picard--Newton iteration: for every $k \in \mathbb{N}$,
`uHatSeq k` is the Oseen--Picard half-step from `uSeq k` and `uSeq (k + 1)` is the Newton step from
`uHatSeq k`. -/
def IsPicardNewtonTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ)
    (f : E →ₗ[ℝ] ℝ) (uSeq uHatSeq : ℕ → E) : Prop :=
  ∀ k : ℕ, IsPicardNewtonStep A bStar ν f (uSeq k) (uHatSeq k) (uSeq (k + 1))

/-- Definitional formula unfolding `IsPicardNewtonTrajectory`. -/
theorem isPicardNewtonTrajectory_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ν : ℝ)
    (f : E →ₗ[ℝ] ℝ) (uSeq uHatSeq : ℕ → E) :
    IsPicardNewtonTrajectory A bStar ν f uSeq uHatSeq =
      (∀ k : ℕ, IsPicardNewtonStep A bStar ν f (uSeq k) (uHatSeq k) (uSeq (k + 1))) := by rfl

@[simp, grind =]
theorem isPicardNewtonTrajectory_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {ν : ℝ} {f : E →ₗ[ℝ] ℝ}
    {uSeq uHatSeq : ℕ → E} :
    IsPicardNewtonTrajectory A bStar ν f uSeq uHatSeq ↔
      ∀ k : ℕ, IsPicardNewtonStep A bStar ν f (uSeq k) (uHatSeq k) (uSeq (k + 1)) := by
  exact Iff.rfl

section NewtonLinearizedForm

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

/-- Continuous Newton-linearized bilinear form
$L_{\hat u}(w, v) = \nu(\nabla w, \nabla v) + b^*(\hat u, w, v) + b^*(w, \hat u, v)$ on $V_h$. -/
def newtonLinearizedForm (ν : ℝ) (uHat : Vh) : Vh →L[ℝ] Vh →L[ℝ] ℝ :=
  ν • subspaceGradBilinL Vh + subspaceTemamTrilinL hb hd1 hd3 Vh uHat +
    (subspaceTemamTrilinL hb hd1 hd3 Vh).flip uHat

/-- Definitional formula unfolding `newtonLinearizedForm`. -/
theorem newtonLinearizedForm_def (ν : ℝ) (uHat : Vh) :
    newtonLinearizedForm hb hd1 hd3 Vh ν uHat =
      ν • subspaceGradBilinL Vh + subspaceTemamTrilinL hb hd1 hd3 Vh uHat +
        (subspaceTemamTrilinL hb hd1 hd3 Vh).flip uHat := by rfl

@[simp, grind =]
theorem newtonLinearizedForm_apply (ν : ℝ) (uHat w v : Vh) :
    newtonLinearizedForm hb hd1 hd3 Vh ν uHat w v = ν * galerkinGradForm Vh w v +
      galerkinTemamForm hb hd1 hd3 Vh uHat w v + galerkinTemamForm hb hd1 hd3 Vh w uHat v := by
  change (ν • subspaceGradBilinL Vh + subspaceTemamTrilinL hb hd1 hd3 Vh uHat +
      (subspaceTemamTrilinL hb hd1 hd3 Vh).flip uHat) w v = _
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    subspaceGradBilinL_apply, subspaceTemamTrilinL_apply]

/-- Difference identity
$L_{u_1}(w, v) - L_{u_2}(w, v) = b^*(u_1 - u_2, w, v) + b^*(w, u_1 - u_2, v)$. -/
theorem newtonLinearizedForm_sub_apply (ν : ℝ) (u₁ u₂ w v : Vh) :
    newtonLinearizedForm hb hd1 hd3 Vh ν u₁ w v - newtonLinearizedForm hb hd1 hd3 Vh ν u₂ w v =
      galerkinTemamForm hb hd1 hd3 Vh (u₁ - u₂) w v +
        galerkinTemamForm hb hd1 hd3 Vh w (u₁ - u₂) v := by
  simp only [newtonLinearizedForm_apply, map_sub, LinearMap.sub_apply]; ring

/-- Rewriting the variational Newton step as the linear variational equation
$L_{\hat u}(u_{\mathrm{next}}, v) = (f + b^*(\hat u, \hat u, \cdot))(v)$ for all $v \in V_h$. -/
theorem isNewtonSteadyNSStep_iff_newtonLinearizedForm (ν : ℝ) (f : StrongDual ℝ Vh)
    (uHat uNext : Vh) : IsNewtonSteadyNSStep (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap uHat uNext ↔ ∀ v : Vh,
      newtonLinearizedForm hb hd1 hd3 Vh ν uHat uNext v =
        (f + subspaceTemamTrilinL hb hd1 hd3 Vh uHat uHat) v := by
  simp only [isNewtonSteadyNSStep_iff, newtonLinearizedForm_apply, add_apply,
    subspaceTemamTrilinL_apply]
  exact forall_congr' fun v ↦ add_sub_eq_iff_eq_add_real (e := f.toLinearMap v)

/-- Nonsingularity inf--sup condition around $u^* \in V_h$:
$\delta \|\nabla w\| \le \|L_{u^*}(w, \cdot)\|_{V_h'}$ for all $w \in V_h$ with $\delta > 0$. -/
def IsNonsingularSteadyNSSolution (ν : ℝ) (uStar : Vh) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ w : Vh, δ * formNorm (galerkinGradForm Vh) w ≤
    dualFormNorm (galerkinGradForm Vh) ((newtonLinearizedForm hb hd1 hd3 Vh ν uStar w).toLinearMap)

/-- Definitional formula unfolding `IsNonsingularSteadyNSSolution`. -/
theorem isNonsingularSteadyNSSolution_def (ν : ℝ) (uStar : Vh) (δ : ℝ) :
    IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ = (0 < δ ∧ ∀ w : Vh,
      δ * formNorm (galerkinGradForm Vh) w ≤ dualFormNorm (galerkinGradForm Vh)
        ((newtonLinearizedForm hb hd1 hd3 Vh ν uStar w).toLinearMap)) := by rfl

/-- Definitional equivalence unfolding `IsNonsingularSteadyNSSolution`. -/
@[simp, grind =]
theorem isNonsingularSteadyNSSolution_iff {ν : ℝ} {uStar : Vh} {δ : ℝ} :
    IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ ↔ 0 < δ ∧ ∀ w : Vh,
      δ * formNorm (galerkinGradForm Vh) w ≤ dualFormNorm (galerkinGradForm Vh)
        ((newtonLinearizedForm hb hd1 hd3 Vh ν uStar w).toLinearMap) := by exact Iff.rfl

/-- Exact equivalence between `IsNonsingularSteadyNSSolution` and the ratio-supremum inf--sup
condition on $V_h$. -/
theorem isNonsingularSteadyNSSolution_iff_sSup (ν : ℝ) (uStar : Vh) (δ : ℝ) :
    IsNonsingularSteadyNSSolution hb hd1 hd3 Vh ν uStar δ ↔ 0 < δ ∧ ∀ w : Vh,
      δ * formNorm (galerkinGradForm Vh) w ≤ sSup {r : ℝ | ∃ v : Vh, v ≠ 0 ∧
        r = newtonLinearizedForm hb hd1 hd3 Vh ν uStar w v / formNorm (galerkinGradForm Vh) v} := by
  rw [isNonsingularSteadyNSSolution_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun w ↦ by
    rw [dualFormNorm_eq_sSup_div_nonzero hb Vh (newtonLinearizedForm hb hd1 hd3 Vh ν uStar w)]

end NewtonLinearizedForm

end PicardAndNewtonDefs

end Papers.arxiv_2402_12304
