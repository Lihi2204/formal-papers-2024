module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v4), https://arxiv.org/abs/2401.00310v4, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.VariationalLemmas

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Explicit Inverse of the Defect Derivative and Lemma 3.3

This module formalizes equations (3.5), (3.7), (3.8), (3.12), and (3.13) and **Lemma 3.3** of
Zuyev and Benner (`arXiv:2401.00310v4`):

- The inner variational integral $\int_0^t \Phi_x^{-1}(s) g'(x(s)) \delta y(s)\,ds$
  (`variationalInnerIntegral`) and the integration constant functional $C_x(\delta y)$ in equation
  (3.8) (`variationalConst`).
- The auxiliary nonhomogeneous variational solution $\delta z(t) = \delta x(t) + \delta y(t)$ and
  its differential equation (3.5) (`variationalSumTraj`, `hasDerivAt_variationalSumTraj`).
- The explicit inverse operator $[P'(x)]^{-1} : X \to X$ defined by equation (3.7)
  (`periodicDefectDerivInvCLM`), its two-sided inverse identities with $P'(x)$ when $M_x$ is
  nonsingular (`periodicDefectDerivCLM_apply_inv_apply`,
  `periodicDefectDerivInvCLM_apply_deriv_apply`, `periodicDefectDerivEquiv`), the intermediate norm
  estimates in (3.13) (`norm_periodicDefectDerivInvCLM_le_of_norm_const`,
  `norm_variationalConst_le`), and the operator norm bound $\|[P'(x)]^{-1}\| \le \rho_1$ in (3.12)
  (**Lemma 3.3**, `newtonBoundRho1`, `norm_periodicDefectDerivInvCLM_apply_le`,
  `norm_periodicDefectDerivInvCLM_le`).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Inner Variational Integral and Integration Constant $C_x$ (Equation (3.8)) -/

private lemma continuous_matCLM_local {n : ℕ} :
    Continuous (matCLM (n := n)) := by
  have heq : (matCLM (n := n)) = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :=
    funext matCLM_def
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM

/-- Inner variational integral $\int_0^t \Phi_x^{-1}(s) g'(x(s)) \delta y(s)\,ds$ appearing in
equations (3.7)–(3.8). -/
noncomputable def variationalInnerIntegral {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δy : TrajSpace n τ) (t : ℝ) : StateVec n :=
  ∫ s in (0 : ℝ)..t,
    matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)

theorem variationalInnerIntegral_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δy : TrajSpace n τ) (t : ℝ) :
    variationalInnerIntegral hτ A g' x δy t =
      ∫ s in (0 : ℝ)..t,
        matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s) := by rfl

@[simp]
theorem variationalInnerIntegral_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δy : TrajSpace n τ) :
    variationalInnerIntegral hτ A g' x δy 0 = 0 :=
  intervalIntegral.integral_same

private lemma continuous_innerIntegrand {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) :
    Continuous (fun s ↦
      matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)) :=
  (continuous_matCLM_local.comp
    ((continuous_inv_fundamentalMatrix hτ A hcont).mul hcont)).clm_apply
    (continuous_trajAt hτ δy)

theorem continuous_variationalInnerIntegral {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) :
    Continuous (variationalInnerIntegral hτ A g' x δy) := by
  unfold variationalInnerIntegral
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_innerIntegrand hτ A hcont δy).intervalIntegrable a b) 0

theorem hasDerivAt_variationalInnerIntegral {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) (t : ℝ) :
    HasDerivAt (variationalInnerIntegral hτ A g' x δy)
      (matCLM ((fundamentalMatrix hτ A g' x t)⁻¹ * g' (trajAt hτ x t)) (trajAt hτ δy t)) t := by
  unfold variationalInnerIntegral
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_innerIntegrand hτ A hcont δy).intervalIntegrable 0 t)
    ((continuous_innerIntegrand hτ A hcont δy).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_innerIntegrand hτ A hcont δy).continuousAt

theorem variationalInnerIntegral_add {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy₁ δy₂ : TrajSpace n τ) (t : ℝ) :
    variationalInnerIntegral hτ A g' x (δy₁ + δy₂) t =
      variationalInnerIntegral hτ A g' x δy₁ t +
        variationalInnerIntegral hτ A g' x δy₂ t := by
  simp only [variationalInnerIntegral_def, trajAt_add, map_add]
  exact intervalIntegral.integral_add
    ((continuous_innerIntegrand hτ A hcont δy₁).intervalIntegrable 0 t)
    ((continuous_innerIntegrand hτ A hcont δy₂).intervalIntegrable 0 t)

theorem variationalInnerIntegral_smul {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (c : ℝ) (δy : TrajSpace n τ) (t : ℝ) :
    variationalInnerIntegral hτ A g' x (c • δy) t =
      c • variationalInnerIntegral hτ A g' x δy t := by
  simp only [variationalInnerIntegral_def, trajAt_smul, map_smul,
    intervalIntegral.integral_smul]

/-- **Equation (3.8)**: integration constant vector
$$C_x(\delta y) = M_x^{-1} (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-tA} g'(x(t))
\left\{ \delta y(t) + \Phi_x(t) \int_0^t \Phi_x^{-1}(s) g'(x(s)) \delta y(s)\,ds \right\} dt.$$ -/
noncomputable def variationalConst {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δy : TrajSpace n τ) : StateVec n :=
  matCLM ((variationalMatrix hτ A g' x)⁻¹ * (matExp A (-τ) - 1)⁻¹)
    (∫ t in (0 : ℝ)..τ,
      matCLM (matExp A (-t) * g' (trajAt hτ x t))
        (trajAt hτ δy t +
          matCLM (fundamentalMatrix hτ A g' x t)
            (variationalInnerIntegral hτ A g' x δy t)))

theorem variationalConst_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δy : TrajSpace n τ) :
    variationalConst hτ A g' x δy =
      matCLM ((variationalMatrix hτ A g' x)⁻¹ * (matExp A (-τ) - 1)⁻¹)
        (∫ t in (0 : ℝ)..τ,
          matCLM (matExp A (-t) * g' (trajAt hτ x t))
            (trajAt hτ δy t +
              matCLM (fundamentalMatrix hτ A g' x t)
                (variationalInnerIntegral hτ A g' x δy t))) := by rfl

private lemma continuous_constIntegrand {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) :
    Continuous (fun t ↦
      matCLM (matExp A (-t) * g' (trajAt hτ x t))
        (trajAt hτ δy t +
          matCLM (fundamentalMatrix hτ A g' x t)
            (variationalInnerIntegral hτ A g' x δy t))) :=
  (continuous_matCLM_local.comp
    (((continuous_matExp A).comp continuous_neg).mul hcont)).clm_apply
    ((continuous_trajAt hτ δy).add
      ((continuous_matCLM_local.comp (continuous_fundamentalMatrix hτ A hcont)).clm_apply
        (continuous_variationalInnerIntegral hτ A hcont δy)))

theorem variationalConst_add {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy₁ δy₂ : TrajSpace n τ) :
    variationalConst hτ A g' x (δy₁ + δy₂) =
      variationalConst hτ A g' x δy₁ + variationalConst hτ A g' x δy₂ := by
  rw [variationalConst_def, variationalConst_def, variationalConst_def, ← map_add]
  congr 1
  have h1 := (continuous_constIntegrand hτ A hcont δy₁).intervalIntegrable (μ := volume) 0 τ
  have h2 := (continuous_constIntegrand hτ A hcont δy₂).intervalIntegrable (μ := volume) 0 τ
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [trajAt_add, variationalInnerIntegral_add hτ A hcont δy₁ δy₂ t, map_add]
  abel

theorem variationalConst_smul {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (c : ℝ) (δy : TrajSpace n τ) :
    variationalConst hτ A g' x (c • δy) = c • variationalConst hτ A g' x δy := by
  rw [variationalConst_def, variationalConst_def, ← map_smul,
    ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [trajAt_smul, variationalInnerIntegral_smul, map_smul, ← smul_add, map_smul]

/-! ### Auxiliary Variational Solution $\delta z(t)$ (Equation (3.5)) -/

/-- Auxiliary trajectory $\delta z(t) = \Phi_x(t) C - \Phi_x(t) \int_0^t \Phi_x^{-1}(s) g'(x(s))
\delta y(s)\,ds$ solving the nonhomogeneous variational system (3.5). -/
noncomputable def variationalSumTraj {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (C : StateVec n) (δy : TrajSpace n τ) (t : ℝ) : StateVec n :=
  matCLM (fundamentalMatrix hτ A g' x t) (C - variationalInnerIntegral hτ A g' x δy t)

theorem variationalSumTraj_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (C : StateVec n) (δy : TrajSpace n τ) (t : ℝ) :
    variationalSumTraj hτ A g' x C δy t =
      matCLM (fundamentalMatrix hτ A g' x t)
        (C - variationalInnerIntegral hτ A g' x δy t) := by rfl

@[simp]
theorem variationalSumTraj_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) (C : StateVec n) (δy : TrajSpace n τ) :
    variationalSumTraj hτ A g' x C δy 0 = C := by
  simp [variationalSumTraj]

private noncomputable def matCLMCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] StateVec n →L[ℝ] StateVec n :=
  LinearMap.mkContinuous
    { toFun := matCLM
      map_add' := matCLM_add
      map_smul' := fun c M ↦ by
        simp only [matCLM_def, RingHom.id_apply, map_smul] }
    1
    (fun M ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, norm_matCLM])

private lemma matCLMCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matCLMCLM M = matCLM M := rfl

private lemma hasDerivAt_matCLM_apply {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {v : ℝ → StateVec n} {v' : StateVec n} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ matCLM (M s) (v s)) (matCLM (M t) v' + matCLM M' (v t)) t := by
  have hL : HasDerivAt (fun s ↦ matCLMCLM (M s)) (matCLMCLM M') t :=
    matCLMCLM.hasFDerivAt.comp_hasDerivAt t hM
  have hd : HasDerivAt (fun s ↦ matCLM (M s) (v s)) (matCLM M' (v t) + matCLM (M t) v') t :=
    hL.clm_apply hv
  exact hd.congr_deriv (add_comm _ _)

/-- **Equation (3.5)**: the auxiliary function
$\delta z(t) = \Phi_x(t) C - \Phi_x(t) \int_0^t \Phi_x^{-1}(s) g'(x(s)) \delta y(s)\,ds$
satisfies the nonhomogeneous variational differential equation
$\dot{\delta z}(t) = (A + g'(x(t))) \delta z(t) - g'(x(t)) \delta y(t)$. -/
theorem hasDerivAt_variationalSumTraj {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (C : StateVec n) (δy : TrajSpace n τ) (t : ℝ) :
    HasDerivAt (variationalSumTraj hτ A g' x C δy)
      (matCLM (A + g' (trajAt hτ x t)) (variationalSumTraj hτ A g' x C δy t) -
        matCLM (g' (trajAt hτ x t)) (trajAt hτ δy t)) t := by
  have hM := hasDerivAt_fundamentalMatrix hτ A hcont t
  have hv := (hasDerivAt_const t C).sub (hasDerivAt_variationalInnerIntegral hτ A hcont δy t)
  rw [zero_sub] at hv
  have hd := hasDerivAt_matCLM_apply hM hv
  refine hd.congr_deriv ?_
  rw [map_neg, ← matCLM_mul_apply, ← Matrix.mul_assoc,
    fundamentalMatrix_mul_inv hτ A hcont t, Matrix.one_mul, matCLM_mul_apply,
    Pi.sub_apply, ← variationalSumTraj_def, add_comm, sub_eq_add_neg]

private lemma hasDerivAt_matExp_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ matExp A (-s)) (-(matExp A (-t) * A)) t := by
  have heq : (fun s ↦ matExp A (-s)) =
      fun s ↦ ltvStateTransition (fun _ ↦ A) 0 s := by
    ext s
    rw [ltvStateTransition_const, zero_sub, matExp_def]
  have h0 : ltvStateTransition (fun _ ↦ A) 0 t = matExp A (-t) := by
    rw [ltvStateTransition_const, zero_sub, matExp_def]
  rw [heq, ← h0]
  exact hasDerivAt_ltvStateTransition_right continuous_const 0 t

private lemma hasDerivAt_exp_neg_variationalSumTraj {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (C : StateVec n) (δy : TrajSpace n τ) (t : ℝ) :
    HasDerivAt (fun s ↦ matExpCLM A (-s) (variationalSumTraj hτ A g' x C δy s))
      (matExpCLM A (-t)
        (matCLM (g' (trajAt hτ x t))
          (variationalSumTraj hτ A g' x C δy t - trajAt hτ δy t))) t := by
  have h1 := hasDerivAt_matExp_neg A t
  have h2 := hasDerivAt_variationalSumTraj hτ A hcont C δy t
  have hd := hasDerivAt_matCLM_apply h1 h2
  simp only [matExpCLM_def]
  refine hd.congr_deriv ?_
  simp only [map_sub, ← matCLM_mul_apply, matCLM_neg, neg_apply]
  have hmat : matExp A (-t) * (A + g' (trajAt hτ x t)) =
      matExp A (-t) * A + matExp A (-t) * g' (trajAt hτ x t) := Matrix.mul_add _ _ _
  rw [hmat, matCLM_add, add_apply]
  abel

private lemma exp_neg_variationalSumTraj_sub_const {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (C : StateVec n) (δy : TrajSpace n τ) (t : ℝ) :
    matExpCLM A (-t) (variationalSumTraj hτ A g' x C δy t) - C =
      ∫ s in (0 : ℝ)..t,
        matExpCLM A (-s)
          (matCLM (g' (trajAt hτ x s))
            (variationalSumTraj hτ A g' x C δy s - trajAt hτ δy s)) := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r ↦ matExpCLM A (-r) (variationalSumTraj hτ A g' x C δy r))
        (matExpCLM A (-s)
          (matCLM (g' (trajAt hτ x s))
            (variationalSumTraj hτ A g' x C δy s - trajAt hτ δy s))) s :=
    fun s _ ↦ hasDerivAt_exp_neg_variationalSumTraj hτ A hcont C δy s
  have hint_cont : Continuous (fun s ↦
      matExpCLM A (-s)
        (matCLM (g' (trajAt hτ x s))
          (variationalSumTraj hτ A g' x C δy s - trajAt hτ δy s))) :=
    ((continuous_matExpCLM A).comp continuous_neg).clm_apply
      ((continuous_matCLM_local.comp hcont).clm_apply
        (((continuous_matCLM_local.comp (continuous_fundamentalMatrix hτ A hcont)).clm_apply
          (continuous_const.sub (continuous_variationalInnerIntegral hτ A hcont δy))).sub
          (continuous_trajAt hτ δy)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint_cont.intervalIntegrable 0 t)
  simpa [variationalSumTraj_zero] using hftc.symm

/-! ### Explicit Inverse Operator $[P'(x)]^{-1}$ (Equation (3.7)) and Lemma 3.3 -/

/-- Trajectory defined by equation (3.7):
$$\delta x(t) = \Phi_x(t) C_x(\delta y) - \Phi_x(t) \int_0^t \Phi_x^{-1}(s) g'(x(s))
\delta y(s)\,ds - \delta y(t)$$
when $s \mapsto g'(x(s))$ is continuous (and $0$ otherwise). -/
noncomputable def periodicDefectDerivInvTraj {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x δy : TrajSpace n τ) : TrajSpace n τ := by
  classical
  exact if hcont : Continuous (fun s ↦ g' (trajAt hτ x s)) then
    ⟨fun t ↦
      matCLM (fundamentalMatrix hτ A g' x (t : ℝ)) (variationalConst hτ A g' x δy) -
        matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
          (variationalInnerIntegral hτ A g' x δy (t : ℝ)) -
        δy t,
      ((((continuous_matCLM_local.comp
        ((continuous_fundamentalMatrix hτ A hcont).comp continuous_subtype_val)).clm_apply
        continuous_const).sub
        ((continuous_matCLM_local.comp
          ((continuous_fundamentalMatrix hτ A hcont).comp continuous_subtype_val)).clm_apply
          ((continuous_variationalInnerIntegral hτ A hcont δy).comp
            continuous_subtype_val))).sub δy.continuous)⟩
  else 0

theorem periodicDefectDerivInvTraj_apply_of_continuous {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) (t : TimeInterval τ) :
    periodicDefectDerivInvTraj hτ A g' x δy t =
      matCLM (fundamentalMatrix hτ A g' x (t : ℝ)) (variationalConst hτ A g' x δy) -
        matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
          (variationalInnerIntegral hτ A g' x δy (t : ℝ)) -
        δy t := by
  unfold periodicDefectDerivInvTraj
  rw [dite_eq_left_of_eq_true (eq_true hcont)]
  rfl

theorem trajAt_periodicDefectDerivInvTraj_eq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) {s : ℝ} (hs : s ∈ Set.Icc 0 τ) :
    trajAt hτ (periodicDefectDerivInvTraj hτ A g' x δy) s =
      variationalSumTraj hτ A g' x (variationalConst hτ A g' x δy) δy s -
        trajAt hτ δy s := by
  rw [trajAt_of_mem hτ _ hs, trajAt_of_mem hτ δy hs,
    periodicDefectDerivInvTraj_apply_of_continuous hτ A hcont δy ⟨s, hs⟩,
    variationalSumTraj_def, map_sub]

/-- Continuous linear inverse operator $[P'(x)]^{-1} : X \to X$ defined by formulas (3.7)–(3.8). -/
noncomputable def periodicDefectDerivInvCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g' : StateVec n → Matrix (Fin n) (Fin n) ℝ)
    (x : TrajSpace n τ) : TrajSpace n τ →L[ℝ] TrajSpace n τ := by
  classical
  exact if hcont : Continuous (fun s ↦ g' (trajAt hτ x s)) then
    let KΦ := sSup ((fun s ↦ ‖fundamentalMatrix hτ A g' x s‖) '' Set.Icc 0 τ)
    let KΨ := sSup ((fun s ↦ ‖(fundamentalMatrix hτ A g' x s)⁻¹‖) '' Set.Icc 0 τ)
    let Kg := sSup ((fun s ↦ ‖g' (trajAt hτ x s)‖) '' Set.Icc 0 τ)
    let KE := sSup ((fun s ↦ ‖matExp A (-s)‖) '' Set.Icc 0 τ)
    let KM := ‖(variationalMatrix hτ A g' x)⁻¹ * (matExp A (-τ) - 1)⁻¹‖
    let KI := τ * KΨ * Kg
    let KC := KM * τ * KE * Kg * (1 + KΦ * KI)
    LinearMap.mkContinuous
      { toFun := periodicDefectDerivInvTraj hτ A g' x
        map_add' := fun δy₁ δy₂ ↦ by
          apply ContinuousMap.ext; intro t
          simp only [ContinuousMap.add_apply,
            periodicDefectDerivInvTraj_apply_of_continuous hτ A hcont,
            variationalConst_add hτ A hcont, variationalInnerIntegral_add hτ A hcont, map_add]
          abel
        map_smul' := fun c δy ↦ by
          apply ContinuousMap.ext; intro t
          simp only [RingHom.id_apply, ContinuousMap.smul_apply,
            periodicDefectDerivInvTraj_apply_of_continuous hτ A hcont,
            variationalConst_smul, variationalInnerIntegral_smul, map_smul, smul_sub] }
      (KΦ * KC + KΦ * KI + 1)
      (fun δy ↦ by
        have hbΦ : BddAbove ((fun s ↦ ‖fundamentalMatrix hτ A g' x s‖) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image (continuous_fundamentalMatrix hτ A hcont).norm).bddAbove
        have hbΨ : BddAbove ((fun s ↦ ‖(fundamentalMatrix hτ A g' x s)⁻¹‖) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image (continuous_inv_fundamentalMatrix hτ A hcont).norm).bddAbove
        have hbg : BddAbove ((fun s ↦ ‖g' (trajAt hτ x s)‖) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image hcont.norm).bddAbove
        have hbE : BddAbove ((fun s ↦ ‖matExp A (-s)‖) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image ((continuous_matExp A).comp continuous_neg).norm).bddAbove
        have h0_mem : (0 : ℝ) ∈ Set.Icc 0 τ := Set.left_mem_Icc.mpr hτ
        have hKΦ0 : 0 ≤ KΦ := le_csSup_of_le hbΦ ⟨0, h0_mem, rfl⟩ (norm_nonneg _)
        have hKΨ0 : 0 ≤ KΨ := le_csSup_of_le hbΨ ⟨0, h0_mem, rfl⟩ (norm_nonneg _)
        have hKg0 : 0 ≤ Kg := le_csSup_of_le hbg ⟨0, h0_mem, rfl⟩ (norm_nonneg _)
        have hKE0 : 0 ≤ KE := le_csSup_of_le hbE ⟨0, h0_mem, rfl⟩ (norm_nonneg _)
        have hKM0 : 0 ≤ KM := norm_nonneg _
        have hKI0 : 0 ≤ KI := by positivity
        have hKC0 : 0 ≤ KC := by positivity
        have hI_bnd : ∀ t ∈ Set.Icc 0 τ,
            ‖variationalInnerIntegral hτ A g' x δy t‖ ≤ KI * ‖δy‖ := fun t ht ↦ by
          rw [variationalInnerIntegral_def]
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := KΨ * Kg * ‖δy‖) (a := (0 : ℝ)) (b := t) fun s hs ↦ by
              rw [Set.uIoc_of_le ht.1] at hs
              have hs_mem : s ∈ Set.Icc 0 τ := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
              have h1 : ‖(fundamentalMatrix hτ A g' x s)⁻¹‖ ≤ KΨ :=
                le_csSup hbΨ ⟨s, hs_mem, rfl⟩
              have h2 : ‖g' (trajAt hτ x s)‖ ≤ Kg :=
                le_csSup hbg ⟨s, hs_mem, rfl⟩
              calc ‖matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s))
                    (trajAt hτ δy s)‖
                  ≤ ‖(fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)‖ *
                      ‖trajAt hτ δy s‖ := by
                    rw [← norm_matCLM]
                    exact (matCLM _).le_opNorm _
                _ ≤ (KΨ * Kg) * ‖δy‖ :=
                    mul_le_mul
                      ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hKΨ0))
                      (norm_trajAt_le hτ δy s) (norm_nonneg _) (by positivity)
                _ = KΨ * Kg * ‖δy‖ := by ring
          rw [sub_zero, abs_of_nonneg ht.1] at hle
          calc ‖∫ s in (0 : ℝ)..t,
                matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s))
                  (trajAt hτ δy s)‖
              ≤ KΨ * Kg * ‖δy‖ * t := hle
            _ ≤ KΨ * Kg * ‖δy‖ * τ :=
                mul_le_mul_of_nonneg_left ht.2 (by positivity)
            _ = KI * ‖δy‖ := by dsimp [KI]; ring
        have hC_bnd : ‖variationalConst hτ A g' x δy‖ ≤ KC * ‖δy‖ := by
          rw [variationalConst_def]
          have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := KE * Kg * (1 + KΦ * KI) * ‖δy‖) (a := (0 : ℝ)) (b := τ) fun t ht ↦ by
              rw [Set.uIoc_of_le hτ] at ht
              have ht_mem : t ∈ Set.Icc 0 τ := ⟨le_of_lt ht.1, ht.2⟩
              have hE : ‖matExp A (-t)‖ ≤ KE := le_csSup hbE ⟨t, ht_mem, rfl⟩
              have hg : ‖g' (trajAt hτ x t)‖ ≤ Kg := le_csSup hbg ⟨t, ht_mem, rfl⟩
              have hΦ : ‖fundamentalMatrix hτ A g' x t‖ ≤ KΦ :=
                le_csSup hbΦ ⟨t, ht_mem, rfl⟩
              have hbrace : ‖trajAt hτ δy t +
                  matCLM (fundamentalMatrix hτ A g' x t)
                    (variationalInnerIntegral hτ A g' x δy t)‖ ≤
                  (1 + KΦ * KI) * ‖δy‖ := by
                calc ‖trajAt hτ δy t +
                      matCLM (fundamentalMatrix hτ A g' x t)
                        (variationalInnerIntegral hτ A g' x δy t)‖
                    ≤ ‖trajAt hτ δy t‖ +
                        ‖matCLM (fundamentalMatrix hτ A g' x t)
                          (variationalInnerIntegral hτ A g' x δy t)‖ := norm_add_le _ _
                  _ ≤ ‖δy‖ + KΦ * (KI * ‖δy‖) := by
                      refine add_le_add (norm_trajAt_le hτ δy t) ?_
                      calc ‖matCLM (fundamentalMatrix hτ A g' x t)
                            (variationalInnerIntegral hτ A g' x δy t)‖
                          ≤ ‖fundamentalMatrix hτ A g' x t‖ *
                              ‖variationalInnerIntegral hτ A g' x δy t‖ := by
                            rw [← norm_matCLM]; exact (matCLM _).le_opNorm _
                        _ ≤ KΦ * (KI * ‖δy‖) :=
                            mul_le_mul hΦ (hI_bnd t ht_mem) (norm_nonneg _) hKΦ0
                  _ = (1 + KΦ * KI) * ‖δy‖ := by ring
              calc ‖matCLM (matExp A (-t) * g' (trajAt hτ x t))
                    (trajAt hτ δy t +
                      matCLM (fundamentalMatrix hτ A g' x t)
                        (variationalInnerIntegral hτ A g' x δy t))‖
                  ≤ (KE * Kg) * ((1 + KΦ * KI) * ‖δy‖) := by
                    refine ((matCLM _).le_opNorm _).trans ?_
                    rw [norm_matCLM]
                    exact mul_le_mul
                      ((norm_mul_le _ _).trans (mul_le_mul hE hg (norm_nonneg _) hKE0))
                      hbrace (norm_nonneg _) (by positivity)
                _ = KE * Kg * (1 + KΦ * KI) * ‖δy‖ := by ring
          rw [sub_zero, abs_of_nonneg hτ] at hint_le
          calc ‖matCLM ((variationalMatrix hτ A g' x)⁻¹ * (matExp A (-τ) - 1)⁻¹)
                (∫ t in (0 : ℝ)..τ,
                  matCLM (matExp A (-t) * g' (trajAt hτ x t))
                    (trajAt hτ δy t +
                      matCLM (fundamentalMatrix hτ A g' x t)
                        (variationalInnerIntegral hτ A g' x δy t)))‖
              ≤ KM * (KE * Kg * (1 + KΦ * KI) * ‖δy‖ * τ) := by
                refine ((matCLM _).le_opNorm _).trans ?_
                rw [norm_matCLM]
                exact mul_le_mul_of_nonneg_left hint_le hKM0
            _ = KC * ‖δy‖ := by dsimp [KC]; ring
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [periodicDefectDerivInvTraj_apply_of_continuous hτ A hcont δy t]
        have hΦ : ‖fundamentalMatrix hτ A g' x (t : ℝ)‖ ≤ KΦ :=
          le_csSup hbΦ ⟨(t : ℝ), t.2, rfl⟩
        calc ‖matCLM (fundamentalMatrix hτ A g' x (t : ℝ)) (variationalConst hτ A g' x δy) -
              matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
                (variationalInnerIntegral hτ A g' x δy (t : ℝ)) - δy t‖
            ≤ ‖matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
                (variationalConst hτ A g' x δy)‖ +
              ‖matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
                (variationalInnerIntegral hτ A g' x δy (t : ℝ))‖ + ‖δy t‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ KΦ * (KC * ‖δy‖) + KΦ * (KI * ‖δy‖) + ‖δy‖ := by
              refine add_le_add (add_le_add ?_ ?_) (ContinuousMap.norm_coe_le_norm δy t)
              · refine ((matCLM _).le_opNorm _).trans ?_
                rw [norm_matCLM]
                exact mul_le_mul hΦ hC_bnd (norm_nonneg _) hKΦ0
              · refine ((matCLM _).le_opNorm _).trans ?_
                rw [norm_matCLM]
                exact mul_le_mul hΦ (hI_bnd (t : ℝ) t.2) (norm_nonneg _) hKΦ0
          _ = (KΦ * KC + KΦ * KI + 1) * ‖δy‖ := by ring)
  else 0

/-- **Equation (3.7)**: pointwise formula for $\delta x = [P'(x)]^{-1} \delta y$:
$$([P'(x)]^{-1} \delta y)(t) = \Phi_x(t) C_x(\delta y) -
\Phi_x(t) \int_0^t \Phi_x^{-1}(s) g'(x(s)) \delta y(s)\,ds - \delta y(t).$$ -/
theorem periodicDefectDerivInvCLM_apply_eval {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) (t : TimeInterval τ) :
    periodicDefectDerivInvCLM hτ A g' x δy t =
      matCLM (fundamentalMatrix hτ A g' x (t : ℝ)) (variationalConst hτ A g' x δy) -
        matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
          (variationalInnerIntegral hτ A g' x δy (t : ℝ)) -
        δy t := by
  unfold periodicDefectDerivInvCLM
  rw [dite_eq_left_of_eq_true (eq_true hcont)]
  exact periodicDefectDerivInvTraj_apply_of_continuous hτ A hcont δy t

@[simp]
theorem periodicDefectDerivInvCLM_initTime {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (δy : TrajSpace n τ) :
    periodicDefectDerivInvCLM hτ A g' x δy (initTime hτ) =
      variationalConst hτ A g' x δy - δy (initTime hτ) := by
  rw [periodicDefectDerivInvCLM_apply_eval hτ A hcont δy (initTime hτ), coe_initTime,
    fundamentalMatrix_zero, variationalInnerIntegral_zero, map_zero, sub_zero, matCLM_one,
    ContinuousLinearMap.id_apply]

private lemma integral_matCLM_const_apply {n : ℕ} {a b : ℝ}
    {F : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : Continuous F) (v : StateVec n) :
    (∫ t in a..b, matCLM (F t) v) = matCLM (∫ t in a..b, F t) v := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] StateVec n :=
    (ContinuousLinearMap.apply ℝ (StateVec n) v).comp matCLMCLM
  have h1 := L.intervalIntegral_comp_comm (hF.intervalIntegrable (μ := volume) a b)
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    matCLMCLM_apply] using h1

private lemma periodicConstDerivCLM_inv_eq_variationalConst {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) (δy : TrajSpace n τ) :
    periodicConstDerivCLM hτ A g' x (periodicDefectDerivInvCLM hτ A g' x δy) =
      variationalConst hτ A g' x δy := by
  let C := variationalConst hτ A g' x δy
  let δx := periodicDefectDerivInvCLM hτ A g' x δy
  have hδx_eq : δx = periodicDefectDerivInvTraj hτ A g' x δy := by
    dsimp [δx]
    unfold periodicDefectDerivInvCLM
    rw [dite_eq_left_of_eq_true (eq_true hcont)]
    rfl
  rw [periodicConstDerivCLM_apply hτ A hcont δx]
  have hint_congr :
      (∫ s in (0 : ℝ)..τ,
        matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ δx s))) =
      (∫ s in (0 : ℝ)..τ,
        matCLM (matExp A (-s) * g' (trajAt hτ x s) * fundamentalMatrix hτ A g' x s) C) -
      (∫ s in (0 : ℝ)..τ,
        matCLM (matExp A (-s) * g' (trajAt hτ x s))
          (trajAt hτ δy s +
            matCLM (fundamentalMatrix hτ A g' x s)
              (variationalInnerIntegral hτ A g' x δy s))) := by
    have hc1 : Continuous (fun s ↦
        matCLM (matExp A (-s) * g' (trajAt hτ x s) * fundamentalMatrix hτ A g' x s) C) :=
      (continuous_matCLM_local.comp
        ((((continuous_matExp A).comp continuous_neg).mul hcont).mul
          (continuous_fundamentalMatrix hτ A hcont))).clm_apply continuous_const
    have hc2 := continuous_constIntegrand hτ A hcont δy
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hτ] at hs
    rw [hδx_eq, trajAt_periodicDefectDerivInvTraj_eq hτ A hcont δy hs,
      variationalSumTraj_def, matExpCLM_def, ← matCLM_mul_apply, map_sub, map_sub, map_sub,
      ← matCLM_mul_apply, map_add]
    dsimp only [C]
    abel
  have hF_cont : Continuous
      (fun s ↦ matExp A (-s) * g' (trajAt hτ x s) * fundamentalMatrix hτ A g' x s) :=
    (((continuous_matExp A).comp continuous_neg).mul hcont).mul
      (continuous_fundamentalMatrix hτ A hcont)
  have hunit : IsUnit (matExp A (-τ) - 1).det :=
    isUnit_iff_ne_zero.mpr (hasNonresonantPeriod_iff.mp hA1)
  have hB_mul : (matExp A (-τ) - 1) * variationalAuxMatrix hτ A g' x =
      ∫ s in (0 : ℝ)..τ,
        matExp A (-s) * g' (trajAt hτ x s) * fundamentalMatrix hτ A g' x s := by
    rw [variationalAuxMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mul]
  have hM_mul :
      matCLM ((matExp A (-τ) - 1) * variationalMatrix hτ A g' x) C =
        ∫ s in (0 : ℝ)..τ,
          matCLM (matExp A (-s) * g' (trajAt hτ x s))
            (trajAt hτ δy s +
              matCLM (fundamentalMatrix hτ A g' x s)
                (variationalInnerIntegral hτ A g' x δy s)) := by
    dsimp [C]
    rw [variationalConst_def, ← matCLM_mul_apply, Matrix.mul_assoc,
      ← Matrix.mul_assoc (variationalMatrix hτ A g' x),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hunit, matCLM_one, ContinuousLinearMap.id_apply]
  rw [hint_congr, integral_matCLM_const_apply hF_cont C, ← hB_mul, ← hM_mul,
    ← sub_apply, ← matCLM_sub, ← Matrix.mul_sub, variationalMatrix_def, sub_sub_cancel,
    Matrix.mul_one, ← matCLM_mul_apply, Matrix.nonsing_inv_mul _ hunit, matCLM_one,
    ContinuousLinearMap.id_apply]

/-- **Lemma 3.3 (`\label{lemma_Pinv}`, right-inverse identity)**: if $(A1)$ holds,
$s \mapsto g'(x(s))$ is continuous, and $M_x$ is nonsingular, then
$P'(x) ([P'(x)]^{-1} \delta y) = \delta y$ for all $\delta y \in X$. -/
theorem periodicDefectDerivCLM_apply_inv_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) (δy : TrajSpace n τ) :
    periodicDefectDerivCLM hτ A g' x (periodicDefectDerivInvCLM hτ A g' x δy) = δy := by
  rw [periodicDefectDerivCLM_eq_iff_exp_neg hτ A hcont,
    periodicConstDerivCLM_inv_eq_variationalConst hτ A hA1 hcont hM δy]
  intro t
  let C := variationalConst hτ A g' x δy
  have hftc := exp_neg_variationalSumTraj_sub_const hτ A hcont C δy (t : ℝ)
  have hint_eq :
      (∫ s in (0 : ℝ)..(t : ℝ),
        matExpCLM A (-s)
          (matCLM (g' (trajAt hτ x s))
            (trajAt hτ (periodicDefectDerivInvCLM hτ A g' x δy) s))) =
      (∫ s in (0 : ℝ)..(t : ℝ),
        matExpCLM A (-s)
          (matCLM (g' (trajAt hτ x s))
            (variationalSumTraj hτ A g' x C δy s - trajAt hτ δy s))) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs_mem : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans t.2.2⟩
    have hδx_eq : periodicDefectDerivInvCLM hτ A g' x δy =
        periodicDefectDerivInvTraj hτ A g' x δy := by
      unfold periodicDefectDerivInvCLM
      rw [dite_eq_left_of_eq_true (eq_true hcont)]
      rfl
    rw [hδx_eq, trajAt_periodicDefectDerivInvTraj_eq hτ A hcont δy hs_mem]
  rw [hint_eq, ← hftc, periodicDefectDerivInvCLM_apply_eval hτ A hcont δy t,
    variationalSumTraj_def, map_sub, map_sub, map_sub, map_sub]
  dsimp only [C]
  abel

private lemma eq_zero_of_periodicDefectDerivCLM_eq_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) {w : TrajSpace n τ}
    (hw : periodicDefectDerivCLM hτ A g' x w = 0) :
    w = 0 := by
  have hw_exp := (periodicDefectDerivCLM_eq_iff_exp_neg hτ A hcont w 0).mp hw
  let C := periodicConstDerivCLM hτ A g' x w
  let w₀ : ℝ → StateVec n := fun s ↦ matCLM (fundamentalMatrix hτ A g' x s) C
  have hw₀_eq : w₀ = variationalSumTraj hτ A g' x C 0 := by
    ext s
    simp [w₀, variationalSumTraj_def, variationalInnerIntegral_def]
  have hw_int : ∀ s ∈ Set.Icc 0 τ,
      matExpCLM A (-s) (trajAt hτ w s) =
        C + ∫ r in (0 : ℝ)..s,
          matExpCLM A (-r) (matCLM (g' (trajAt hτ x r)) (trajAt hτ w r)) :=
    fun s hs ↦ by
      have h1 := hw_exp ⟨s, hs⟩
      simp only [ContinuousMap.zero_apply, map_zero] at h1
      rw [trajAt_of_mem hτ w hs]
      exact sub_eq_zero.mp h1 |>.symm
  have hw₀_int : ∀ s ∈ Set.Icc 0 τ,
      matExpCLM A (-s) (w₀ s) =
        C + ∫ r in (0 : ℝ)..s,
          matExpCLM A (-r) (matCLM (g' (trajAt hτ x r)) (w₀ r)) :=
    fun s _ ↦ by
      have h1 := exp_neg_variationalSumTraj_sub_const hτ A hcont C 0 s
      simp only [ ← hw₀_eq, trajAt_zero, sub_zero] at h1
      exact eq_add_of_sub_eq' h1
  let K : ℝ :=
    sSup ((fun r ↦ ‖matExpCLM A (-r)‖ * ‖g' (trajAt hτ x r)‖ * ‖matExpCLM A r‖) '' Set.Icc 0 τ)
  have hbK : BddAbove
      ((fun r ↦ ‖matExpCLM A (-r)‖ * ‖g' (trajAt hτ x r)‖ * ‖matExpCLM A r‖) '' Set.Icc 0 τ) :=
    (isCompact_Icc.image
      (((((continuous_matExpCLM A).comp continuous_neg).norm).mul hcont.norm).mul
        (continuous_matExpCLM A).norm)).bddAbove
  have hK0 : 0 ≤ K :=
    le_csSup_of_le hbK ⟨0, Set.left_mem_Icc.mpr hτ, rfl⟩ (by positivity)
  let u : ℝ → ℝ := fun s ↦ ‖matExpCLM A (-s) (trajAt hτ w s - w₀ s)‖
  have hu_cont : Continuous u :=
    (((continuous_matExpCLM A).comp continuous_neg).clm_apply
      ((continuous_trajAt hτ w).sub
        ((continuous_matCLM_local.comp (continuous_fundamentalMatrix hτ A hcont)).clm_apply
          continuous_const))).norm
  have hu_le : ∀ s ∈ Set.Icc 0 τ, u s ≤ 0 + ∫ r in (0 : ℝ)..s, K * u r := fun s hs ↦ by
    have hsub : matExpCLM A (-s) (trajAt hτ w s - w₀ s) =
        ∫ r in (0 : ℝ)..s,
          matExpCLM A (-r)
            (matCLM (g' (trajAt hτ x r))
              (matExpCLM A r (matExpCLM A (-r) (trajAt hτ w r - w₀ r)))) := by
      rw [map_sub, hw_int s hs, hw₀_int s hs, add_sub_add_left_eq_sub]
      have hc1 : Continuous (fun r ↦
          matExpCLM A (-r) (matCLM (g' (trajAt hτ x r)) (trajAt hτ w r))) :=
        ((continuous_matExpCLM A).comp continuous_neg).clm_apply
          ((continuous_matCLM_local.comp hcont).clm_apply (continuous_trajAt hτ w))
      have hc2 : Continuous (fun r ↦
          matExpCLM A (-r) (matCLM (g' (trajAt hτ x r)) (w₀ r))) :=
        ((continuous_matExpCLM A).comp continuous_neg).clm_apply
          ((continuous_matCLM_local.comp hcont).clm_apply
            ((continuous_matCLM_local.comp (continuous_fundamentalMatrix hτ A hcont)).clm_apply
              continuous_const))
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 s) (hc2.intervalIntegrable 0 s)]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [matExpCLM_apply_neg_self, map_sub, map_sub]
    dsimp [u]
    rw [zero_add, hsub]
    have hint_norm : Continuous (fun r ↦
        ‖matExpCLM A (-r)
          (matCLM (g' (trajAt hτ x r))
            (matExpCLM A r (matExpCLM A (-r) (trajAt hτ w r - w₀ r))))‖) :=
      (((continuous_matExpCLM A).comp continuous_neg).clm_apply
        ((continuous_matCLM_local.comp hcont).clm_apply
          ((continuous_matExpCLM A).clm_apply
            (((continuous_matExpCLM A).comp continuous_neg).clm_apply
              ((continuous_trajAt hτ w).sub
                ((continuous_matCLM_local.comp
                  (continuous_fundamentalMatrix hτ A hcont)).clm_apply
                  continuous_const)))))).norm
    exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 (hint_norm.intervalIntegrable 0 s)
        ((continuous_const.mul hu_cont).intervalIntegrable 0 s) fun r hr ↦ by
          have hr_mem : r ∈ Set.Icc 0 τ := ⟨hr.1, hr.2.trans hs.2⟩
          have hKr : ‖matExpCLM A (-r)‖ * ‖g' (trajAt hτ x r)‖ * ‖matExpCLM A r‖ ≤ K :=
            le_csSup hbK ⟨r, hr_mem, rfl⟩
          calc ‖matExpCLM A (-r)
                (matCLM (g' (trajAt hτ x r))
                  (matExpCLM A r (matExpCLM A (-r) (trajAt hτ w r - w₀ r))))‖
              ≤ ‖matExpCLM A (-r)‖ *
                  ‖matCLM (g' (trajAt hτ x r))
                    (matExpCLM A r (matExpCLM A (-r) (trajAt hτ w r - w₀ r)))‖ :=
                (matExpCLM A (-r)).le_opNorm _
            _ ≤ ‖matExpCLM A (-r)‖ *
                  (‖matCLM (g' (trajAt hτ x r))‖ *
                    ‖matExpCLM A r (matExpCLM A (-r) (trajAt hτ w r - w₀ r))‖) :=
                mul_le_mul_of_nonneg_left ((matCLM _).le_opNorm _) (norm_nonneg _)
            _ ≤ ‖matExpCLM A (-r)‖ *
                  (‖g' (trajAt hτ x r)‖ * (‖matExpCLM A r‖ * u r)) := by
                rw [norm_matCLM]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ((matExpCLM A r).le_opNorm _) (norm_nonneg _))
                  (norm_nonneg _)
            _ = (‖matExpCLM A (-r)‖ * ‖g' (trajAt hτ x r)‖ * ‖matExpCLM A r‖) * u r := by ring
            _ ≤ K * u r := mul_le_mul_of_nonneg_right hKr (norm_nonneg _))
  have hu_zero : ∀ s ∈ Set.Icc 0 τ, u s = 0 := fun s hs ↦ by
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := u) (k := fun _ ↦ K) (a := 0) (b := τ) (C := 0)
      hu_cont.continuousOn continuousOn_const.integrableOn_Icc
      (Filter.Eventually.of_forall fun _ ↦ hK0) hu_le s hs
    rw [zero_mul] at hgron
    exact le_antisymm hgron (norm_nonneg _)
  have hw_eq_w₀ : ∀ s ∈ Set.Icc 0 τ, trajAt hτ w s = w₀ s := fun s hs ↦ by
    have h1 : matExpCLM A (-s) (trajAt hτ w s - w₀ s) = 0 :=
      norm_eq_zero.mp (hu_zero s hs)
    have h2 := congrArg (matExpCLM A s) h1
    rw [matExpCLM_apply_neg_self, map_zero] at h2
    exact sub_eq_zero.mp h2
  have hC_eq : C = matCLM (variationalAuxMatrix hτ A g' x) C := by
    have hint_eq :
        (∫ s in (0 : ℝ)..τ,
          matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ w s))) =
        ∫ s in (0 : ℝ)..τ,
          matCLM (matExp A (-s) * g' (trajAt hτ x s) * fundamentalMatrix hτ A g' x s) C := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hτ] at hs
      rw [hw_eq_w₀ s hs, matExpCLM_def, ← matCLM_mul_apply, ← matCLM_mul_apply]
    have hF_cont : Continuous
        (fun s ↦ matExp A (-s) * g' (trajAt hτ x s) * fundamentalMatrix hτ A g' x s) :=
      (((continuous_matExp A).comp continuous_neg).mul hcont).mul
        (continuous_fundamentalMatrix hτ A hcont)
    calc C = periodicConstDerivCLM hτ A g' x w := rfl
      _ = matCLM (matExp A (-τ) - 1)⁻¹
            (∫ s in (0 : ℝ)..τ,
              matExpCLM A (-s) (matCLM (g' (trajAt hτ x s)) (trajAt hτ w s))) :=
          periodicConstDerivCLM_apply hτ A hcont w
      _ = matCLM (variationalAuxMatrix hτ A g' x) C := by
          rw [hint_eq, integral_matCLM_const_apply hF_cont C, ← matCLM_mul_apply,
            ← variationalAuxMatrix_def]
  have hMC : matCLM (variationalMatrix hτ A g' x) C = 0 := by
    rw [variationalMatrix_def, matCLM_sub, sub_apply, matCLM_one,
      ContinuousLinearMap.id_apply, ← hC_eq, sub_self]
  have hC0 : C = 0 := by
    have h1 := congrArg (matCLM (variationalMatrix hτ A g' x)⁻¹) hMC
    rw [← matCLM_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
      matCLM_one, ContinuousLinearMap.id_apply, map_zero] at h1
    exact h1
  apply ContinuousMap.ext; intro t
  have ht := hw_eq_w₀ (t : ℝ) t.2
  rw [trajAt_of_mem hτ w t.2] at ht
  simp [ht, w₀, hC0]

/-- **Lemma 3.3 (`\label{lemma_Pinv}`, left-inverse identity)**: if $(A1)$ holds,
$s \mapsto g'(x(s))$ is continuous, and $M_x$ is nonsingular, then
$[P'(x)]^{-1} (P'(x) \delta x) = \delta x$ for all $\delta x \in X$. -/
theorem periodicDefectDerivInvCLM_apply_deriv_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) (δx : TrajSpace n τ) :
    periodicDefectDerivInvCLM hτ A g' x (periodicDefectDerivCLM hτ A g' x δx) = δx := by
  have hzero : periodicDefectDerivCLM hτ A g' x
      (periodicDefectDerivInvCLM hτ A g' x (periodicDefectDerivCLM hτ A g' x δx) - δx) = 0 := by
    rw [map_sub, periodicDefectDerivCLM_apply_inv_apply hτ A hA1 hcont hM, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_periodicDefectDerivCLM_eq_zero hτ A hcont hM hzero)

/-- **Lemma 3.3 (`\label{lemma_Pinv}`, continuous linear equivalence)**: when $(A1)$ holds,
$s \mapsto g'(x(s))$ is continuous, and $M_x$ is nonsingular, $P'(x) : X \simeq_L X$ is a
continuous linear isomorphism with inverse $[P'(x)]^{-1}$. -/
noncomputable def periodicDefectDerivEquiv {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) :
    TrajSpace n τ ≃L[ℝ] TrajSpace n τ :=
  ContinuousLinearEquiv.equivOfInverse
    (periodicDefectDerivCLM hτ A g' x)
    (periodicDefectDerivInvCLM hτ A g' x)
    (periodicDefectDerivInvCLM_apply_deriv_apply hτ A hA1 hcont hM)
    (periodicDefectDerivCLM_apply_inv_apply hτ A hA1 hcont hM)

@[simp]
theorem periodicDefectDerivEquiv_toCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) :
    (periodicDefectDerivEquiv hτ A hA1 hcont hM : TrajSpace n τ →L[ℝ] TrajSpace n τ) =
      periodicDefectDerivCLM hτ A g' x := by rfl

@[simp]
theorem periodicDefectDerivEquiv_symm_toCLM {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0) :
    ((periodicDefectDerivEquiv hτ A hA1 hcont hM).symm : TrajSpace n τ →L[ℝ] TrajSpace n τ) =
      periodicDefectDerivInvCLM hτ A g' x := by rfl

/-! ### Norm Bounds (3.12)–(3.13) and Operator Norm Estimate in Lemma 3.3 -/

/-- **Equation (3.12)**: explicit operator-norm bound $\rho_1$ for $[P'(x)]^{-1}$:
$$\rho_1 = 1 + \frac{L M R_\tau (e^{\omega \tau} - 1) \phi_L(\tau)}{(1 - S) \omega}
+ \frac{L \phi_L(\tau) (\phi_L(\tau) - \sqrt{n})}{\|A\| + L}
\left(1 + \frac{L M R_\tau (e^{\omega \tau} - 1) \phi_L(\tau)}{(1 - S) \omega}\right).$$ -/
noncomputable def newtonBoundRho1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (τ M L ω : ℝ) : ℝ :=
  1 + (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) * phiLBound n A L τ) /
        ((1 - neumannThresholdS n A τ M L ω) * ω) +
    (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n)) / (‖A‖ + L) *
      (1 + (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) * phiLBound n A L τ) /
        ((1 - neumannThresholdS n A τ M L ω) * ω))

theorem newtonBoundRho1_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (τ M L ω : ℝ) :
    newtonBoundRho1 n A τ M L ω =
      1 + (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) * phiLBound n A L τ) /
            ((1 - neumannThresholdS n A τ M L ω) * ω) +
        (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n)) / (‖A‖ + L) *
          (1 + (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) * phiLBound n A L τ) /
            ((1 - neumannThresholdS n A τ M L ω) * ω)) := by rfl

private lemma phiLBound_sub_sqrt_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {τ L : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) :
    0 ≤ phiLBound n A L τ - Real.sqrt n := by
  have hle : phiLBound n A L 0 ≤ phiLBound n A L τ := phiLBound_mono A hL hτ
  rw [phiLBound_zero] at hle
  exact sub_nonneg.mpr hle

theorem one_le_newtonBoundRho1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    1 ≤ newtonBoundRho1 n A τ M L ω := by
  rw [newtonBoundRho1_def]
  have hM0 : 0 ≤ M := by linarith
  have hR0 : 0 ≤ resolventNormR A τ := resolventNormR_nonneg A τ
  have hphi0 : 0 ≤ phiLBound n A L τ := phiLBound_nonneg n A L τ
  have hexp0 : 0 ≤ Real.exp (ω * τ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hω.le hτ))
  have h1S : 0 < 1 - neumannThresholdS n A τ M L ω := sub_pos.mpr hS
  have hdiff : 0 ≤ phiLBound n A L τ - Real.sqrt n := phiLBound_sub_sqrt_nonneg n A hτ hL
  have hAL : 0 ≤ ‖A‖ + L := add_nonneg (norm_nonneg A) hL
  have hterm1 : 0 ≤ (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) * phiLBound n A L τ) /
      ((1 - neumannThresholdS n A τ M L ω) * ω) := by positivity
  have hterm2 : 0 ≤ (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n)) / (‖A‖ + L) :=
    div_nonneg (mul_nonneg (mul_nonneg hL hphi0) hdiff) hAL
  have hprod : 0 ≤ (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n)) / (‖A‖ + L) *
      (1 + (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) * phiLBound n A L τ) /
        ((1 - neumannThresholdS n A τ M L ω) * ω)) :=
    mul_nonneg hterm2 (by linarith)
  linarith

private lemma integral_exp_mul_const_local {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 := (h1.exp).div_const c
    simpa [mul_div_cancel_right₀ _ hc] using h2
  have hint : IntervalIntegrable (fun t ↦ Real.exp (c * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]

/-- Intermediate integral estimate used in equation (3.13): for all $t \in [0, \tau]$,
$$\left\|\int_0^t \Phi_x^{-1}(s) g'(x(s)) \delta y(s)\,ds\right\|
\le \frac{L (\phi_L(\tau) - \sqrt{n})}{\|A\| + L} \|\delta y\|.$$ -/
theorem norm_variationalInnerIntegral_le {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (δy : TrajSpace n τ) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖variationalInnerIntegral hτ A g' x δy t‖ ≤
      (L * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) * ‖δy‖ := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hzero : variationalInnerIntegral hτ A g' x δy t = 0 := by
      rw [variationalInnerIntegral_def]
      have hcongr : (∫ s in (0 : ℝ)..t,
          matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)) =
          ∫ _ in (0 : ℝ)..t, (0 : StateVec n) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs
        have hs_mem : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
        have hg0 : g' (trajAt hτ x s) = 0 :=
          norm_eq_zero.mp (le_antisymm (hbnd s hs_mem) (norm_nonneg _))
        simp [hg0]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero, norm_zero, zero_mul, zero_div, zero_mul]
  · have hc_pos : 0 < ‖A‖ + L := by linarith [norm_nonneg A]
    have hint_cont := continuous_innerIntegrand hτ A hcont δy
    have hphi_eq : (fun s ↦ (L * ‖δy‖) * phiLBound n A L s) =
        fun s ↦ (L * ‖δy‖) * (Real.sqrt n * Real.exp ((‖A‖ + L) * s)) :=
      funext fun s ↦ by rw [phiLBound_def]
    have hphi_cont : Continuous (fun s ↦ (L * ‖δy‖) * phiLBound n A L s) := by
      rw [hphi_eq]
      exact continuous_const.mul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hpoint : ∀ s ∈ Set.Icc 0 t,
        ‖matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)‖ ≤
          (L * ‖δy‖) * phiLBound n A L s := fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 : ‖(fundamentalMatrix hτ A g' x s)⁻¹‖ ≤ phiLBound n A L s :=
        norm_inv_fundamentalMatrix_le_phiLBound hτ hL A hcont hbnd hs_mem
      have h2 : ‖g' (trajAt hτ x s)‖ ≤ L := hbnd s hs_mem
      have h3 : ‖trajAt hτ δy s‖ ≤ ‖δy‖ := norm_trajAt_le hτ δy s
      calc ‖matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)‖
          ≤ ‖(fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)‖ * ‖trajAt hτ δy s‖ := by
            rw [← norm_matCLM]; exact (matCLM _).le_opNorm _
        _ ≤ (‖(fundamentalMatrix hτ A g' x s)⁻¹‖ * ‖g' (trajAt hτ x s)‖) * ‖trajAt hτ δy s‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (phiLBound n A L s * L) * ‖δy‖ :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (phiLBound_nonneg n A L s))
              h3 (norm_nonneg _) (mul_nonneg (phiLBound_nonneg n A L s) hL)
        _ = (L * ‖δy‖) * phiLBound n A L s := by ring
    have hint_phi : (∫ s in (0 : ℝ)..t, phiLBound n A L s) =
        (phiLBound n A L t - Real.sqrt n) / (‖A‖ + L) := by
      have hfun : (fun s ↦ phiLBound n A L s) =
          fun s ↦ Real.sqrt n * Real.exp ((‖A‖ + L) * s) := funext (phiLBound_def n A L)
      rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_const_local hc_pos.ne' 0 t,
        mul_zero, Real.exp_zero, phiLBound_def]
      ring
    have hphi_le : (phiLBound n A L t - Real.sqrt n) / (‖A‖ + L) ≤
        (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (phiLBound_mono A hL ht.2) _) hc_pos.le
    rw [variationalInnerIntegral_def]
    calc ‖∫ s in (0 : ℝ)..t,
          matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)‖
        ≤ ∫ s in (0 : ℝ)..t,
            ‖matCLM ((fundamentalMatrix hτ A g' x s)⁻¹ * g' (trajAt hτ x s)) (trajAt hτ δy s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (L * ‖δy‖) * phiLBound n A L s :=
          intervalIntegral.integral_mono_on ht.1 (hint_cont.norm.intervalIntegrable 0 t)
            (hphi_cont.intervalIntegrable 0 t) hpoint
      _ = (L * ‖δy‖) * ((phiLBound n A L t - Real.sqrt n) / (‖A‖ + L)) := by
          rw [intervalIntegral.integral_const_mul, hint_phi]
      _ ≤ (L * ‖δy‖) * ((phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) :=
          mul_le_mul_of_nonneg_left hphi_le (mul_nonneg hL (norm_nonneg δy))
      _ = (L * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) * ‖δy‖ := by ring

/-- **Equation (3.13) (`\label{deltaCest}`, first inequality)**: under $(A1)$ and nonsingularity
of $M_x$, for $s \mapsto g'(x(s))$ continuous with $\|g'(x(s))\| \le L$,
$$\|[P'(x)]^{-1} \delta y\| \le \phi_L(\tau) \|C_x(\delta y)\| +
\left(\frac{L \phi_L(\tau) (\phi_L(\tau) - \sqrt{n})}{\|A\| + L} + 1\right) \|\delta y\|.$$ -/
theorem norm_periodicDefectDerivInvCLM_le_of_norm_const {n : ℕ} {τ L : ℝ} (hτ : 0 ≤ τ)
    (hL : 0 ≤ L) (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ}
    {x : TrajSpace n τ} (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hM : (variationalMatrix hτ A g' x).det ≠ 0)
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (δy : TrajSpace n τ) :
    ‖(periodicDefectDerivEquiv hτ A hA1 hcont hM).symm δy‖ ≤
      phiLBound n A L τ * ‖variationalConst hτ A g' x δy‖ +
        (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L) + 1) *
          ‖δy‖ := by
  rw [← ContinuousLinearEquiv.coe_coe, periodicDefectDerivEquiv_symm_toCLM]
  have hphi0 : 0 ≤ phiLBound n A L τ := phiLBound_nonneg n A L τ
  have hdiff : 0 ≤ phiLBound n A L τ - Real.sqrt n := phiLBound_sub_sqrt_nonneg n A hτ hL
  have hAL : 0 ≤ ‖A‖ + L := add_nonneg (norm_nonneg A) hL
  have hcoeff0 : 0 ≤ L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L) + 1 :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hL hphi0) hdiff) hAL) zero_le_one
  have hRHS0 : 0 ≤ phiLBound n A L τ * ‖variationalConst hτ A g' x δy‖ +
      (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L) + 1) * ‖δy‖ :=
    add_nonneg (mul_nonneg hphi0 (norm_nonneg _)) (mul_nonneg hcoeff0 (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hRHS0).mpr fun t ↦ ?_
  rw [periodicDefectDerivInvCLM_apply_eval hτ A hcont δy t]
  have hΦ : ‖fundamentalMatrix hτ A g' x (t : ℝ)‖ ≤ phiLBound n A L τ :=
    (norm_fundamentalMatrix_le_phiLBound hτ hL A hcont hbnd t.2).trans (phiLBound_mono A hL t.2.2)
  have hI := norm_variationalInnerIntegral_le hτ hL A hcont hbnd δy t.2
  calc ‖matCLM (fundamentalMatrix hτ A g' x (t : ℝ)) (variationalConst hτ A g' x δy) -
        matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
          (variationalInnerIntegral hτ A g' x δy (t : ℝ)) - δy t‖
      ≤ ‖matCLM (fundamentalMatrix hτ A g' x (t : ℝ)) (variationalConst hτ A g' x δy)‖ +
        ‖matCLM (fundamentalMatrix hτ A g' x (t : ℝ))
          (variationalInnerIntegral hτ A g' x δy (t : ℝ))‖ + ‖δy t‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ phiLBound n A L τ * ‖variationalConst hτ A g' x δy‖ +
        phiLBound n A L τ * ((L * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) * ‖δy‖) +
        ‖δy‖ := by
        refine add_le_add (add_le_add ?_ ?_) (ContinuousMap.norm_coe_le_norm δy t)
        · refine ((matCLM _).le_opNorm _).trans ?_
          rw [norm_matCLM]
          exact mul_le_mul_of_nonneg_right hΦ (norm_nonneg _)
        · refine ((matCLM _).le_opNorm _).trans ?_
          rw [norm_matCLM]
          exact mul_le_mul hΦ hI (norm_nonneg _) hphi0
    _ = phiLBound n A L τ * ‖variationalConst hτ A g' x δy‖ +
        (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L) + 1) * ‖δy‖ := by
        ring

/-- **Equation (3.13) (`\label{deltaCest}`, second inequality)**: under $(A1)$, $(A2)$, and $(A5)$
($S < 1$),
$$\|C_x(\delta y)\| \le \frac{L M R_\tau (e^{\omega \tau} - 1)}{(1 - S) \omega}
\left(1 + \frac{L \phi_L(\tau) (\phi_L(\tau) - \sqrt{n})}{\|A\| + L}\right) \|\delta y\|.$$ -/
theorem norm_variationalConst_le {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) (δy : TrajSpace n τ) :
    ‖variationalConst hτ A g' x δy‖ ≤
      (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) /
        ((1 - neumannThresholdS n A τ M L ω) * ω)) *
        (1 + L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) * ‖δy‖ := by
  have hM0 : 0 ≤ M := by linarith
  have hphi0 : 0 ≤ phiLBound n A L τ := phiLBound_nonneg n A L τ
  have hdiff : 0 ≤ phiLBound n A L τ - Real.sqrt n := phiLBound_sub_sqrt_nonneg n A hτ hL
  have hAL : 0 ≤ ‖A‖ + L := add_nonneg (norm_nonneg A) hL
  have h1S : 0 < 1 - neumannThresholdS n A τ M L ω := sub_pos.mpr hS
  let β : ℝ := 1 + L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)
  have hβ0 : 0 ≤ β := add_nonneg zero_le_one
    (div_nonneg (mul_nonneg (mul_nonneg hL hphi0) hdiff) hAL)
  have hMx : ‖(variationalMatrix hτ A g' x)⁻¹‖ ≤ 1 / (1 - neumannThresholdS n A τ M L ω) :=
    norm_inv_variationalMatrix_le hτ hL hM hω A hA1 hexp hcont hbnd hS
  have hMat : ‖(variationalMatrix hτ A g' x)⁻¹ * (matExp A (-τ) - 1)⁻¹‖ ≤
      (1 / (1 - neumannThresholdS n A τ M L ω)) * resolventNormR A τ := by
    rw [resolventNormR_def]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hMx (norm_nonneg _))
  have hint_cont := continuous_constIntegrand hτ A hcont δy
  have hdom_cont : Continuous (fun t ↦ (M * L * β * ‖δy‖) * Real.exp (ω * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hpoint : ∀ t ∈ Set.Icc 0 τ,
      ‖matCLM (matExp A (-t) * g' (trajAt hτ x t))
        (trajAt hτ δy t +
          matCLM (fundamentalMatrix hτ A g' x t)
            (variationalInnerIntegral hτ A g' x δy t))‖ ≤
        (M * L * β * ‖δy‖) * Real.exp (ω * t) := fun t ht ↦ by
    have hnt : -t ∈ Set.Icc (-τ) τ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hE : ‖matExp A (-t)‖ ≤ M * Real.exp (ω * t) := by
      simpa [abs_neg, abs_of_nonneg ht.1] using hexp (-t) hnt
    have hg : ‖g' (trajAt hτ x t)‖ ≤ L := hbnd t ht
    have hΦ : ‖fundamentalMatrix hτ A g' x t‖ ≤ phiLBound n A L τ :=
      (norm_fundamentalMatrix_le_phiLBound hτ hL A hcont hbnd ht).trans (phiLBound_mono A hL ht.2)
    have hI := norm_variationalInnerIntegral_le hτ hL A hcont hbnd δy ht
    have hbrace : ‖trajAt hτ δy t +
        matCLM (fundamentalMatrix hτ A g' x t)
          (variationalInnerIntegral hτ A g' x δy t)‖ ≤ β * ‖δy‖ := by
      calc ‖trajAt hτ δy t +
            matCLM (fundamentalMatrix hτ A g' x t)
              (variationalInnerIntegral hτ A g' x δy t)‖
          ≤ ‖trajAt hτ δy t‖ +
              ‖matCLM (fundamentalMatrix hτ A g' x t)
                (variationalInnerIntegral hτ A g' x δy t)‖ := norm_add_le _ _
        _ ≤ ‖δy‖ + phiLBound n A L τ *
              ((L * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) * ‖δy‖) := by
            refine add_le_add (norm_trajAt_le hτ δy t) ?_
            refine ((matCLM _).le_opNorm _).trans ?_
            rw [norm_matCLM]
            exact mul_le_mul hΦ hI (norm_nonneg _) hphi0
        _ = β * ‖δy‖ := by dsimp [β]; ring
    calc ‖matCLM (matExp A (-t) * g' (trajAt hτ x t))
          (trajAt hτ δy t +
            matCLM (fundamentalMatrix hτ A g' x t)
              (variationalInnerIntegral hτ A g' x δy t))‖
        ≤ ‖matExp A (-t) * g' (trajAt hτ x t)‖ *
            ‖trajAt hτ δy t +
              matCLM (fundamentalMatrix hτ A g' x t)
                (variationalInnerIntegral hτ A g' x δy t)‖ := by
          rw [← norm_matCLM]; exact (matCLM _).le_opNorm _
      _ ≤ (M * Real.exp (ω * t) * L) * (β * ‖δy‖) :=
          mul_le_mul
            ((norm_mul_le _ _).trans (mul_le_mul hE hg (norm_nonneg _) (by positivity)))
            hbrace (norm_nonneg _) (by positivity)
      _ = (M * L * β * ‖δy‖) * Real.exp (ω * t) := by ring
  have hint_le : ‖∫ t in (0 : ℝ)..τ,
      matCLM (matExp A (-t) * g' (trajAt hτ x t))
        (trajAt hτ δy t +
          matCLM (fundamentalMatrix hτ A g' x t)
            (variationalInnerIntegral hτ A g' x δy t))‖ ≤
      (M * L * β * ‖δy‖) * ((Real.exp (ω * τ) - 1) / ω) := by
    calc ‖∫ t in (0 : ℝ)..τ,
          matCLM (matExp A (-t) * g' (trajAt hτ x t))
            (trajAt hτ δy t +
              matCLM (fundamentalMatrix hτ A g' x t)
                (variationalInnerIntegral hτ A g' x δy t))‖
        ≤ ∫ t in (0 : ℝ)..τ,
            ‖matCLM (matExp A (-t) * g' (trajAt hτ x t))
              (trajAt hτ δy t +
                matCLM (fundamentalMatrix hτ A g' x t)
                  (variationalInnerIntegral hτ A g' x δy t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hτ
      _ ≤ ∫ t in (0 : ℝ)..τ, (M * L * β * ‖δy‖) * Real.exp (ω * t) :=
          intervalIntegral.integral_mono_on hτ (hint_cont.norm.intervalIntegrable 0 τ)
            (hdom_cont.intervalIntegrable 0 τ) hpoint
      _ = (M * L * β * ‖δy‖) * ((Real.exp (ω * τ) - 1) / ω) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_const_local hω.ne' 0 τ,
            mul_zero, Real.exp_zero]
  rw [variationalConst_def]
  calc ‖matCLM ((variationalMatrix hτ A g' x)⁻¹ * (matExp A (-τ) - 1)⁻¹)
        (∫ t in (0 : ℝ)..τ,
          matCLM (matExp A (-t) * g' (trajAt hτ x t))
            (trajAt hτ δy t +
              matCLM (fundamentalMatrix hτ A g' x t)
                (variationalInnerIntegral hτ A g' x δy t)))‖
      ≤ ((1 / (1 - neumannThresholdS n A τ M L ω)) * resolventNormR A τ) *
          ((M * L * β * ‖δy‖) * ((Real.exp (ω * τ) - 1) / ω)) := by
        refine ((matCLM _).le_opNorm _).trans ?_
        rw [norm_matCLM]
        exact mul_le_mul hMat hint_le (norm_nonneg _)
          (mul_nonneg (div_nonneg zero_le_one h1S.le) (resolventNormR_nonneg A τ))
    _ = (L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) /
          ((1 - neumannThresholdS n A τ M L ω) * ω)) * β * ‖δy‖ := by
        field_simp [h1S.ne', hω.ne']

/-- **Lemma 3.3 (`\label{lemma_Pinv}`, pointwise norm bound)**: under $(A1)$, $(A2)$, and $(A5)$
($S < 1$), $\|[P'(x)]^{-1} \delta y\| \le \rho_1 \|\delta y\|$ for all $\delta y \in X$. -/
theorem norm_periodicDefectDerivInvCLM_apply_le {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) (δy : TrajSpace n τ) :
    ‖periodicDefectDerivInvCLM hτ A g' x δy‖ ≤ newtonBoundRho1 n A τ M L ω * ‖δy‖ := by
  have hM_det : (variationalMatrix hτ A g' x).det ≠ 0 :=
    det_variationalMatrix_ne_zero hτ hL hM hω A hA1 hexp hcont hbnd hS
  have h1 := norm_periodicDefectDerivInvCLM_le_of_norm_const hτ hL A hA1 hcont hM_det hbnd δy
  rw [← ContinuousLinearEquiv.coe_coe, periodicDefectDerivEquiv_symm_toCLM] at h1
  have h2 := norm_variationalConst_le hτ hL hM hω A hA1 hexp hcont hbnd hS δy
  calc ‖periodicDefectDerivInvCLM hτ A g' x δy‖
      ≤ phiLBound n A L τ *
          ((L * M * resolventNormR A τ * (Real.exp (ω * τ) - 1) /
              ((1 - neumannThresholdS n A τ M L ω) * ω)) *
            (1 + L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L)) *
            ‖δy‖) +
          (L * phiLBound n A L τ * (phiLBound n A L τ - Real.sqrt n) / (‖A‖ + L) + 1) * ‖δy‖ :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (phiLBound_nonneg n A L τ)) le_rfl)
    _ = newtonBoundRho1 n A τ M L ω * ‖δy‖ := by
        rw [newtonBoundRho1_def]; ring

/-- **Lemma 3.3 (`\label{lemma_Pinv}`, operator norm bound)**: under $(A1)$, $(A2)$, and $(A5)$
($S < 1$), $\|[P'(x)]^{-1}\| \le \rho_1$. -/
theorem norm_periodicDefectDerivInvCLM_le {n : ℕ} {τ M L ω : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hM : 1 ≤ M) (hω : 0 < ω)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA1 : HasNonresonantPeriod A τ)
    (hexp : ∀ t ∈ Set.Icc (-τ) τ, ‖matExp A t‖ ≤ M * Real.exp (ω * |t|))
    {g' : StateVec n → Matrix (Fin n) (Fin n) ℝ} {x : TrajSpace n τ}
    (hcont : Continuous (fun s ↦ g' (trajAt hτ x s)))
    (hbnd : ∀ s ∈ Set.Icc 0 τ, ‖g' (trajAt hτ x s)‖ ≤ L)
    (hS : neumannThresholdS n A τ M L ω < 1) :
    ‖periodicDefectDerivInvCLM hτ A g' x‖ ≤ newtonBoundRho1 n A τ M L ω :=
  ContinuousLinearMap.opNorm_le_bound _
    (by linarith [one_le_newtonBoundRho1 n A hτ hL hM hω hS])
    (norm_periodicDefectDerivInvCLM_apply_le hτ hL hM hω A hA1 hexp hcont hbnd hS)

end Papers.arxiv_2401_00310
