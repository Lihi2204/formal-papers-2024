module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Almani, Kundan Kumar, "Fixed stress
   splitting approach for contact problems in a porous medium", arXiv:2407.13459,
   https://arxiv.org/abs/2407.13459v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HDiv.NormalTrace
public import PaperLib.Analysis.Variational.Signorini

/-!
# Quasi-Static Biot Poroelasticity with Frictionless Signorini Contact

Formalization of Section 2 (`\label{sec:Varform}`, equations `(1)`–`(11)`) of Tameem Almani and
Kundan Kumar, *"Fixed stress splitting approach for contact problems in a porous medium"*
(`arXiv:2407.13459`):

1. **Fixed-stress stabilization constant and volumetric mean total stress**:
   `fixedStressBeta` ($\beta = \frac{1}{M \alpha^2} + \frac{c_f}{\alpha^2}\varphi_0 +
   \frac{1}{\lambda}$), positivity and contraction-factor bounds
   `contractionFactor_formula` and `contractionFactor_lt_one`, and volumetric mean total stress
   `volumetricTotalStress` ($\sigma_v^{n,k} = \sigma_v^{k-1} +
   \lambda \nabla \cdot \mathbf{u}_h^{n,k} - \alpha(p_h^{n,k} - p_h^{k-1})$) and consecutive
   stress difference `deltaVolumetricStress`.
2. **Continuous frictionless Signorini weak formulation**:
   `mechForcingFunctional` ($(\mathbf{f}_0, \mathbf{v})_\Omega +
   (\mathbf{f}_2, \mathbf{v})_{\Gamma_2}$), `continuous_signorini_contact_identity` (deriving
   $(\sigma_\nu, v_\nu - u_\nu)_{\Gamma_3} = (\sigma_\nu, v_\nu - g_a)_{\Gamma_3} \ge 0$ from
   Signorini complementarity), and `IsContinuousBiotSignoriniMechSol`.
3. **Coupled monolithic discrete Biot–Signorini system and uniqueness**:
   `IsDiscreteBiotSignoriniMechSol`, `IsDiscreteBiotFlowSol`,
   `IsMonolithicDiscreteBiotSignoriniSol`, and `eq_of_isMonolithicDiscreteBiotSignoriniSol`.

## Main declarations

* `Papers.arxiv_2407_13459.fixedStressBeta`
* `Papers.arxiv_2407_13459.contractionFactor_formula`
* `Papers.arxiv_2407_13459.contractionFactor_lt_one`
* `Papers.arxiv_2407_13459.volumetricTotalStress`
* `Papers.arxiv_2407_13459.deltaVolumetricStress`
* `Papers.arxiv_2407_13459.mechForcingFunctional`
* `Papers.arxiv_2407_13459.continuous_signorini_contact_identity`
* `Papers.arxiv_2407_13459.IsContinuousBiotSignoriniMechSol`
* `Papers.arxiv_2407_13459.IsDiscreteBiotSignoriniMechSol`
* `Papers.arxiv_2407_13459.IsDiscreteBiotFlowSol`
* `Papers.arxiv_2407_13459.IsMonolithicDiscreteBiotSignoriniSol`
* `Papers.arxiv_2407_13459.eq_of_isMonolithicDiscreteBiotSignoriniSol`
-/

public section

noncomputable section

namespace Papers.arxiv_2407_13459

open MeasureTheory Set TopologicalSpace TauCeti.PDE
open PaperLib.PDE PaperLib.VariationalInequality
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Fixed-Stress Constant and Volumetric Mean Total Stress -/

section ConstantsAndStress

/-- Fixed-stress splitting parameter
`β = 1 / (M * α^2) + (c_f / α^2) * φ_0 + 1 / λ` from Theorem 1
and Section 2.3 of `arXiv:2407.13459`. -/
@[expose] def fixedStressBeta (M c_f φ_0 α lam : ℝ) : ℝ :=
  1 / (M * α ^ 2) + (c_f / α ^ 2) * φ_0 + 1 / lam

/-- Definitional unfolding of `fixedStressBeta`. -/
theorem fixedStressBeta_def (M c_f φ_0 α lam : ℝ) :
    fixedStressBeta M c_f φ_0 α lam =
      1 / (M * α ^ 2) + (c_f / α ^ 2) * φ_0 + 1 / lam := rfl

/-- Strict positivity of `fixedStressBeta` under standard poroelastic parameter signs
`M > 0`, `c_f ≥ 0`, `φ_0 ≥ 0`, `α ≠ 0`, `λ > 0`. -/
theorem fixedStressBeta_pos {M c_f φ_0 α lam : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f)
    (hφ₀ : 0 ≤ φ_0) (hα : α ≠ 0) (hlam : 0 < lam) :
    0 < fixedStressBeta M c_f φ_0 α lam := by
  rw [fixedStressBeta_def]
  have h1 : 0 < 1 / (M * α ^ 2) := div_pos zero_lt_one (mul_pos hM (sq_pos_of_ne_zero hα))
  have h2 : 0 ≤ (c_f / α ^ 2) * φ_0 := mul_nonneg (div_nonneg hcf (sq_nonneg α)) hφ₀
  have h3 : 0 < 1 / lam := div_pos zero_lt_one hlam
  linarith

/-- Strict lower bound `1 / λ < β` on the fixed-stress parameter. -/
theorem one_div_lam_lt_fixedStressBeta {M c_f φ_0 α lam : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f)
    (hφ₀ : 0 ≤ φ_0) (hα : α ≠ 0) :
    1 / lam < fixedStressBeta M c_f φ_0 α lam := by
  rw [fixedStressBeta_def]
  have h1 : 0 < 1 / (M * α ^ 2) := div_pos zero_lt_one (mul_pos hM (sq_pos_of_ne_zero hα))
  have h2 : 0 ≤ (c_f / α ^ 2) * φ_0 := mul_nonneg (div_nonneg hcf (sq_nonneg α)) hφ₀
  linarith

/-- Product `λ * β` is strictly greater than `1`. -/
theorem one_lt_lam_mul_fixedStressBeta {M c_f φ_0 α lam : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f)
    (hφ₀ : 0 ≤ φ_0) (hα : α ≠ 0) (hlam : 0 < lam) :
    1 < lam * fixedStressBeta M c_f φ_0 α lam := by
  have hlt := one_div_lam_lt_fixedStressBeta (lam := lam) hM hcf hφ₀ hα
  have hmul := mul_lt_mul_of_pos_left hlt hlam
  rwa [mul_one_div_cancel hlam.ne'] at hmul

/-- Exact algebraic identity for the fixed-stress contraction factor (`arXiv:2407.13459`, p. 8):
`(1 / (λ * β))^2 = (M * α^2 / (λ + M * λ * c_f * φ_0 + M * α^2))^2`. -/
theorem contractionFactor_formula {M c_f φ_0 α lam : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f)
    (hφ₀ : 0 ≤ φ_0) (hα : α ≠ 0) (hlam : 0 < lam) :
    (1 / (lam * fixedStressBeta M c_f φ_0 α lam)) ^ 2 =
      (M * α ^ 2 / (lam + M * lam * c_f * φ_0 + M * α ^ 2)) ^ 2 := by
  congr 1
  rw [fixedStressBeta_def]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hden : lam + M * lam * c_f * φ_0 + M * α ^ 2 ≠ 0 := by positivity
  field_simp [hM.ne', hα2, hlam.ne', hden]

/-- The fixed-stress contraction factor `(1 / (λ * β))^2` lies strictly in `(0, 1)`. -/
theorem contractionFactor_lt_one {M c_f φ_0 α lam : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f)
    (hφ₀ : 0 ≤ φ_0) (hα : α ≠ 0) (hlam : 0 < lam) :
    0 < (1 / (lam * fixedStressBeta M c_f φ_0 α lam)) ^ 2 ∧
      (1 / (lam * fixedStressBeta M c_f φ_0 α lam)) ^ 2 < 1 := by
  have h1 : 1 < lam * fixedStressBeta M c_f φ_0 α lam :=
    one_lt_lam_mul_fixedStressBeta hM hcf hφ₀ hα hlam
  have hpos : 0 < 1 / (lam * fixedStressBeta M c_f φ_0 α lam) :=
    div_pos zero_lt_one (zero_lt_one.trans h1)
  have hlt1 : 1 / (lam * fixedStressBeta M c_f φ_0 α lam) < 1 :=
    (div_lt_one (zero_lt_one.trans h1)).mpr h1
  refine ⟨sq_pos_of_pos hpos, ?_⟩
  nlinarith

/-- Volumetric mean total stress at iterate `n` and time step `k`:
`σ_v^{n,k} = σ_v^{k-1} + λ ∇ · u_h^{n,k} - α (p_h^{n,k} - p_h^{k-1})`. -/
@[expose] def volumetricTotalStress {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (lam α : ℝ)
    (σ_prev p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : SobolevH1Vec Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  σ_prev + lam • sobolevDivL u - α • (p - p_prev)

/-- Definitional unfolding of `volumetricTotalStress`. -/
theorem volumetricTotalStress_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (lam α : ℝ)
    (σ_prev p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : SobolevH1Vec Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    volumetricTotalStress lam α σ_prev p_prev u p =
      σ_prev + lam • sobolevDivL u - α • (p - p_prev) := rfl

/-- Consecutive iteration increment of volumetric mean total stress:
`δσ_v = λ ∇ · δu - α δp`. -/
@[expose] def deltaVolumetricStress {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (lam α : ℝ)
    (δu : SobolevH1Vec Ω)
    (δp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  lam • sobolevDivL δu - α • δp

/-- Definitional unfolding of `deltaVolumetricStress`. -/
theorem deltaVolumetricStress_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (lam α : ℝ)
    (δu : SobolevH1Vec Ω)
    (δp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    deltaVolumetricStress lam α δu δp = lam • sobolevDivL δu - α • δp := rfl

/-- Difference of two consecutive volumetric mean total stresses equals `deltaVolumetricStress`. -/
theorem volumetricTotalStress_sub_eq_deltaVolumetricStress {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (lam α : ℝ)
    (σ_prev p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr u_next : SobolevH1Vec Ω)
    (p_curr p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    volumetricTotalStress lam α σ_prev p_prev u_next p_next -
        volumetricTotalStress lam α σ_prev p_prev u_curr p_curr =
      deltaVolumetricStress lam α (u_next - u_curr) (p_next - p_curr) := by
  rw [volumetricTotalStress_def, volumetricTotalStress_def, deltaVolumetricStress_def,
    map_sub, smul_sub, smul_sub, smul_sub, smul_sub]
  abel

end ConstantsAndStress

/-! ### Section 2: Continuous Frictionless Signorini Mechanics Formulation -/

section ContinuousWeakForm

/-- Continuous linear mechanical load functional
`ℓ_mech(v) = (f_0, v)_Ω + (f_2, v)_{Γ_2}` on `H¹_{Γ_1}(Ω; ℝ^d)` (`arXiv:2407.13459`, eq. `(9)`). -/
@[expose] def mechForcingFunctional {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : PiLp 2 fun _ : Fin d ↦
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂)) :
    StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁) :=
  ((innerSL ℝ f₀).comp (sobolevH1VecValueL.comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL)) +
    ((innerSL ℝ f₂).comp
      ((vecPartialBoundaryTraceL hd hΩ Γ₂).comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL))

/-- Evaluation of `mechForcingFunctional` on `v ∈ H¹_{Γ_1}(Ω; ℝ^d)`. -/
@[simp, grind =]
theorem mechForcingFunctional_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : PiLp 2 fun _ : Fin d ↦
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂))
    (v : MixedDirichletH1Vec hd hΩ Γ₁) :
    mechForcingFunctional hd hΩ Γ₁ Γ₂ f₀ f₂ v =
      ⟪f₀, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
        ⟪f₂, vecPartialBoundaryTraceL hd hΩ Γ₂ (v : SobolevH1Vec Ω)⟫_ℝ := rfl

/-- Derivation of the Signorini contact boundary inequality (`arXiv:2407.13459`, Section 2.1):
from `u_ν ≤ g_a`, `σ_ν ≤ 0`, and complementarity `σ_ν (u_ν - g_a) = 0` a.e. on `Γ_3`, every
admissible test displacement with `v_ν ≤ g_a` satisfies
`∫_{Γ_3} σ_ν (v_ν - u_ν) = ∫_{Γ_3} σ_ν (v_ν - g_a) ≥ 0`. -/
theorem continuous_signorini_contact_identity {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    {σ_ν u_ν v_ν g_a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ_nonpos : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), σ_ν x ≤ 0)
    (hcomp : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), σ_ν x * (u_ν x - g_a x) = 0)
    (hv_adm : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃), v_ν x ≤ g_a x) :
    (∫ x in Γ₃, σ_ν x * (v_ν x - u_ν x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      (∫ x in Γ₃, σ_ν x * (v_ν x - g_a x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    0 ≤ ∫ x in Γ₃, σ_ν x * (v_ν x - u_ν x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃
  have hae_eq : (fun x ↦ σ_ν x * (v_ν x - u_ν x)) =ᵐ[μΓ] fun x ↦ σ_ν x * (v_ν x - g_a x) := by
    filter_upwards [hcomp] with x hx
    calc σ_ν x * (v_ν x - u_ν x)
        = σ_ν x * (v_ν x - g_a x) - σ_ν x * (u_ν x - g_a x) := by ring
      _ = σ_ν x * (v_ν x - g_a x) := by rw [hx, sub_zero]
  have heq : (∫ x in Γ₃, σ_ν x * (v_ν x - u_ν x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in Γ₃, σ_ν x * (v_ν x - g_a x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    integral_congr_ae hae_eq
  have hnonneg_ae : 0 ≤ᵐ[μΓ] fun x ↦ σ_ν x * (v_ν x - g_a x) := by
    filter_upwards [hσ_nonpos, hv_adm] with x hσ hv
    exact mul_nonneg_of_nonpos_of_nonpos hσ (sub_nonpos.mpr hv)
  refine ⟨heq, heq.symm ▸ integral_nonneg_of_ae hnonneg_ae⟩

/-- Continuous weak variational inequality for frictionless Signorini mechanics coupled to pore
pressure `p` (`arXiv:2407.13459`, eq. `(9)`): find `u ∈ signoriniCone` such that
`ℓ_mech(v - u) ≤ a_elast(u, v - u) - α ⟪p, ∇ · (v - u)⟫` for all `v ∈ signoriniCone`. -/
def IsContinuousBiotSignoriniMechSol {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {Mν : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ Mν)
    (g_a : EuclideanSpace ℝ (Fin d) → ℝ) (G lam α : ℝ)
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  u ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a ∧
    ∀ v ∈ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a,
      ℓ_mech (v - u) ≤
        clampedElasticBilin hd hΩ Γ₁ G lam u (v - u) -
          α * ⟪p, sobolevDivL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ

end ContinuousWeakForm

/-! ### Section 3: Coupled Monolithic Discrete Biot–Signorini System -/

section MonolithicDiscrete

/-- Discrete mechanics variational inequality at time step `k` (`arXiv:2407.13459`, eq. `(10)`):
find `u_h^k ∈ V_h` such that for all `v_h ∈ V_h`,
`ℓ_mech(v_h - u_h^k) ≤ a_elast(u_h^k, v_h - u_h^k) - α ⟪p_h^k, ∇ · (v_h - u_h^k)⟫`. -/
@[expose] def IsDiscreteBiotSignoriniMechSol {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (G lam α : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  u_h ∈ V_h ∧ ∀ v_h ∈ V_h,
    ℓ_mech (v_h - u_h) ≤
      clampedElasticBilin hd hΩ Γ₁ G lam u_h (v_h - u_h) -
        α * ⟪p_h, sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_h : SobolevH1Vec Ω))⟫_ℝ

/-- Definitional unfolding of `IsDiscreteBiotSignoriniMechSol`. -/
theorem isDiscreteBiotSignoriniMechSol_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (G lam α : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : MixedDirichletH1Vec hd hΩ Γ₁) :
    IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p_h u_h =
      (u_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        ℓ_mech (v_h - u_h) ≤
          clampedElasticBilin hd hΩ Γ₁ G lam u_h (v_h - u_h) -
            α * ⟪p_h, sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_h : SobolevH1Vec Ω))⟫_ℝ) := rfl

/-- Discrete mixed flow system at time step `k` (`\label{eq:flowp_sr_fs_sr}` and
`\label{eq:flowf_sr_fs_sr}`): find `p_h^k ∈ Q_h` and `z_h^k ∈ Z_h` satisfying mass conservation
and mixed Darcy's law. -/
@[expose] def IsDiscreteBiotFlowSol {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α μ_f Δt : ℝ)
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_h : HDiv Ω)
    (u_h : MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  p_h ∈ Q_h ∧ z_h ∈ Z_h ∧
    (∀ θ_h ∈ Q_h,
      (1 / Δt) * ((1 / M + c_f * φ_0) * ⟪p_h - p_prev, θ_h⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z_h, θ_h⟫_ℝ =
        -(α / Δt) * ⟪sobolevDivL ((u_h : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), θ_h⟫_ℝ +
          ⟪q_h, θ_h⟫_ℝ) ∧
    (∀ r_h ∈ Z_h,
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z_h), HDiv.value r_h⟫_ℝ =
        ⟪p_h, HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ)

/-- Coupled monolithic backward-Euler discrete Biot–Signorini problem at time step `k`
(equations `(10)`–`(11)` of `arXiv:2407.13459`). -/
@[expose] def IsMonolithicDiscreteBiotSignoriniSol {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α G lam μ_f Δt : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_h : HDiv Ω)
    (u_h : MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p_h u_h ∧
    IsDiscreteBiotFlowSol hd hΩ Γ₁ hK M c_f φ_0 α μ_f Δt Q_h Z_h q_h gravGrad p_prev u_prev
      p_h z_h u_h

/-- Definitional unfolding of `IsDiscreteBiotFlowSol`. -/
theorem isDiscreteBiotFlowSol_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α μ_f Δt : ℝ)
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_h : HDiv Ω)
    (u_h : MixedDirichletH1Vec hd hΩ Γ₁) :
    IsDiscreteBiotFlowSol hd hΩ Γ₁ hK M c_f φ_0 α μ_f Δt Q_h Z_h q_h gravGrad p_prev u_prev
        p_h z_h u_h =
      (p_h ∈ Q_h ∧ z_h ∈ Z_h ∧
        (∀ θ_h ∈ Q_h,
          (1 / Δt) * ((1 / M + c_f * φ_0) * ⟪p_h - p_prev, θ_h⟫_ℝ) +
              (1 / μ_f) * ⟪HDiv.div z_h, θ_h⟫_ℝ =
            -(α / Δt) * ⟪sobolevDivL ((u_h : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), θ_h⟫_ℝ +
              ⟪q_h, θ_h⟫_ℝ) ∧
        (∀ r_h ∈ Z_h,
          ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z_h), HDiv.value r_h⟫_ℝ =
            ⟪p_h, HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ)) := rfl

/-- Definitional unfolding of `IsMonolithicDiscreteBiotSignoriniSol`. -/
theorem isMonolithicDiscreteBiotSignoriniSol_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α G lam μ_f Δt : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_h : HDiv Ω)
    (u_h : MixedDirichletH1Vec hd hΩ Γ₁) :
    IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
        V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev p_h z_h u_h =
      (IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p_h u_h ∧
        IsDiscreteBiotFlowSol hd hΩ Γ₁ hK M c_f φ_0 α μ_f Δt Q_h Z_h q_h gravGrad p_prev u_prev
          p_h z_h u_h) := rfl

private lemma monolithic_flow_diff_energy {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α μ_f Δt : ℝ}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hflow₁ : IsDiscreteBiotFlowSol hd hΩ Γ₁ hK M c_f φ_0 α μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₁ z₁ u₁)
    (hflow₂ : IsDiscreteBiotFlowSol hd hΩ Γ₁ hK M c_f φ_0 α μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₂ z₂ u₂) :
    let dp := p₁ - p₂
    let dz := z₁ - z₂
    let du := u₁ - u₂
    (1 / Δt) * ((1 / M + c_f * φ_0) * ⟪dp, dp⟫_ℝ) +
      (1 / μ_f) * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz), HDiv.value dz⟫_ℝ +
      (α / Δt) * ⟪sobolevDivL (du : SobolevH1Vec Ω), dp⟫_ℝ = 0 := by
  intro dp dz du
  rcases hflow₁ with ⟨hp₁_mem, hz₁_mem, hmass₁, hdarcy₁⟩
  rcases hflow₂ with ⟨hp₂_mem, hz₂_mem, hmass₂, hdarcy₂⟩
  have hdp_mem : dp ∈ Q_h := Q_h.sub_mem hp₁_mem hp₂_mem
  have hdz_mem : dz ∈ Z_h := Z_h.sub_mem hz₁_mem hz₂_mem
  have hm1 := hmass₁ dp hdp_mem
  have hm2 := hmass₂ dp hdp_mem
  have hd1 := hdarcy₁ dz hdz_mem
  have hd2 := hdarcy₂ dz hdz_mem
  have hlin1 : ⟪p₁ - p_prev, dp⟫_ℝ - ⟪p₂ - p_prev, dp⟫_ℝ = ⟪dp, dp⟫_ℝ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have hlin2 : ⟪HDiv.div z₁, dp⟫_ℝ - ⟪HDiv.div z₂, dp⟫_ℝ = ⟪HDiv.div dz, dp⟫_ℝ := by
    rw [← inner_sub_left, ← HDiv.div_sub]
  have hlin3 :
      ⟪sobolevDivL ((u₁ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), dp⟫_ℝ -
        ⟪sobolevDivL ((u₂ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), dp⟫_ℝ =
        ⟪sobolevDivL (du : SobolevH1Vec Ω), dp⟫_ℝ := by
    rw [← inner_sub_left, ← map_sub, Submodule.coe_sub, sub_sub_sub_cancel_right]
  have hd_lhs : ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z₁), HDiv.value dz⟫_ℝ -
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z₂), HDiv.value dz⟫_ℝ =
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz), HDiv.value dz⟫_ℝ := by
    rw [← inner_sub_left, ← map_sub, ← HDiv.value_sub]
  have hd_rhs : ⟪p₁, HDiv.div dz⟫_ℝ - ⟪p₂, HDiv.div dz⟫_ℝ = ⟪HDiv.div dz, dp⟫_ℝ := by
    rw [← inner_sub_left, real_inner_comm]
  have hdarcy_dz :
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz), HDiv.value dz⟫_ℝ =
        ⟪HDiv.div dz, dp⟫_ℝ := by
    linarith only [hd1, hd2, hd_lhs, hd_rhs]
  rw [hdarcy_dz, ← hlin1, ← hlin2, ← hlin3]
  linear_combination hm1 - hm2

private lemma monolithic_mech_diff_unscaled {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {G lam α : ℝ}
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hmech₁ : IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p₁ u₁)
    (hmech₂ : IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p₂ u₂) :
    clampedElasticBilin hd hΩ Γ₁ G lam (u₁ - u₂) (u₁ - u₂) -
      α * ⟪sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω), p₁ - p₂⟫_ℝ ≤
      0 := by
  let ℓ₁ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁) :=
    ℓ_mech + α • ((innerSL ℝ p₁).comp
      (sobolevDivL.comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL))
  let ℓ₂ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁) :=
    ℓ_mech + α • ((innerSL ℝ p₂).comp
      (sobolevDivL.comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL))
  have hvi₁ : IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam) V_h ℓ₁ u₁ := by
    refine isBilinVISolution_iff.mpr ⟨hmech₁.1, fun v hv ↦ ?_⟩
    have h := hmech₁.2 v hv
    simp only [ℓ₁, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_sub, smul_eq_mul]
    linarith only [h]
  have hvi₂ : IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam) V_h ℓ₂ u₂ := by
    refine isBilinVISolution_iff.mpr ⟨hmech₂.1, fun v hv ↦ ?_⟩
    have h := hmech₂.2 v hv
    simp only [ℓ₂, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_sub, smul_eq_mul]
    linarith only [h]
  have hdiff := bilin_sub_le_of_isBilinVISolution hvi₁ hvi₂
  simp only [ℓ₁, ℓ₂, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, smul_eq_mul] at hdiff
  have hp_inn :
      α * ⟪p₁, sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω)⟫_ℝ -
        α * ⟪p₂, sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω)⟫_ℝ =
        α *
          ⟪sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω), p₁ - p₂⟫_ℝ := by
    have h := congrArg (α * ·)
      ((inner_sub_left p₁ p₂
        (sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω))).symm.trans
        (real_inner_comm _ _))
    linarith only [h]
  linarith only [hdiff, hp_inn]

private lemma monolithic_mech_diff_energy {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {G lam α Δt : ℝ} (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hmech₁ : IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p₁ u₁)
    (hmech₂ : IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p₂ u₂) :
    (1 / Δt) * clampedElasticBilin hd hΩ Γ₁ G lam (u₁ - u₂) (u₁ - u₂) -
      (α / Δt) *
        ⟪sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω), p₁ - p₂⟫_ℝ ≤
      0 := by
  have hmech_du := monolithic_mech_diff_unscaled hd hΩ hmech₁ hmech₂
  have hmul :
      (1 / Δt) *
          (clampedElasticBilin hd hΩ Γ₁ G lam (u₁ - u₂) (u₁ - u₂) -
            α *
              ⟪sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω),
                p₁ - p₂⟫_ℝ) ≤
        0 :=
    (mul_le_mul_of_nonneg_left hmech_du (div_nonneg zero_le_one hΔt.le)).trans_eq (mul_zero _)
  have hcoeff :
      (1 / Δt) *
          (α *
            ⟪sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω),
              p₁ - p₂⟫_ℝ) =
        (α / Δt) *
          ⟪sobolevDivL ((u₁ - u₂ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω), p₁ - p₂⟫_ℝ := by
    ring
  linarith only [hmul, hcoeff]

private lemma monolithic_diff_energy_nonpos {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hsol₁ : IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
      V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev p₁ z₁ u₁)
    (hsol₂ : IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
      V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev p₂ z₂ u₂) :
    let dp := p₁ - p₂
    let dz := z₁ - z₂
    let du := u₁ - u₂
    (1 / Δt) * ((1 / M + c_f * φ_0) * ‖dp‖ ^ 2) +
      (1 / μ_f) * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz), HDiv.value dz⟫_ℝ +
      (1 / Δt) * clampedElasticBilin hd hΩ Γ₁ G lam du du ≤ 0 := by
  intro dp dz du
  have hflow := monolithic_flow_diff_energy hd hΩ hK hsol₁.2 hsol₂.2
  have hmech := monolithic_mech_diff_energy hd hΩ hΔt hsol₁.1 hsol₂.1
  dsimp only at hflow hmech
  rw [← real_inner_self_eq_norm_sq dp]
  linarith only [hflow, hmech]

/-- **Uniqueness of the monolithic discrete Biot–Signorini solution** `(p_h^k, z_h^k, u_h^k)`:
if `(p₁, z₁, u₁)` and `(p₂, z₂, u₂)` both solve the coupled monolithic discrete system `(10)`–`(11)`
with `M > 0`, `c_f ≥ 0`, `φ_0 ≥ 0`, `G > 0`, `λ > 0`, `μ_f > 0`, `Δt > 0`, then
`p₁ = p₂`, `z₁ = z₂`, and `u₁ = u₂`. -/
theorem eq_of_isMonolithicDiscreteBiotSignoriniSol {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hsol₁ : IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
      V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev p₁ z₁ u₁)
    (hsol₂ : IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
      V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev p₂ z₂ u₂) :
    p₁ = p₂ ∧ z₁ = z₂ ∧ u₁ = u₂ := by
  let dp := p₁ - p₂
  let dz := z₁ - z₂
  let du := u₁ - u₂
  have hcomb := monolithic_diff_energy_nonpos hd hΩ hK hΔt hsol₁ hsol₂
  dsimp only at hcomb
  have hcomp_pos : 0 < 1 / M + c_f * φ_0 := by
    linarith [div_pos zero_lt_one hM, mul_nonneg hcf hφ₀]
  have hp_term_nonneg : 0 ≤ (1 / Δt) * ((1 / M + c_f * φ_0) * ‖dp‖ ^ 2) :=
    mul_nonneg (div_nonneg zero_le_one hΔt.le) (mul_nonneg hcomp_pos.le (sq_nonneg _))
  have hz_low := kMax_inv_mul_norm_sq_le_inner_invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz)
  have hz_term_nonneg :
      0 ≤ (1 / μ_f) * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz), HDiv.value dz⟫_ℝ :=
    mul_nonneg (div_nonneg zero_le_one hμf.le)
      ((mul_nonneg (inv_nonneg.mpr hK.kMax_pos.le) (sq_nonneg _)).trans hz_low)
  have hbulk : 0 < 2 * G + (d : ℝ) * lam := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith [mul_pos hd_pos hlam]
  have hu_coer := (isotropicElasticBilin_strain_coercive (Ω := Ω) hG hbulk).2 (du : SobolevH1Vec Ω)
  have hu_term_nonneg : 0 ≤ (1 / Δt) * clampedElasticBilin hd hΩ Γ₁ G lam du du := by
    rw [clampedElasticBilin_apply]
    exact mul_nonneg (div_nonneg zero_le_one hΔt.le)
      ((mul_nonneg (le_min (by linarith) hbulk.le) (sq_nonneg _)).trans hu_coer)
  have hp_zero : dp = 0 := by
    have h0 : (1 / Δt) * ((1 / M + c_f * φ_0) * ‖dp‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hdt0 | h1
    · exact absurd hdt0 (div_ne_zero one_ne_zero hΔt.ne')
    · rcases mul_eq_zero.mp h1 with hc0 | hnorm0
      · exact absurd hc0 hcomp_pos.ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hz_zero : dz = 0 := by
    have h0 :
        (1 / μ_f) * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value dz), HDiv.value dz⟫_ℝ = 0 := by
      linarith
    rcases mul_eq_zero.mp h0 with hμ0 | hinner0
    · exact absurd hμ0 (div_ne_zero one_ne_zero hμf.ne')
    · have hsq0 : kMax⁻¹ * ‖HDiv.value dz‖ ^ 2 = 0 :=
        le_antisymm (hz_low.trans_eq hinner0)
          (mul_nonneg (inv_nonneg.mpr hK.kMax_pos.le) (sq_nonneg _))
      rcases mul_eq_zero.mp hsq0 with hk0 | hval0
      · exact absurd hk0 (inv_ne_zero hK.kMax_pos.ne')
      · exact HDiv.ext_value
          ((norm_eq_zero.mp (sq_eq_zero_iff.mp hval0)).trans HDiv.value_zero.symm)
  have hu_zero : du = 0 := by
    have h0 : (1 / Δt) * clampedElasticBilin hd hΩ Γ₁ G lam du du = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hdt0 | hbil0
    · exact absurd hdt0 (div_ne_zero one_ne_zero hΔt.ne')
    · rw [clampedElasticBilin_apply] at hbil0
      have hmin_pos := (isotropicElasticBilin_strain_coercive (Ω := Ω) hG hbulk).1
      have hstrain0 :
          min (2 * G) (2 * G + (d : ℝ) * lam) * ‖sobolevSymmStrainL (du : SobolevH1Vec Ω)‖ ^ 2 =
            0 :=
        le_antisymm (hu_coer.trans_eq hbil0) (mul_nonneg hmin_pos.le (sq_nonneg _))
      rcases mul_eq_zero.mp hstrain0 with hm0 | hs0
      · exact absurd hm0 hmin_pos.ne'
      · obtain ⟨cK, hcK, hkorn⟩ :=
          korn_first_clamped_inequality hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
        have hku : cK * ‖du‖ ^ 2 = 0 :=
          le_antisymm ((hkorn du).trans_eq hs0) (mul_nonneg hcK.le (sq_nonneg _))
        rcases mul_eq_zero.mp hku with hc0 | hnorm0
        · exact absurd hc0 hcK.ne'
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact ⟨sub_eq_zero.mp hp_zero, sub_eq_zero.mp hz_zero, sub_eq_zero.mp hu_zero⟩

end MonolithicDiscrete

end Papers.arxiv_2407_13459

end
