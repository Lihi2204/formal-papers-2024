module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00719.DissipativeFluids

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $O(1,3)$-Covariant Pure-Radiation Fluid Tensors in $1+3$ Dimensions

Constructs the Minkowski metric, subsonic future timelike Godunov cone, pure-radiation
thermodynamics, ideal Euler stress-energy tensor $T_0^{\alpha\beta}$, and $O(1,3)$-Lorentz-covariant
rank-4 dissipative constitutive tensor $\mathcal{B}^{\gamma\delta}_{\alpha\beta}(u)$ defining
`relativisticPureRadiationFluid : FirstOrderDissipativeSystem 3 4`.

## Main declarations

- `minkowskiEta`, `IsLorentzMatrix`, `pureRadiationDomain`, `isOpen_pureRadiationDomain`,
  `godunovLorentzSq`, `radiationTemp`, `radiationEnergyDensity`, `radiationPressure`,
  `radiationFourVelocity`, `minkowski_norm_radiationFourVelocity`,
  `spatial_sq_radiationFourVelocity_lt`, `pureRadiationEulerTensor`,
  `isSymm_pureRadiationEulerTensor`, `trace_pureRadiationEulerTensor_eq_zero`,
  `pureRadiationCovariantEulerFlux`.
- `minkowskiLower`, `covariantProjPar`, `covariantProjPerp`, `covariantSpatialProj`,
  `covariantWaveTensor`, `covariantShearTensor`, `pureRadiationDissipativeTensor`,
  `lorentzCovariant_pureRadiationEulerTensor`,
  `lorentzCovariant_pureRadiationCovariantEulerFlux`,
  `lorentzCovariant_pureRadiationDissipativeTensor`.
- `relativisticPureRadiationFluid`, `relativisticPureRadiationFluid_Udom`.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`): Corollary 1 (`main.tex:441-444`), covariant pure-radiation
  constitutive setup (`[FT14, FT17, FT18, BDN18, BDN19, FS24]`).
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial

/-! ### Minkowski Metric, Godunov Cone, and Pure-Radiation Thermodynamics -/

/-- Minkowski metric $\eta = \mathrm{diag}(-1, 1, 1, 1)$ on $\mathbb{R}^{1+3}$. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

lemma minkowskiEta_def : minkowskiEta = Matrix.diagonal ![-1, 1, 1, 1] := by rfl

@[simp] lemma minkowskiEta_apply_eq (α : Fin 4) :
    minkowskiEta α α = (![-1, 1, 1, 1] : Fin 4 → ℝ) α := by simp [minkowskiEta]

lemma minkowskiEta_apply_ne {α β : Fin 4} (h : α ≠ β) : minkowskiEta α β = 0 := by
  simp [minkowskiEta, h]

lemma minkowskiEta_isSymm : minkowskiEta.IsSymm := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [minkowskiEta]

private lemma minkowskiEta_mul_self : minkowskiEta * minkowskiEta = 1 := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [minkowskiEta]

/-- Open subsonic future timelike cone in Godunov state space $\mathbb{R}^4$:
$\psi^0 > 0$ and $(\psi^1)^2 + (\psi^2)^2 + (\psi^3)^2 < \tfrac{1}{4} (\psi^0)^2$. -/
def pureRadiationDomain : Set (Fin 4 → ℝ) :=
  {ψ | 0 < ψ 0 ∧ ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < (1 / 4 : ℝ) * ψ 0 ^ 2}

lemma mem_pureRadiationDomain_iff {ψ : Fin 4 → ℝ} :
    ψ ∈ pureRadiationDomain ↔ 0 < ψ 0 ∧ ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < (1 / 4 : ℝ) * ψ 0 ^ 2 :=
  Iff.rfl

/-- Openness of the subsonic future timelike Godunov cone `pureRadiationDomain`. -/
lemma isOpen_pureRadiationDomain : IsOpen pureRadiationDomain :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2) |>.add
      ((continuous_apply 3).pow 2)) (continuous_const.mul ((continuous_apply 0).pow 2)))

/-- Positive Lorentz invariant $(\psi^0)^2 - ((\psi^1)^2 + (\psi^2)^2 + (\psi^3)^2)$ of $\psi$. -/
def godunovLorentzSq (ψ : Fin 4 → ℝ) : ℝ := ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2)

@[simp] lemma godunovLorentzSq_apply (ψ : Fin 4 → ℝ) :
    godunovLorentzSq ψ = ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) := by rfl

/-- Strict positivity of `godunovLorentzSq` on `pureRadiationDomain`. -/
lemma godunovLorentzSq_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    0 < godunovLorentzSq ψ := by
  rcases hψ with ⟨h0, hsp⟩; have := sq_pos_of_pos h0; rw [godunovLorentzSq_apply]; linarith

/-- Temperature $\theta(\psi) = ((\psi^0)^2 - |\boldsymbol{\psi}|^2)^{-1/2}$ of the pure-radiation
fluid. -/
noncomputable def radiationTemp (ψ : Fin 4 → ℝ) : ℝ := (Real.sqrt (godunovLorentzSq ψ))⁻¹

@[simp] lemma radiationTemp_apply (ψ : Fin 4 → ℝ) :
    radiationTemp ψ = (Real.sqrt (godunovLorentzSq ψ))⁻¹ := by rfl

/-- Strict positivity of the fluid temperature `radiationTemp` on `pureRadiationDomain`. -/
lemma radiationTemp_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) : 0 < radiationTemp ψ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (godunovLorentzSq_pos hψ))

lemma radiationTemp_sq_mul_godunovLorentzSq {ψ : Fin 4 → ℝ}
    (hψ : ψ ∈ pureRadiationDomain) : radiationTemp ψ ^ 2 * godunovLorentzSq ψ = 1 := by
  have hg := godunovLorentzSq_pos hψ
  rw [radiationTemp_apply, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']

/-- Stefan-Boltzmann energy density $\rho(\psi) = \theta(\psi)^4$ of a pure-radiation fluid. -/
noncomputable def radiationEnergyDensity (ψ : Fin 4 → ℝ) : ℝ := radiationTemp ψ ^ 4
@[simp] lemma radiationEnergyDensity_apply (ψ : Fin 4 → ℝ) :
    radiationEnergyDensity ψ = radiationTemp ψ ^ 4 := by rfl

/-- Relativistic pure-radiation pressure $p(\psi) = \tfrac{1}{3} \rho(\psi)$. -/
noncomputable def radiationPressure (ψ : Fin 4 → ℝ) : ℝ := (1 / 3 : ℝ) * radiationEnergyDensity ψ
@[simp] lemma radiationPressure_apply (ψ : Fin 4 → ℝ) :
    radiationPressure ψ = (1 / 3 : ℝ) * radiationEnergyDensity ψ := by rfl

/-- Fluid four-velocity $u^\alpha(\psi) = \theta(\psi) \psi^\alpha$. -/
noncomputable def radiationFourVelocity (ψ : Fin 4 → ℝ) (α : Fin 4) : ℝ := radiationTemp ψ * ψ α
@[simp] lemma radiationFourVelocity_apply (ψ : Fin 4 → ℝ) (α : Fin 4) :
    radiationFourVelocity ψ α = radiationTemp ψ * ψ α := by rfl

/-- Minkowski unit-timelike normalization $\eta_{\alpha\beta} u^\alpha u^\beta = -1$ of
`radiationFourVelocity` on `pureRadiationDomain`. -/
theorem minkowski_norm_radiationFourVelocity {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    -(radiationFourVelocity ψ 0) ^ 2 + (radiationFourVelocity ψ 1) ^ 2 +
      (radiationFourVelocity ψ 2) ^ 2 + (radiationFourVelocity ψ 3) ^ 2 = -1 := by
  have hnorm := radiationTemp_sq_mul_godunovLorentzSq hψ
  simp only [radiationFourVelocity_apply]; rw [godunovLorentzSq_apply] at hnorm
  linarith [show -(radiationTemp ψ * ψ 0) ^ 2 + (radiationTemp ψ * ψ 1) ^ 2 +
      (radiationTemp ψ * ψ 2) ^ 2 + (radiationTemp ψ * ψ 3) ^ 2 =
      -(radiationTemp ψ ^ 2 * (ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2))) by ring]

/-- Subsonic spatial velocity bound $(u^1)^2 + (u^2)^2 + (u^3)^2 < \tfrac{1}{3}$ on
`pureRadiationDomain`. -/
theorem spatial_sq_radiationFourVelocity_lt {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    (radiationFourVelocity ψ 1) ^ 2 + (radiationFourVelocity ψ 2) ^ 2 +
      (radiationFourVelocity ψ 3) ^ 2 < 1 / 3 := by
  have hnorm := radiationTemp_sq_mul_godunovLorentzSq hψ
  have hθ2 : 0 < radiationTemp ψ ^ 2 := sq_pos_of_pos (radiationTemp_pos hψ)
  rcases hψ with ⟨h0, hsp⟩
  have hmul := mul_lt_mul_of_pos_left (show 3 * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) <
      godunovLorentzSq ψ by have := sq_pos_of_pos h0; rw [godunovLorentzSq_apply]; linarith) hθ2
  rw [hnorm] at hmul; simp only [radiationFourVelocity_apply]
  linarith [show (radiationTemp ψ * ψ 1) ^ 2 + (radiationTemp ψ * ψ 2) ^ 2 +
      (radiationTemp ψ * ψ 3) ^ 2 = radiationTemp ψ ^ 2 * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) by ring]

/-! ### Ideal Pure-Radiation Euler Stress-Energy Tensor -/

/-- Ideal pure-radiation Euler stress-energy tensor
$T_0^{\alpha\beta}(\psi) = \tfrac{1}{3}\rho(\psi)(4 u^\alpha u^\beta + \eta^{\alpha\beta})$. -/
noncomputable def pureRadiationEulerTensor (ψ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β ↦ (1 / 3 : ℝ) * radiationEnergyDensity ψ *
    (4 * radiationFourVelocity ψ α * radiationFourVelocity ψ β + minkowskiEta α β)

@[simp] lemma pureRadiationEulerTensor_apply (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    pureRadiationEulerTensor ψ α β = (1 / 3 : ℝ) * radiationEnergyDensity ψ *
      (4 * radiationFourVelocity ψ α * radiationFourVelocity ψ β + minkowskiEta α β) := by rfl

/-- Relativistic enthalpy decomposition $T_0^{\alpha\beta} = (\rho + p) u^\alpha u^\beta +
p \eta^{\alpha\beta}$ with $p = \tfrac{1}{3}\rho$. -/
lemma pureRadiationEulerTensor_eq_enthalpy (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    pureRadiationEulerTensor ψ α β =
      (radiationEnergyDensity ψ + radiationPressure ψ) *
        radiationFourVelocity ψ α * radiationFourVelocity ψ β +
      radiationPressure ψ * minkowskiEta α β := by
  simp only [pureRadiationEulerTensor_apply, radiationPressure_apply]; ring

/-- Symmetry $(T_0)^{\alpha\beta} = (T_0)^{\beta\alpha}$ of `pureRadiationEulerTensor`. -/
theorem isSymm_pureRadiationEulerTensor (ψ : Fin 4 → ℝ) : (pureRadiationEulerTensor ψ).IsSymm := by
  ext α β; simp only [Matrix.transpose_apply, pureRadiationEulerTensor_apply]
  by_cases h : α = β
  · subst h; rfl
  · rw [minkowskiEta_apply_ne (Ne.symm h), minkowskiEta_apply_ne h]; ring

/-- Conformal tracelessness $\eta_{\alpha\beta} T_0^{\alpha\beta}(\psi) = 0$ on
`pureRadiationDomain`. -/
theorem trace_pureRadiationEulerTensor_eq_zero {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    ∑ α : Fin 4, ∑ β : Fin 4, minkowskiEta α β * pureRadiationEulerTensor ψ α β = 0 := by
  have hnorm := minkowski_norm_radiationFourVelocity hψ
  set u := radiationFourVelocity ψ
  simp only [minkowskiEta_def, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_four, Fin.isValue, pureRadiationEulerTensor_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have halg : -1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 0 * u 0 + -1)) +
      1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 1 * u 1 + 1)) +
      1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 2 * u 2 + 1)) +
      1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 3 * u 3 + 1)) =
      (4 / 3 : ℝ) * radiationEnergyDensity ψ *
        ((-u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) + 1) := by ring
  rw [halg, hnorm]; ring

/-! ### $O(1,3)$ Lorentz Covariance and Rank-4 Dissipative Constitutive Tensor -/

/-- Matrix predicate $\Lambda^T \eta \Lambda = \eta$ for a Minkowski Lorentz transformation
$\Lambda \in O(1,3)$. -/
def IsLorentzMatrix (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * minkowskiEta * Λ = minkowskiEta

lemma isLorentzMatrix_iff {Λ : Matrix (Fin 4) (Fin 4) ℝ} :
    IsLorentzMatrix Λ ↔ Λᵀ * minkowskiEta * Λ = minkowskiEta := Iff.rfl

lemma IsLorentzMatrix.mul_inv_right {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) :
    Λ * (minkowskiEta * Λᵀ * minkowskiEta) = 1 := by
  have hleft : (minkowskiEta * Λᵀ * minkowskiEta) * Λ = 1 := by
    calc (minkowskiEta * Λᵀ * minkowskiEta) * Λ
        = minkowskiEta * (Λᵀ * minkowskiEta * Λ) := by simp only [Matrix.mul_assoc]
      _ = minkowskiEta * minkowskiEta := by rw [hΛ]
      _ = 1 := minkowskiEta_mul_self
  exact mul_eq_one_comm.mp hleft

lemma IsLorentzMatrix.mul_eta_mul_transpose {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) :
    Λ * minkowskiEta * Λᵀ = minkowskiEta := by
  calc Λ * minkowskiEta * Λᵀ
      = Λ * (minkowskiEta * Λᵀ * minkowskiEta) * minkowskiEta := by
          simp only [Matrix.mul_assoc, minkowskiEta_mul_self, Matrix.mul_one]
    _ = minkowskiEta := by rw [hΛ.mul_inv_right, Matrix.one_mul]

lemma IsLorentzMatrix.det_sq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    Λ.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det hΛ
  have heta : minkowskiEta.det = -1 := by
    rw [minkowskiEta_def, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, heta] at hdet
  nlinarith

lemma IsLorentzMatrix.mulVec_injective {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) :
    Function.Injective Λ.mulVec := by
  intro x y hxy
  have h := congrArg (minkowskiEta * Λᵀ * minkowskiEta).mulVec hxy
  simpa [Matrix.mulVec_mulVec, mul_eq_one_comm.mpr hΛ.mul_inv_right] using h

lemma IsLorentzMatrix.transpose_mulVec_injective {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) :
    Function.Injective Λᵀ.mulVec := by
  intro x y hxy
  have h := congrArg (minkowskiEta * Λ * minkowskiEta).mulVec hxy
  have hleft : (minkowskiEta * Λ * minkowskiEta) * Λᵀ = 1 := by
    calc (minkowskiEta * Λ * minkowskiEta) * Λᵀ
        = minkowskiEta * (Λ * minkowskiEta * Λᵀ) := by simp only [Matrix.mul_assoc]
      _ = minkowskiEta * minkowskiEta := by rw [hΛ.mul_eta_mul_transpose]
      _ = 1 := minkowskiEta_mul_self
  simpa [Matrix.mulVec_mulVec, hleft] using h

/-- Metric-lowered covariant four-velocity $u_\alpha = \eta_{\alpha\beta} u^\beta$. -/
def minkowskiLower (u : Fin 4 → ℝ) : Fin 4 → ℝ := minkowskiEta.mulVec u

@[simp] lemma minkowskiLower_apply (u : Fin 4 → ℝ) (α : Fin 4) :
    minkowskiLower u α = minkowskiEta α α * u α := by
  simp [minkowskiLower, minkowskiEta_def, Matrix.mulVec_diagonal]

/-- Covariant longitudinal rank-1 symmetric form
$(M_\parallel(u))_{\alpha\beta} = u_\alpha u_\beta$. -/
def covariantProjPar (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β ↦ minkowskiLower u α * minkowskiLower u β

@[simp] lemma covariantProjPar_apply (u : Fin 4 → ℝ) (α β : Fin 4) :
    covariantProjPar u α β = minkowskiLower u α * minkowskiLower u β := by rfl

/-- Covariant rest-frame spatial symmetric form $(M_\perp(u))_{\alpha\beta} =
\eta_{\alpha\beta} + u_\alpha u_\beta$. -/
def covariantProjPerp (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  minkowskiEta + covariantProjPar u

@[simp] lemma covariantProjPerp_apply (u : Fin 4 → ℝ) (α β : Fin 4) :
    covariantProjPerp u α β = minkowskiEta α β + minkowskiLower u α * minkowskiLower u β := by rfl

/-- Covariant mixed spatial projection $(\Pi_\perp)_\alpha{}^\gamma(u) =
\delta_\alpha^\gamma + u_\alpha u^\gamma$. -/
def covariantSpatialProj (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + Matrix.of fun α γ ↦ minkowskiLower u α * u γ

@[simp] lemma covariantSpatialProj_apply (u : Fin 4 → ℝ) (α γ : Fin 4) :
    covariantSpatialProj u α γ = (if α = γ then (1 : ℝ) else 0) + minkowskiLower u α * u γ := by
  simp [covariantSpatialProj, Matrix.one_apply]

/-- Covariant spacetime wave tensor $G^{\gamma\delta}(u; s) =
-(1 - s) u^\gamma u^\delta + s \eta^{\gamma\delta}$ with rest-frame squared speed $s$. -/
def covariantWaveTensor (u : Fin 4 → ℝ) (s : ℝ) (γ δ : Fin 4) : ℝ :=
  -(1 - s) * u γ * u δ + s * minkowskiEta γ δ

@[simp] lemma covariantWaveTensor_apply (u : Fin 4 → ℝ) (s : ℝ) (γ δ : Fin 4) :
    covariantWaveTensor u s γ δ = -(1 - s) * u γ * u δ + s * minkowskiEta γ δ := by rfl

/-- Covariant cross-index symmetric viscosity 4-tensor
$S^{\gamma\delta}_{\alpha\beta}(u) = \tfrac{1}{2}(\Pi_\alpha{}^\gamma \Pi_\beta{}^\delta +
\Pi_\alpha{}^\delta \Pi_\beta{}^\gamma)$. -/
noncomputable def covariantShearTensor (u : Fin 4 → ℝ) (γ δ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    (covariantSpatialProj u α γ * covariantSpatialProj u β δ +
      covariantSpatialProj u α δ * covariantSpatialProj u β γ)

@[simp] lemma covariantShearTensor_apply (u : Fin 4 → ℝ) (γ δ α β : Fin 4) :
    covariantShearTensor u γ δ α β =
      (1 / 2 : ℝ) *
        (covariantSpatialProj u α γ * covariantSpatialProj u β δ +
          covariantSpatialProj u α δ * covariantSpatialProj u β γ) := by rfl

/-- Lorentz-covariant rank-4 pure-radiation dissipative constitutive tensor
$\mathcal{B}^{\gamma\delta}_{\alpha\beta}(u)$ combining the acoustic ($c_s^2 = 1/3$),
repeated transverse shear ($c_{\mathrm{sh}}^2 = 1/2$, $\nu = 2$), and luminal longitudinal
($c^2 = 1$, $\nu = 1$) causal cones. -/
noncomputable def pureRadiationDissipativeTensor (u : Fin 4 → ℝ) (γ δ α β : Fin 4) : ℝ :=
  covariantWaveTensor u (1 / 3) γ δ * covariantProjPar u α β +
    covariantWaveTensor u (1 / 2) γ δ * covariantProjPerp u α β +
    (1 / 2 : ℝ) * covariantShearTensor u γ δ α β

@[simp] lemma pureRadiationDissipativeTensor_apply (u : Fin 4 → ℝ) (γ δ α β : Fin 4) :
    pureRadiationDissipativeTensor u γ δ α β =
      covariantWaveTensor u (1 / 3) γ δ * covariantProjPar u α β +
        covariantWaveTensor u (1 / 2) γ δ * covariantProjPerp u α β +
        (1 / 2 : ℝ) * covariantShearTensor u γ δ α β := by rfl

/-- Covariant ideal pure-radiation Euler flux $\eta_{\alpha\mu} T_0^{\mu\gamma}(\psi)$, placing
the field index $\alpha$ in the covariant position matching
`pureRadiationDissipativeTensor`. -/
noncomputable def pureRadiationCovariantEulerFlux (ψ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  minkowskiEta * pureRadiationEulerTensor ψ

lemma pureRadiationCovariantEulerFlux_apply (ψ : Fin 4 → ℝ) (α γ : Fin 4) :
    pureRadiationCovariantEulerFlux ψ α γ =
      minkowskiEta α α * pureRadiationEulerTensor ψ α γ := by
  simp [pureRadiationCovariantEulerFlux, minkowskiEta_def]

private lemma godunovLorentzSq_lorentz_invariant {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (ψ : Fin 4 → ℝ) :
    godunovLorentzSq (Λ.mulVec ψ) = godunovLorentzSq ψ := by
  have hquad : ∀ v : Fin 4 → ℝ,
      dotProduct v (minkowskiEta.mulVec v) = -godunovLorentzSq v := by
    intro v
    simp only [dotProduct, minkowskiEta_def, Matrix.mulVec_diagonal, godunovLorentzSq_apply,
      Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hmv : dotProduct (Λ.mulVec ψ) (minkowskiEta.mulVec (Λ.mulVec ψ)) =
      dotProduct ψ (minkowskiEta.mulVec ψ) := by
    calc dotProduct (Λ.mulVec ψ) (minkowskiEta.mulVec (Λ.mulVec ψ))
        = dotProduct ψ (Λᵀ.mulVec (minkowskiEta.mulVec (Λ.mulVec ψ))) := by
            nth_rw 1 [← Matrix.vecMul_transpose]
            rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct ψ ((Λᵀ * minkowskiEta * Λ).mulVec ψ) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct ψ (minkowskiEta.mulVec ψ) := by rw [hΛ]
  linarith [hquad (Λ.mulVec ψ), hquad ψ]

/-- Exact $O(1,3)$ Lorentz covariance of `pureRadiationEulerTensor`:
$T_0(\Lambda \psi) = \Lambda T_0(\psi) \Lambda^T$. -/
theorem lorentzCovariant_pureRadiationEulerTensor {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (ψ : Fin 4 → ℝ) :
    pureRadiationEulerTensor (Λ.mulVec ψ) = Λ * pureRadiationEulerTensor ψ * Λᵀ := by
  have hg : godunovLorentzSq (Λ.mulVec ψ) = godunovLorentzSq ψ :=
    godunovLorentzSq_lorentz_invariant hΛ ψ
  have hθ : radiationTemp (Λ.mulVec ψ) = radiationTemp ψ := by
    simp only [radiationTemp_apply, hg]
  have hρ : radiationEnergyDensity (Λ.mulVec ψ) = radiationEnergyDensity ψ := by
    simp only [radiationEnergyDensity_apply, hθ]
  have hu : radiationFourVelocity (Λ.mulVec ψ) = Λ.mulVec (radiationFourVelocity ψ) := by
    ext α
    simp only [radiationFourVelocity_apply, hθ, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  have heta := hΛ.mul_eta_mul_transpose
  ext α β
  simp only [pureRadiationEulerTensor_apply, hρ, hu, Matrix.mul_apply, Fin.sum_univ_four]
  have heta_ab := congrFun (congrFun heta α) β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at heta_ab
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
  linear_combination -(1 / 3 : ℝ) * radiationEnergyDensity ψ * heta_ab

/-- Exact $O(1,3)$ Lorentz covariance of `pureRadiationCovariantEulerFlux`:
$\Lambda^T F_{\mathrm{cov}}(\Lambda \psi) = F_{\mathrm{cov}}(\psi) \Lambda^T$. -/
theorem lorentzCovariant_pureRadiationCovariantEulerFlux {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (ψ : Fin 4 → ℝ) :
    Λᵀ * pureRadiationCovariantEulerFlux (Λ.mulVec ψ) =
      pureRadiationCovariantEulerFlux ψ * Λᵀ := by
  calc Λᵀ * pureRadiationCovariantEulerFlux (Λ.mulVec ψ)
      = Λᵀ * (minkowskiEta * (Λ * pureRadiationEulerTensor ψ * Λᵀ)) := by
          rw [pureRadiationCovariantEulerFlux, lorentzCovariant_pureRadiationEulerTensor hΛ ψ]
    _ = (Λᵀ * minkowskiEta * Λ) * pureRadiationEulerTensor ψ * Λᵀ := by
          simp only [Matrix.mul_assoc]
    _ = pureRadiationCovariantEulerFlux ψ * Λᵀ := by
          rw [hΛ]; rfl

private lemma minkowskiLower_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ)
    (u : Fin 4 → ℝ) (α' : Fin 4) :
    ∑ α : Fin 4, Λ α α' * minkowskiLower (Λ.mulVec u) α = minkowskiLower u α' := by
  have h : Λᵀ.mulVec (minkowskiLower (Λ.mulVec u)) = minkowskiLower u := by
    calc Λᵀ.mulVec (minkowskiLower (Λ.mulVec u))
        = (Λᵀ * minkowskiEta * Λ).mulVec u := by
            simp only [minkowskiLower, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = minkowskiLower u := by rw [hΛ]; rfl
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun h α'

/-- Exact $O(1,3)$ rank-4 Lorentz covariance of `pureRadiationDissipativeTensor`:
$$
  \sum_{\alpha,\beta} \Lambda^\alpha{}_{\alpha'} \Lambda^\beta{}_{\beta'}
    \mathcal{B}^{\gamma\delta}_{\alpha\beta}(\Lambda u)
  = \sum_{\gamma_0,\delta_0} \Lambda^\gamma{}_{\gamma_0} \Lambda^\delta{}_{\delta_0}
      \mathcal{B}^{\gamma_0\delta_0}_{\alpha'\beta'}(u).
$$ -/
theorem lorentzCovariant_pureRadiationDissipativeTensor {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (u : Fin 4 → ℝ) (γ δ α' β' : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
        pureRadiationDissipativeTensor (Λ.mulVec u) γ δ α β =
      ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
        pureRadiationDissipativeTensor u γ₀ δ₀ α' β' := by
  have hlow := minkowskiLower_lorentz hΛ u
  have heta := hΛ.mul_eta_mul_transpose
  have hwave (s : ℝ) (γ' δ' : Fin 4) :
      covariantWaveTensor (Λ.mulVec u) s γ' δ' =
        ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ' γ₀ * Λ δ' δ₀ * covariantWaveTensor u s γ₀ δ₀ := by
    have heta_gd := congrFun (congrFun heta γ') δ'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at heta_gd
    simp only [covariantWaveTensor, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination -s * heta_gd
  have hpar :
      ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * covariantProjPar (Λ.mulVec u) α β =
        covariantProjPar u α' β' := by
    calc ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
            (minkowskiLower (Λ.mulVec u) α * minkowskiLower (Λ.mulVec u) β)
        = (∑ α : Fin 4, Λ α α' * minkowskiLower (Λ.mulVec u) α) *
            (∑ β : Fin 4, Λ β β' * minkowskiLower (Λ.mulVec u) β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = covariantProjPar u α' β' := by rw [hlow α', hlow β']; rfl
  have hperp :
      ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * covariantProjPerp (Λ.mulVec u) α β =
        covariantProjPerp u α' β' := by
    have heta_ab := congrFun (congrFun hΛ α') β'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at heta_ab
    have hsum_eta :
        ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * minkowskiEta α β = minkowskiEta α' β' := by
      calc ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * minkowskiEta α β
          = ∑ x : Fin 4, (∑ y : Fin 4, Λ y α' * minkowskiEta y x) * Λ x β' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ ↦ by ring
        _ = minkowskiEta α' β' := by simpa [Fin.sum_univ_four] using heta_ab
    calc ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
            (minkowskiEta α β + covariantProjPar (Λ.mulVec u) α β)
        = (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * minkowskiEta α β) +
            (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
              covariantProjPar (Λ.mulVec u) α β) := by
            simp only [mul_add, Finset.sum_add_distrib]
      _ = minkowskiEta α' β' + covariantProjPar u α' β' := by rw [hsum_eta, hpar]
  have hsp (a : Fin 4) (c : Fin 4) :
      ∑ α : Fin 4, Λ α a * covariantSpatialProj (Λ.mulVec u) α c =
        ∑ c₀ : Fin 4, Λ c c₀ * covariantSpatialProj u a c₀ := by
    have hL : Λᵀ * covariantSpatialProj (Λ.mulVec u) = covariantSpatialProj u * Λᵀ := by
      have h1 :
          Λᵀ * Matrix.of (fun α μ ↦ minkowskiLower (Λ.mulVec u) α * (Λ.mulVec u) μ) =
          Matrix.of (fun α₀ μ₀ ↦ minkowskiLower u α₀ * u μ₀) * Λᵀ := by
        ext α₀ μ
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
        calc ∑ α : Fin 4, Λ α α₀ * (minkowskiLower (Λ.mulVec u) α * (Λ.mulVec u) μ)
            = (∑ α : Fin 4, Λ α α₀ * minkowskiLower (Λ.mulVec u) α) * (Λ.mulVec u) μ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ ↦ by ring
          _ = minkowskiLower u α₀ * ∑ μ₀ : Fin 4, Λ μ μ₀ * u μ₀ := by
                rw [hlow α₀]; simp [Matrix.mulVec, dotProduct]
          _ = ∑ μ₀ : Fin 4, minkowskiLower u α₀ * u μ₀ * Λ μ μ₀ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun μ₀ _ ↦ by ring
      calc Λᵀ * covariantSpatialProj (Λ.mulVec u)
          = Λᵀ + Λᵀ * Matrix.of (fun α μ ↦ minkowskiLower (Λ.mulVec u) α * (Λ.mulVec u) μ) := by
              simp [covariantSpatialProj, Matrix.mul_add]
        _ = (1 + Matrix.of fun α₀ μ₀ ↦ minkowskiLower u α₀ * u μ₀) * Λᵀ := by
              rw [h1, Matrix.add_mul, Matrix.one_mul]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using
      congrFun (congrFun hL a) c
  have hshear :
      ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * covariantShearTensor (Λ.mulVec u) γ δ α β =
        ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ * covariantShearTensor u γ₀ δ₀ α' β' := by
    have hprod (c₁ c₂ : Fin 4) :
        ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
            (covariantSpatialProj (Λ.mulVec u) α c₁ * covariantSpatialProj (Λ.mulVec u) β c₂) =
          ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ c₁ γ₀ * Λ c₂ δ₀ *
            (covariantSpatialProj u α' γ₀ * covariantSpatialProj u β' δ₀) := by
      calc ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
              (covariantSpatialProj (Λ.mulVec u) α c₁ * covariantSpatialProj (Λ.mulVec u) β c₂)
          = (∑ α : Fin 4, Λ α α' * covariantSpatialProj (Λ.mulVec u) α c₁) *
              (∑ β : Fin 4, Λ β β' * covariantSpatialProj (Λ.mulVec u) β c₂) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ ↦ by ring
        _ = (∑ γ₀ : Fin 4, Λ c₁ γ₀ * covariantSpatialProj u α' γ₀) *
              (∑ δ₀ : Fin 4, Λ c₂ δ₀ * covariantSpatialProj u β' δ₀) := by
              rw [hsp α' c₁, hsp β' c₂]
        _ = ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ c₁ γ₀ * Λ c₂ δ₀ *
              (covariantSpatialProj u α' γ₀ * covariantSpatialProj u β' δ₀) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun δ₀ _ ↦ by ring
    have h1 := hprod γ δ
    have h2 := hprod δ γ
    calc ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
            covariantShearTensor (Λ.mulVec u) γ δ α β
        = (1 / 2 : ℝ) *
            ((∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
              (covariantSpatialProj (Λ.mulVec u) α γ * covariantSpatialProj (Λ.mulVec u) β δ)) +
            (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
              (covariantSpatialProj (Λ.mulVec u) α δ *
                covariantSpatialProj (Λ.mulVec u) β γ))) := by
            simp only [covariantShearTensor, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      _ = (1 / 2 : ℝ) *
            ((∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
              (covariantSpatialProj u α' γ₀ * covariantSpatialProj u β' δ₀)) +
            (∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ δ γ₀ * Λ γ δ₀ *
              (covariantSpatialProj u α' γ₀ * covariantSpatialProj u β' δ₀))) := by
            rw [h1, h2]
      _ = ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
            covariantShearTensor u γ₀ δ₀ α' β' := by
            have hswap :
                (∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ δ γ₀ * Λ γ δ₀ *
                  (covariantSpatialProj u α' γ₀ * covariantSpatialProj u β' δ₀)) =
                ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
                  (covariantSpatialProj u α' δ₀ * covariantSpatialProj u β' γ₀) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun δ₀ _ ↦ by ring
            rw [hswap]
            simp only [covariantShearTensor, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun δ₀ _ ↦ by ring
  calc ∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
          pureRadiationDissipativeTensor (Λ.mulVec u) γ δ α β
      = covariantWaveTensor (Λ.mulVec u) (1 / 3) γ δ *
          (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * covariantProjPar (Λ.mulVec u) α β) +
        covariantWaveTensor (Λ.mulVec u) (1 / 2) γ δ *
          (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' * covariantProjPerp (Λ.mulVec u) α β) +
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4, Λ α α' * Λ β β' *
            covariantShearTensor (Λ.mulVec u) γ δ α β) := by
          simp only [pureRadiationDissipativeTensor, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
            (refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring)
    _ = covariantWaveTensor (Λ.mulVec u) (1 / 3) γ δ * covariantProjPar u α' β' +
        covariantWaveTensor (Λ.mulVec u) (1 / 2) γ δ * covariantProjPerp u α' β' +
        (1 / 2 : ℝ) * ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
          covariantShearTensor u γ₀ δ₀ α' β' := by rw [hpar, hperp, hshear]
    _ = ∑ γ₀ : Fin 4, ∑ δ₀ : Fin 4, Λ γ γ₀ * Λ δ δ₀ *
          pureRadiationDissipativeTensor u γ₀ δ₀ α' β' := by
          rw [hwave (1 / 3) γ δ, hwave (1 / 2) γ δ]
          simp only [pureRadiationDissipativeTensor, Finset.sum_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun δ₀ _ ↦ by ring

/-! ### Causal Dissipative Relativistic Pure-Radiation Fluid System -/

/-- Divergence-form first-order causal dissipative relativistic pure-radiation fluid system on
$(1+3)$-dimensional Minkowski spacetime ($d = 3, n = 4$), with covariant Euler flux
$\eta_{\alpha\mu} T_0^{\mu\gamma}(\psi)$ and $O(1,3)$-covariant dissipative tensor
`pureRadiationDissipativeTensor`. -/
noncomputable def relativisticPureRadiationFluid : FirstOrderDissipativeSystem 3 4 where
  Udom := pureRadiationDomain
  F0 ψ α := pureRadiationCovariantEulerFlux ψ α 0
  Fk ψ k α := pureRadiationCovariantEulerFlux ψ α k.succ
  B00 ψ := Matrix.of fun α β ↦
    pureRadiationDissipativeTensor (radiationFourVelocity ψ) 0 0 α β
  D0j ψ j := Matrix.of fun α β ↦
    pureRadiationDissipativeTensor (radiationFourVelocity ψ) 0 j.succ α β
  Dk0 ψ k := Matrix.of fun α β ↦
    pureRadiationDissipativeTensor (radiationFourVelocity ψ) k.succ 0 α β
  B ψ j k := Matrix.of fun α β ↦
    pureRadiationDissipativeTensor (radiationFourVelocity ψ) j.succ k.succ α β
  G _ := 0

@[simp] lemma relativisticPureRadiationFluid_Udom :
    relativisticPureRadiationFluid.Udom = pureRadiationDomain := by rfl

@[simp] lemma relativisticPureRadiationFluid_B00 (ψ : Fin 4 → ℝ) :
    relativisticPureRadiationFluid.B00 ψ = Matrix.of fun α β ↦
      pureRadiationDissipativeTensor (radiationFourVelocity ψ) 0 0 α β := by rfl

@[simp] lemma relativisticPureRadiationFluid_D0j (ψ : Fin 4 → ℝ) (j : Fin 3) :
    relativisticPureRadiationFluid.D0j ψ j = Matrix.of fun α β ↦
      pureRadiationDissipativeTensor (radiationFourVelocity ψ) 0 j.succ α β := by rfl

@[simp] lemma relativisticPureRadiationFluid_Dk0 (ψ : Fin 4 → ℝ) (k : Fin 3) :
    relativisticPureRadiationFluid.Dk0 ψ k = Matrix.of fun α β ↦
      pureRadiationDissipativeTensor (radiationFourVelocity ψ) k.succ 0 α β := by rfl

@[simp] lemma relativisticPureRadiationFluid_B (ψ : Fin 4 → ℝ) (j k : Fin 3) :
    relativisticPureRadiationFluid.B ψ j k = Matrix.of fun α β ↦
      pureRadiationDissipativeTensor (radiationFourVelocity ψ) j.succ k.succ α β := by rfl

end Papers.arxiv_2406_00719
